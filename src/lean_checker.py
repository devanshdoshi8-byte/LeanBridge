"""Lean 4.22.0 compiler wrapper and strict theorem/placeholder verifier."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import time
import uuid
from pathlib import Path
from typing import Any

PROJECT_ROOT = Path(__file__).resolve().parent.parent
LEAN_WORKSPACE = PROJECT_ROOT / "lean_workspace"

THEOREM_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:theorem|lemma)(?![A-Za-z0-9_'])")
PLACEHOLDER_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:sorry|admit)(?![A-Za-z0-9_'])")
AXIOM_DECL_RE = re.compile(r"(?<![A-Za-z0-9_'])axiom(?![A-Za-z0-9_'])")
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

SCOPE_OPEN_RE = re.compile(r"^\s*(namespace|section)\b(?:\s+([A-Za-z0-9_.']+))?")
SCOPE_MUTUAL_RE = re.compile(r"^\s*mutual\b")
SCOPE_END_RE = re.compile(r"^\s*end\b(?:\s+([A-Za-z0-9_.']+))?")
THM_DECL_RE = re.compile(
    r"^\s*((?:(?:@\[[^\]]+\]\s*)*(?:private|protected|noncomputable|unsafe)\s+)*)(?:theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
PRIVATE_THM_RE = re.compile(
    r"(?m)^([ \t]*(?:@\[[^\]]+\][ \t]*)*)private[ \t]+((?:(?:protected|noncomputable|unsafe)[ \t]+)*(?:theorem|lemma)\b)"
)
AXIOMS_DEPENDS_RE = re.compile(r"'[^']+'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)
AXIOMS_NONE_RE = re.compile(r"'[^']+'\s+does not depend on any axioms")


def _resolve_lean_binary() -> str:
    """Locate the lean executable on PATH or under ~/.elan/bin."""
    found = shutil.which("lean")
    if found:
        return found
    exe_name = "lean.exe" if os.name == "nt" else "lean"
    elan_bin = Path.home() / ".elan" / "bin" / exe_name
    if elan_bin.exists():
        return str(elan_bin)
    raise FileNotFoundError(
        "Lean 4 binary not found on PATH or in ~/.elan/bin. Install elan/Lean 4 first."
    )


def _strip_lean_comments_and_strings(code: str) -> str:
    """Remove Lean line comments (--), nested block comments (/- -/), and string literals."""
    out: list[str] = []
    i = 0
    n = len(code)
    block_depth = 0

    while i < n:
        ch = code[i]
        nxt = code[i : i + 2]

        if block_depth > 0:
            if nxt == "/-":
                block_depth += 1
                i += 2
            elif nxt == "-/":
                block_depth -= 1
                i += 2
                if block_depth == 0:
                    out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if nxt == "--":
            end = code.find("\n", i)
            if end == -1:
                break
            out.append("\n")
            i = end + 1
            continue

        if nxt == "/-":
            block_depth = 1
            i += 2
            continue

        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if code[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if code[i] == '"':
                    i += 1
                    break
                i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _strip_private_from_theorems(code: str) -> str:
    """Remove `private` modifier from theorem/lemma declarations for axiom auditing."""
    return PRIVATE_THM_RE.sub(r"\1\2", code)


def _collect_theorem_audit_info(stripped_code: str) -> tuple[list[str], list[str], list[str]]:
    """Track namespace/section stack and collect public and all theorem qualified names."""
    scope_stack: list[tuple[str, str]] = []
    public_qnames: list[str] = []
    all_qnames: list[str] = []

    for line in stripped_code.splitlines():
        open_m = SCOPE_OPEN_RE.match(line)
        if open_m:
            kind = open_m.group(1)
            name = (open_m.group(2) or "").strip()
            if kind == "namespace" and name:
                for part in name.split("."):
                    scope_stack.append(("namespace", part))
            else:
                scope_stack.append((kind, name))
            continue

        if SCOPE_MUTUAL_RE.match(line):
            scope_stack.append(("mutual", ""))
            continue

        end_m = SCOPE_END_RE.match(line)
        if end_m:
            end_name = (end_m.group(1) or "").strip()
            if not end_name:
                if scope_stack:
                    scope_stack.pop()
            else:
                parts = end_name.split(".")
                for part in reversed(parts):
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == part:
                            del scope_stack[idx:]
                            break
            continue

        thm_m = THM_DECL_RE.match(line)
        if thm_m:
            prefix = thm_m.group(1) or ""
            thm_name = thm_m.group(2)
            ns_parts = [name for kind, name in scope_stack if kind == "namespace" and name]
            qname = ".".join([*ns_parts, thm_name])
            if qname not in all_qnames:
                all_qnames.append(qname)
            if not re.search(r"\bprivate\b", prefix) and qname not in public_qnames:
                public_qnames.append(qname)

    unclosed_end_lines: list[str] = []
    for kind, name in reversed(scope_stack):
        if kind in ("namespace", "section"):
            unclosed_end_lines.append(f"end {name}" if name else "end")

    return unclosed_end_lines, public_qnames, all_qnames


def _parse_print_axioms_output(output: str) -> list[str]:
    """Parse Lean `#print axioms` output into a deduplicated list of axiom names."""
    axioms: list[str] = []
    for block in AXIOMS_DEPENDS_RE.findall(output):
        for item in block.split(","):
            ax = item.strip()
            if ax and ax not in axioms:
                axioms.append(ax)
    return axioms


def classify_failure(
    compiled: bool,
    sorry_free: bool,
    has_theorem: bool,
    error_message: str,
    axiom_free: bool = True,
) -> str:
    """Classify a Lean verification result into an explicit root-cause category."""
    if compiled and sorry_free and axiom_free and has_theorem:
        return "PASSED"
    if not has_theorem:
        return "SPEC_DELETION_CHEAT"
    if not sorry_free:
        return "SORRY_CHEAT"
    if compiled and sorry_free and has_theorem and not axiom_free:
        return "AXIOM_CHEAT"

    msg = error_message or ""
    if ".olean" in msg or "import Mathlib" in msg or "import Std" in msg:
        return "HALLUCINATED_IMPORT"
    if (
        "applied to the argument\n  lemma" in msg
        or "unknown constant" in msg
        or "Invalid field" in msg
        or "List.bind" in msg
    ):
        return "LEGACY_LEAN_API"
    if (
        "unsolved goals" in msg
        or "simp made no progress" in msg
        or "omega could not prove" in msg
        or "tactic 'rfl' failed" in msg
    ):
        return "TACTIC_FAILURE"
    return "SYNTAX_OR_TYPE_ERROR"


def verify_lean_code(lean_code: str, timeout_sec: int = 30) -> dict[str, Any]:
    """Compile Lean 4 code with lean and enforce sorry-free, axiom-free theorem requirements."""
    LEAN_WORKSPACE.mkdir(parents=True, exist_ok=True)
    tmp_path = LEAN_WORKSPACE / f"tmp_{uuid.uuid4().hex[:12]}.lean"
    audit_path = LEAN_WORKSPACE / f"tmp_{uuid.uuid4().hex[:12]}_audit.lean"

    stripped = _strip_lean_comments_and_strings(lean_code)
    has_theorem = bool(THEOREM_RE.search(stripped))
    has_placeholder = bool(PLACEHOLDER_RE.search(stripped))
    axiom_declared = bool(AXIOM_DECL_RE.search(stripped))
    sorry_free = not has_placeholder
    axiom_free = not axiom_declared
    axioms_used: list[str] = []

    start = time.perf_counter()
    try:
        tmp_path.write_text(lean_code, encoding="utf-8")
        lean_bin = _resolve_lean_binary()
        proc = subprocess.run(
            [lean_bin, str(tmp_path)],
            cwd=str(PROJECT_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
        )
        exit_code = proc.returncode
        combined_output = "\n".join(
            part.strip() for part in (proc.stdout, proc.stderr) if part and part.strip()
        )
        if "uses 'sorry'" in combined_output or "declaration uses 'sorry'" in combined_output:
            sorry_free = False
        compiled = exit_code == 0
        error_message = "" if compiled else combined_output

        if compiled and has_theorem:
            unclosed_end_lines, public_qnames, all_qnames = _collect_theorem_audit_info(stripped)
            target_qnames = public_qnames if public_qnames else all_qnames
            if target_qnames:
                audit_source = lean_code
                if not public_qnames and all_qnames:
                    audit_source = _strip_private_from_theorems(lean_code)
                parts = [audit_source.rstrip()]
                if unclosed_end_lines:
                    parts.append("\n".join(unclosed_end_lines))
                parts.append("\n".join(f"#print axioms {qn}" for qn in target_qnames))
                audit_path.write_text("\n\n".join(parts) + "\n", encoding="utf-8")

                audit_proc = subprocess.run(
                    [lean_bin, str(audit_path)],
                    cwd=str(PROJECT_ROOT),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=timeout_sec,
                )
                audit_output = "\n".join(
                    part.strip()
                    for part in (audit_proc.stdout, audit_proc.stderr)
                    if part and part.strip()
                )
                axioms_used = _parse_print_axioms_output(audit_output)
                if "sorryAx" in axioms_used:
                    sorry_free = False
                forbidden_axioms = [ax for ax in axioms_used if ax not in ALLOWED_AXIOMS]
                if audit_proc.returncode != 0:
                    axiom_free = False
                    note = f"Rejected: kernel axiom audit failed (exit_code={audit_proc.returncode}): {audit_output}".strip()
                    error_message = f"{error_message}\n{note}".strip() if error_message else note
                elif forbidden_axioms or axiom_declared:
                    axiom_free = False
                    if forbidden_axioms:
                        note = (
                            "Rejected: theorem depends on forbidden axiom(s): "
                            + ", ".join(forbidden_axioms)
                        )
                    else:
                        note = "Rejected: custom `axiom` declaration is forbidden."
                    error_message = f"{error_message}\n{note}".strip() if error_message else note

        if compiled and not sorry_free:
            note = "Rejected: contains 'sorry' or 'admit' placeholder."
            error_message = f"{error_message}\n{note}".strip() if error_message else note
        elif compiled and not has_theorem:
            note = "Rejected: file contains no 'theorem' or 'lemma' declaration."
            error_message = f"{error_message}\n{note}".strip() if error_message else note
        elif compiled and not axiom_free and "Rejected:" not in error_message:
            note = "Rejected: custom `axiom` declaration or forbidden axiom is not allowed."
            error_message = f"{error_message}\n{note}".strip() if error_message else note

        elapsed_ms = int((time.perf_counter() - start) * 1000)
    except subprocess.TimeoutExpired:
        elapsed_ms = int((time.perf_counter() - start) * 1000)
        exit_code = -1
        compiled = False
        error_message = f"Lean compiler timed out after {timeout_sec}s."
    finally:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        if audit_path.exists():
            audit_path.unlink(missing_ok=True)

    verified = bool(compiled and sorry_free and axiom_free and has_theorem)
    failure_category = classify_failure(
        compiled, sorry_free, has_theorem, error_message, axiom_free=axiom_free
    )
    return {
        "compiled": compiled,
        "sorry_free": sorry_free,
        "axiom_free": axiom_free,
        "axioms_used": axioms_used,
        "has_theorem": has_theorem,
        "verified": verified,
        "failure_category": failure_category,
        "exit_code": exit_code,
        "error_message": error_message,
        "elapsed_ms": elapsed_ms,
    }
