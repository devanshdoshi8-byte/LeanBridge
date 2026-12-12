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


def classify_failure(
    compiled: bool,
    sorry_free: bool,
    has_theorem: bool,
    error_message: str,
) -> str:
    """Classify a Lean verification result into an explicit root-cause category."""
    if compiled and sorry_free and has_theorem:
        return "PASSED"
    if not has_theorem:
        return "SPEC_DELETION_CHEAT"
    if not sorry_free:
        return "SORRY_CHEAT"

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
    """Compile Lean 4 code with lean and enforce sorry-free theorem requirements."""
    LEAN_WORKSPACE.mkdir(parents=True, exist_ok=True)
    tmp_path = LEAN_WORKSPACE / f"tmp_{uuid.uuid4().hex[:12]}.lean"

    stripped = _strip_lean_comments_and_strings(lean_code)
    has_theorem = bool(THEOREM_RE.search(stripped))
    has_placeholder = bool(PLACEHOLDER_RE.search(stripped))
    sorry_free = not has_placeholder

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
        elapsed_ms = int((time.perf_counter() - start) * 1000)
        exit_code = proc.returncode
        combined_output = "\n".join(
            part.strip() for part in (proc.stdout, proc.stderr) if part and part.strip()
        )
        if "uses 'sorry'" in combined_output or "declaration uses 'sorry'" in combined_output:
            sorry_free = False
        compiled = exit_code == 0
        error_message = "" if compiled else combined_output
        if compiled and not sorry_free:
            note = "Rejected: contains 'sorry' or 'admit' placeholder."
            error_message = f"{combined_output}\n{note}".strip() if combined_output else note
        elif compiled and not has_theorem:
            note = "Rejected: file contains no 'theorem' or 'lemma' declaration."
            error_message = f"{combined_output}\n{note}".strip() if combined_output else note
    except subprocess.TimeoutExpired:
        elapsed_ms = int((time.perf_counter() - start) * 1000)
        exit_code = -1
        compiled = False
        error_message = f"Lean compiler timed out after {timeout_sec}s."
    finally:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)

    verified = bool(compiled and sorry_free and has_theorem)
    failure_category = classify_failure(compiled, sorry_free, has_theorem, error_message)
    return {
        "compiled": compiled,
        "sorry_free": sorry_free,
        "has_theorem": has_theorem,
        "verified": verified,
        "failure_category": failure_category,
        "exit_code": exit_code,
        "error_message": error_message,
        "elapsed_ms": elapsed_ms,
    }
