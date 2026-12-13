"""Independent frozen behavioral evaluator for Lean 4.22.0 VeriBench submissions.

Strictly isolated from LLM prompts and pipelines. Measures:
  (a) compiled
  (b) sorry_free_and_axiom_free
  (c) veribench_unit_pass & diff_oracle_pass_rate
  (d) mutant_kill_rate (with mutants_killed, mutants_total, mutants_unchecked)
  (e) over_restrictive_false_spec (with over_restrictive_reason, unchecked_pre_count)
  (f) elapsed_ms, prompt_tokens, completion_tokens, total_tokens, llm_calls
"""

from __future__ import annotations

import ast
import re
import subprocess
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

try:
    from .lean_checker import (
        LEAN_WORKSPACE,
        PROJECT_ROOT,
        _resolve_lean_binary,
        _strip_lean_comments_and_strings,
        verify_lean_code,
    )
except ImportError:
    from lean_checker import (
        LEAN_WORKSPACE,
        PROJECT_ROOT,
        _resolve_lean_binary,
        _strip_lean_comments_and_strings,
        verify_lean_code,
    )


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_DECL_RE = re.compile(r"(?<![A-Za-z0-9_'])axiom(?![A-Za-z0-9_'])")

DECL_KEYWORDS = {
    "def",
    "abbrev",
    "theorem",
    "lemma",
    "inductive",
    "structure",
    "class",
    "instance",
    "axiom",
    "opaque",
    "example",
    "namespace",
    "section",
    "end",
    "open",
    "variable",
    "universe",
    "set_option",
    "import",
    "#eval",
    "#check",
    "#print",
}

DECL_START_RE = re.compile(
    r"^([ \t]*)"
    r"(?:(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(def|abbrev|theorem|lemma|inductive|structure|class|instance|axiom|opaque|example|namespace|section|end|open|variable|universe|set_option|import|#eval|#check|#print)\b)"
)

HELPER_NAME_PREFIXES = ("is", "filter", "digits", "rev", "split", "join", "map", "pre", "Pre", "Post")
HELPER_NAME_SUFFIXES = ("Aux", "aux", "Helper", "helper", "Imp", "imp", "prop", "_prop")
HELPER_EXACT_NAMES = {"toList", "fromList", "reverseString"}


@dataclass
class LeanBinder:
    raw: str
    style: str  # "explicit", "implicit", "instance"
    names: list[str]
    type_str: str
    is_hypothesis: bool


@dataclass
class LeanDecl:
    kind: str  # "def", "abbrev", "theorem", "lemma", "example", ...
    name: str
    qualified_name: str
    namespace_stack: tuple[str, ...]
    start: int
    end: int
    attr_start: int
    name_start: int
    name_end: int
    is_private: bool
    binders: list[LeanBinder] = field(default_factory=list)
    return_type: str | None = None
    body_start: int | None = None
    has_pattern_match: bool = False
    has_termination: bool = False


def _mask_lean_comments_and_strings(code: str) -> str:
    """Replace comments, docstrings, string literals, and char literals with spaces 1:1."""
    n = len(code)
    out = list(code)
    i = 0
    block_depth = 0

    while i < n:
        ch = code[i]
        nxt = code[i : i + 2]

        if block_depth > 0:
            if nxt == "/-":
                out[i] = " "
                out[i + 1] = " "
                block_depth += 1
                i += 2
            elif nxt == "-/":
                out[i] = " "
                out[i + 1] = " "
                block_depth -= 1
                i += 2
            else:
                if ch != "\n":
                    out[i] = " "
                i += 1
            continue

        if nxt == "--":
            while i < n and code[i] != "\n":
                out[i] = " "
                i += 1
            continue

        if nxt == "/-":
            out[i] = " "
            out[i + 1] = " "
            block_depth = 1
            i += 2
            continue

        if ch == '"':
            out[i] = " "
            i += 1
            while i < n:
                if code[i] == "\\" and i + 1 < n:
                    if code[i] != "\n":
                        out[i] = " "
                    if code[i + 1] != "\n":
                        out[i + 1] = " "
                    i += 2
                    continue
                c = code[i]
                if c != "\n":
                    out[i] = " "
                i += 1
                if c == '"':
                    break
            continue

        # Char literal like 'a', '\n', '\''
        if ch == "'" and (i == 0 or not (code[i - 1].isalnum() or code[i - 1] in "_'")):
            if i + 2 < n and code[i + 1] != "\\" and code[i + 2] == "'" and code[i + 1] != "\n":
                out[i] = " "
                out[i + 1] = " "
                out[i + 2] = " "
                i += 3
                continue
            if i + 3 < n and code[i + 1] == "\\" and code[i + 3] == "'" and code[i + 2] != "\n":
                out[i] = " "
                out[i + 1] = " "
                out[i + 2] = " "
                out[i + 3] = " "
                i += 4
                continue

        i += 1

    return "".join(out)


def _compute_unclosed_scopes(lean_code: str) -> list[tuple[str, str | None]]:
    """Track namespace/section/mutual stack across comment/string-stripped Lean code."""
    stripped = _strip_lean_comments_and_strings(lean_code)
    stack: list[tuple[str, str | None]] = []
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
    sec_re = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
    mutual_re = re.compile(r"^\s*mutual\b")
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")

    for line in stripped.splitlines():
        m = ns_re.match(line)
        if m:
            for part in m.group(1).split("."):
                stack.append(("namespace", part))
            continue
        m = sec_re.match(line)
        if m:
            stack.append(("section", m.group(1)))
            continue
        if mutual_re.match(line):
            stack.append(("mutual", None))
            continue
        m = end_re.match(line)
        if m:
            name = m.group(1)
            if name:
                for part in reversed(name.split(".")):
                    idx = None
                    for k in range(len(stack) - 1, -1, -1):
                        if stack[k][1] == part:
                            idx = k
                            break
                    if idx is not None:
                        del stack[idx:]
                    elif stack:
                        stack.pop()
            elif stack:
                stack.pop()
    return stack


def close_unclosed_namespaces(lean_code: str) -> str:
    """Append matching `end <Name>` lines at EOF for any unclosed namespaces/sections."""
    stack = _compute_unclosed_scopes(lean_code)
    if not stack:
        return lean_code
    closing: list[str] = []
    for kind, name in reversed(stack):
        if kind == "namespace" and name:
            closing.append(f"end {name}")
        elif kind == "section":
            closing.append(f"end {name}" if name else "end")
        elif kind == "mutual":
            closing.append("end")
    base = lean_code.rstrip()
    if not base:
        return "\n".join(closing) + "\n"
    return base + "\n" + "\n".join(closing) + "\n"


def _find_matching_delim(masked: str, open_idx: int) -> int:
    """Given masked[open_idx] in '([{⟨', return matching closing index or -1."""
    pairs = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    open_ch = masked[open_idx]
    close_ch = pairs[open_ch]
    depth = 0
    for i in range(open_idx, len(masked)):
        ch = masked[i]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
    return -1


def _split_top_level(expr_raw: str, expr_masked: str, sep: str) -> list[str]:
    """Split expr_raw at top-level occurrences of `sep` (where bracket depth == 0)."""
    parts: list[str] = []
    depth = 0
    last = 0
    i = 0
    n = len(expr_masked)
    sep_len = len(sep)
    while i < n:
        ch = expr_masked[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0 and expr_masked.startswith(sep, i):
            parts.append(expr_raw[last:i].strip())
            i += sep_len
            last = i
            continue
        i += 1
    parts.append(expr_raw[last:].strip())
    return parts


def _split_implication_arrows(expr_raw: str, expr_masked: str, sep: str) -> list[str]:
    """Split `P → Q` / `P -> Q` at depth 0, ignoring arrows inside unparenthesized binders (∃/∀/fun/λ)."""
    parts: list[str] = []
    depth = 0
    last = 0
    i = 0
    n = len(expr_masked)
    sep_len = len(sep)
    binder_at_depth0 = False

    def _is_ident_char(c: str) -> bool:
        return c.isalnum() or c in "_'"

    while i < n:
        ch = expr_masked[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch in "∃∀λ":
                binder_at_depth0 = True
            else:
                for kw in ("fun", "forall", "let"):
                    kw_len = len(kw)
                    if (
                        expr_masked.startswith(kw, i)
                        and (i == 0 or not _is_ident_char(expr_masked[i - 1]))
                        and (i + kw_len == n or not _is_ident_char(expr_masked[i + kw_len]))
                    ):
                        binder_at_depth0 = True
                        break
            if not binder_at_depth0 and expr_masked.startswith(sep, i):
                parts.append(expr_raw[last:i].strip())
                i += sep_len
                last = i
                binder_at_depth0 = False
                continue
        i += 1
    parts.append(expr_raw[last:].strip())
    return parts


def _is_hypothesis_type(type_str: str) -> bool:
    """Return True if a binder type string denotes a Prop/hypothesis rather than a value type."""
    t = type_str.strip()
    if t in {"String", "Nat", "Int", "Bool", "Char", "List Char", "List Nat", "List Int"}:
        return False
    return True


def _parse_binder_group(raw: str, style: str) -> list[LeanBinder]:
    """Parse a single `(x y : T)` or `(h : P)` or `{α : Type}` or `[Decidable P]` binder."""
    inner = raw[1:-1].strip()
    if not inner:
        return []
    inner_masked = _mask_lean_comments_and_strings(inner)
    colon_parts = _split_top_level(inner, inner_masked, ":")
    if len(colon_parts) >= 2:
        lhs = colon_parts[0].strip()
        rhs = ":".join(colon_parts[1:]).strip()
        names = [tok for tok in lhs.split() if tok]
        is_hyp = style == "explicit" and _is_hypothesis_type(rhs)
        return [LeanBinder(raw=raw, style=style, names=names, type_str=rhs, is_hypothesis=is_hyp)]
    # Binder without explicit colon, e.g., [Inhabited α] or (s)
    return [LeanBinder(raw=raw, style=style, names=[], type_str=inner, is_hypothesis=style == "instance")]


def _parse_decl_signature(
    lean_code: str, masked: str, decl: LeanDecl
) -> None:
    """Populate binders, return_type, body_start, has_pattern_match, has_termination."""
    slice_masked = masked[decl.name_end : decl.end]
    n = len(slice_masked)
    i = 0
    depth = 0
    binders: list[LeanBinder] = []
    colon_pos: int | None = None
    assign_pos: int | None = None
    bar_pos: int | None = None

    while i < n:
        ch = slice_masked[i]
        if depth == 0 and ch in "([{":
            close_rel = _find_matching_delim(slice_masked, i)
            if close_rel == -1:
                break
            raw_b = lean_code[decl.name_end + i : decl.name_end + close_rel + 1]
            style = {"(": "explicit", "{": "implicit", "[": "instance"}[ch]
            binders.extend(_parse_binder_group(raw_b, style))
            i = close_rel + 1
            continue
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch == ":" and slice_masked[i : i + 2] != ":=":
                colon_pos = i
                i += 1
                break
            if slice_masked[i : i + 2] == ":=":
                assign_pos = i
                break
            if ch == "|":
                bar_pos = i
                break
        i += 1

    if colon_pos is not None:
        # Scan from after colon_pos to top-level `:=` or `|` (pattern match)
        depth = 0
        j = colon_pos + 1
        while j < n:
            ch = slice_masked[j]
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩" and depth > 0:
                depth -= 1
            elif depth == 0:
                if slice_masked[j : j + 2] == ":=":
                    assign_pos = j
                    break
                if ch == "|":
                    bar_pos = j
                    break
            j += 1
        if assign_pos is not None:
            ret_end = assign_pos
            decl.body_start = decl.name_end + assign_pos + 2
        elif bar_pos is not None:
            ret_end = bar_pos
            decl.body_start = decl.name_end + bar_pos
            decl.has_pattern_match = True
        else:
            ret_end = n
            decl.body_start = None
        decl.return_type = lean_code[decl.name_end + colon_pos + 1 : decl.name_end + ret_end].strip()
    elif assign_pos is not None:
        decl.body_start = decl.name_end + assign_pos + 2
        decl.return_type = None
    elif bar_pos is not None:
        decl.body_start = decl.name_end + bar_pos
        decl.has_pattern_match = True
        decl.return_type = None

    decl.binders = binders
    decl.has_termination = bool(
        re.search(r"(?m)^\s*(?:termination_by|decreasing_by)\b", slice_masked)
    )


def _find_preceding_doc_and_attrs(lean_code: str, masked: str, decl_line_start: int) -> int:
    """Extend start backward over any @[...] attribute lines or /-- ... -/ docstring."""
    pos = decl_line_start
    while pos > 0:
        # Look at previous non-empty chunk
        prev_ws = pos
        while prev_ws > 0 and lean_code[prev_ws - 1] in " \t\r\n":
            prev_ws -= 1
        if prev_ws == 0:
            break
        # Check if ends with `]` (attribute `@[...]`)
        if lean_code[prev_ws - 1] == "]":
            line_start = lean_code.rfind("\n", 0, prev_ws - 1) + 1
            seg = lean_code[line_start:prev_ws].lstrip()
            if seg.startswith("@["):
                pos = line_start
                continue
        # Check if ends with `-/` (doc comment `/-- ... -/`, NOT `/-!`)
        if prev_ws >= 2 and lean_code[prev_ws - 2 : prev_ws] == "-/":
            # Find matching `/--` by scanning backward with nesting
            k = prev_ws - 2
            depth = 1
            matched_open = -1
            while k > 0:
                if lean_code[k - 1 : k + 1] == "-/":
                    depth += 1
                    k -= 2
                elif lean_code[k - 1 : k + 1] == "/-":
                    depth -= 1
                    if depth == 0:
                        matched_open = k - 1
                        break
                    k -= 2
                else:
                    k -= 1
            if matched_open != -1 and lean_code[matched_open : matched_open + 3] == "/--":
                line_start = lean_code.rfind("\n", 0, matched_open) + 1
                if not lean_code[line_start:matched_open].strip():
                    pos = line_start
                    continue
        break
    return pos


def _parse_lean_declarations(lean_code: str) -> tuple[list[LeanDecl], list[tuple[str, str | None]], str]:
    """Parse top-level / namespace-level declarations with accurate spans and scopes."""
    masked = _mask_lean_comments_and_strings(lean_code)
    lines = masked.splitlines(keepends=True)
    line_offsets: list[int] = []
    offset = 0
    for ln in lines:
        line_offsets.append(offset)
        offset += len(ln)

    scope_stack: list[tuple[str, str | None, int]] = []  # (kind, name, scope_indent)
    raw_headers: list[dict[str, Any]] = []

    ns_re = re.compile(r"^([ \t]*)namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
    sec_re = re.compile(r"^([ \t]*)section(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
    mutual_re = re.compile(r"^([ \t]*)mutual\b")
    end_re = re.compile(r"^([ \t]*)end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
    decl_kw_re = re.compile(
        r"^([ \t]*)"
        r"(?:@\[[^\]]*\]\s*)*"
        r"((?:(?:private|protected|noncomputable|partial|unsafe)\s+)*)"
        r"(def|abbrev|theorem|lemma|inductive|structure|class|instance|axiom|opaque|example|open|variable|universe|set_option|import|#eval|#check|#print)\b"
        r"(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?"
    )

    for idx, ln in enumerate(lines):
        stripped_ln = ln.rstrip("\r\n")
        if not stripped_ln.strip():
            continue
        indent = len(stripped_ln) - len(stripped_ln.lstrip(" \t"))
        line_start = line_offsets[idx]

        max_scope_indent = (scope_stack[-1][2] + 4) if scope_stack else 4

        m_ns = ns_re.match(stripped_ln)
        if m_ns and indent <= max_scope_indent:
            raw_headers.append({"kind": "scope_boundary", "start": line_start, "attr_start": line_start})
            for part in m_ns.group(2).split("."):
                scope_stack.append(("namespace", part, indent))
            continue

        m_sec = sec_re.match(stripped_ln)
        if m_sec and indent <= max_scope_indent:
            raw_headers.append({"kind": "scope_boundary", "start": line_start, "attr_start": line_start})
            scope_stack.append(("section", m_sec.group(2), indent))
            continue

        m_mutual = mutual_re.match(stripped_ln)
        if m_mutual and indent <= max_scope_indent:
            raw_headers.append({"kind": "scope_boundary", "start": line_start, "attr_start": line_start})
            scope_stack.append(("mutual", None, indent))
            continue

        m_end = end_re.match(stripped_ln)
        if m_end and indent <= max_scope_indent:
            raw_headers.append({"kind": "scope_boundary", "start": line_start, "attr_start": line_start})
            name = m_end.group(2)
            if name:
                for part in reversed(name.split(".")):
                    found = None
                    for k in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[k][1] == part:
                            found = k
                            break
                    if found is not None:
                        del scope_stack[found:]
                    elif scope_stack:
                        scope_stack.pop()
            elif scope_stack:
                scope_stack.pop()
            continue

        m_decl = decl_kw_re.match(stripped_ln)
        if m_decl:
            # Determine if this is a top-level / scope-level declaration vs a `where` sub-decl
            max_allowed = (scope_stack[-1][2] + 4) if scope_stack else 0
            if indent > max_allowed:
                continue

            mods = m_decl.group(2) or ""
            kind = m_decl.group(3)
            name = m_decl.group(4) or ""
            # Handle multi-line `@[simp]\ntheorem ...` or `def\n  foo`
            if kind in {"def", "abbrev", "theorem", "lemma", "inductive", "structure", "class", "axiom", "opaque"} and not name:
                continue

            ns_tuple = tuple(s[1] for s in scope_stack if s[0] == "namespace" and s[1])
            qual = ".".join((*ns_tuple, name)) if (ns_tuple and name) else name
            name_start = line_start + m_decl.start(4) if m_decl.group(4) else line_start + m_decl.end(3)
            name_end = line_start + m_decl.end(4) if m_decl.group(4) else name_start
            attr_start = _find_preceding_doc_and_attrs(lean_code, masked, line_start)

            raw_headers.append(
                {
                    "kind": kind,
                    "name": name,
                    "qualified_name": qual,
                    "namespace_stack": ns_tuple,
                    "start": line_start,
                    "attr_start": attr_start,
                    "name_start": name_start,
                    "name_end": name_end,
                    "is_private": "private" in mods.split(),
                }
            )

    decls: list[LeanDecl] = []
    total_len = len(lean_code)
    for i, hdr in enumerate(raw_headers):
        if hdr["kind"] == "scope_boundary":
            continue
        end_pos = total_len
        if i + 1 < len(raw_headers):
            end_pos = raw_headers[i + 1]["attr_start"]
        decl = LeanDecl(
            kind=hdr["kind"],
            name=hdr["name"],
            qualified_name=hdr["qualified_name"],
            namespace_stack=hdr["namespace_stack"],
            start=hdr["start"],
            end=end_pos,
            attr_start=hdr["attr_start"],
            name_start=hdr["name_start"],
            name_end=hdr["name_end"],
            is_private=hdr["is_private"],
        )
        if decl.kind in {"def", "abbrev", "theorem", "lemma"}:
            _parse_decl_signature(lean_code, masked, decl)
        decls.append(decl)

    unclosed = [(s[0], s[1]) for s in scope_stack]
    return decls, unclosed, masked


def _extract_python_task_info(task: dict[str, Any]) -> dict[str, Any]:
    """Extract target function, pre function, check function, and expected types from task."""
    python_source = str(task.get("python_source", ""))
    tree = ast.parse(python_source)

    target_name = ""
    has_pre = False
    input_type_py = "str"
    output_type_py = "str"

    # Strip `if __name__ == "__main__":` before executing so check() doesn't auto-run
    keep_body: list[ast.stmt] = []
    for node in tree.body:
        if isinstance(node, ast.If):
            try:
                src_seg = ast.unparse(node.test)
                if "__name__" in src_seg and "__main__" in src_seg:
                    continue
            except Exception:
                pass
        keep_body.append(node)
        if isinstance(node, ast.FunctionDef):
            if node.name == "pre":
                has_pre = True
            elif node.name != "check":
                target_name = node.name
                if node.args.args:
                    ann = node.args.args[0].annotation
                    if ann is not None:
                        ann_str = ast.unparse(ann)
                        if "int" in ann_str:
                            input_type_py = "int"
                        elif "str" in ann_str:
                            input_type_py = "str"
                if node.returns is not None:
                    ret_str = ast.unparse(node.returns)
                    if "int" in ret_str:
                        output_type_py = "int"
                    elif "str" in ret_str:
                        output_type_py = "str"

    safe_mod = ast.Module(body=keep_body, type_ignores=[])
    ast.fix_missing_locations(safe_mod)
    ns: dict[str, Any] = {"__name__": "__frozen_eval__"}
    exec(compile(safe_mod, "<veribench_task>", "exec"), ns)

    pre_fn = ns.get("pre") if has_pre else None
    ref_fn = ns[target_name]
    check_fn = ns["check"]

    return {
        "task_id": str(task.get("task_id", "")),
        "target_name": target_name,
        "input_type_py": input_type_py,
        "output_type_py": output_type_py,
        "pre_fn": pre_fn,
        "ref_fn": ref_fn,
        "check_fn": check_fn,
    }


def _snake_to_camel(name: str) -> str:
    parts = [p for p in name.split("_") if p]
    if not parts:
        return name
    return parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])


def _infer_unary_signature(decl: LeanDecl) -> tuple[str | None, str | None]:
    """Return (param_type, return_type) for unary def/abbrev if expressible in {String, Nat, Int}."""
    explicit_non_hyp = [
        b for b in decl.binders if b.style == "explicit" and not b.is_hypothesis
    ]
    all_params: list[str] = []
    for b in explicit_non_hyp:
        n_names = max(1, len(b.names))
        for _ in range(n_names):
            all_params.append(b.type_str.strip())

    ret = decl.return_type.strip() if decl.return_type else None
    if len(all_params) == 1:
        return all_params[0], ret
    if len(all_params) == 0 and ret:
        # Check `T → R` or `T -> R`
        ret_masked = _mask_lean_comments_and_strings(ret)
        parts = _split_top_level(ret, ret_masked, "→")
        if len(parts) == 1:
            parts = _split_top_level(ret, ret_masked, "->")
        if len(parts) == 2:
            return parts[0].strip(), parts[1].strip()
    return None, ret


def _matches_expected_lean_type(lean_t: str | None, py_t: str) -> bool:
    if not lean_t:
        return False
    t = lean_t.strip()
    if py_t == "str":
        return t == "String"
    if py_t == "int":
        return t in {"Nat", "Int"}
    return False


def _is_helper_name(name: str) -> bool:
    if name in HELPER_EXACT_NAMES:
        return True
    for p in HELPER_NAME_PREFIXES:
        if name == p or (name.startswith(p) and (len(name) == len(p) or name[len(p)].isupper() or name[len(p)] == "_")):
            return True
    for s in HELPER_NAME_SUFFIXES:
        if name.endswith(s):
            return True
    return False


def extract_lean_signature_info(lean_code: str, task: dict[str, Any]) -> dict[str, Any]:
    """Locate target entrypoint `def`, optional `Pre`/`pre`, and namespaces in Lean code."""
    py_info = _extract_python_task_info(task)
    decls, unclosed_scopes, masked = _parse_lean_declarations(lean_code)

    defs = [d for d in decls if d.kind in {"def", "abbrev"}]
    theorems = [d for d in decls if d.kind in {"theorem", "lemma"}]

    # Candidate target defs matching expected unary signature
    candidates: list[tuple[LeanDecl, str, str | None]] = []
    for d in defs:
        if d.kind != "def":
            continue
        p_type, r_type = _infer_unary_signature(d)
        if not _matches_expected_lean_type(p_type, py_info["input_type_py"]):
            continue
        if r_type is not None and not _matches_expected_lean_type(r_type, py_info["output_type_py"]):
            continue
        if _is_helper_name(d.name):
            continue
        candidates.append((d, p_type or "", r_type))

    # Build expected name set from Python function name & task_id
    py_fn = py_info["target_name"]
    task_id = py_info["task_id"]
    task_slug = re.sub(r"^easy_set__\d+_", "", task_id)
    expected_names = {
        py_fn,
        _snake_to_camel(py_fn),
        py_fn.lower(),
        task_slug,
        _snake_to_camel(task_slug),
        f"my{_snake_to_camel(task_slug)[:1].upper()}{_snake_to_camel(task_slug)[1:]}",
    }
    expected_lower = {n.lower() for n in expected_names if n}

    # Call-graph check: is candidate called in the body of another candidate?
    called_by_other: set[str] = set()
    for d_caller, _, _ in candidates:
        body_slice = masked[d_caller.name_end : d_caller.end]
        for d_callee, _, _ in candidates:
            if d_callee.name == d_caller.name:
                continue
            if re.search(rf"(?<![A-Za-z0-9_']){re.escape(d_callee.name)}(?![A-Za-z0-9_'])", body_slice):
                called_by_other.add(d_callee.name)

    target_decl: LeanDecl | None = None
    target_in_type: str | None = None
    target_out_type: str | None = None

    if candidates:
        def _score(item: tuple[LeanDecl, str, str | None], idx: int) -> tuple[int, int, int, int]:
            d, _, _ = item
            exact_match = 1 if d.name in expected_names else 0
            ci_match = 1 if d.name.lower() in expected_lower else 0
            not_called = 1 if d.name not in called_by_other else 0
            return (exact_match, ci_match, not_called, idx)

        best_idx = max(range(len(candidates)), key=lambda i: _score(candidates[i], i))
        target_decl, target_in_type, target_out_type = candidates[best_idx]

    # Locate optional Pre / pre predicate
    pre_decl: LeanDecl | None = None
    pre_param_type: str | None = None
    pre_ret_type: str | None = None
    for d in defs:
        if d.name in {"Pre", "pre"}:
            p_type, r_type = _infer_unary_signature(d)
            if p_type in {"String", "Nat", "Int"} and r_type in {"Prop", "Bool"}:
                pre_decl = d
                pre_param_type = p_type
                pre_ret_type = r_type
                if d.name == "Pre":
                    break

    return {
        "target_name": target_decl.name if target_decl else None,
        "target_qualified_name": target_decl.qualified_name if target_decl else None,
        "target_input_type": target_in_type,
        "target_output_type": target_out_type,
        "target_namespace": ".".join(target_decl.namespace_stack) if target_decl else "",
        "target_decl": target_decl,
        "pre_name": pre_decl.name if pre_decl else None,
        "pre_qualified_name": pre_decl.qualified_name if pre_decl else None,
        "pre_param_type": pre_param_type,
        "pre_return_type": pre_ret_type,
        "pre_decl": pre_decl,
        "unclosed_namespaces": [s[1] for s in unclosed_scopes if s[0] == "namespace" and s[1]],
        "decls": decls,
        "theorems": theorems,
        "masked": masked,
    }


def _to_lean_literal(val: Any, lean_type: str) -> str:
    """Format a Python str or int as an unambiguous Lean 4 literal."""
    if lean_type == "String":
        s = str(val)
        escaped = (
            s.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{escaped}"'
    if lean_type == "Nat":
        iv = int(val)
        if iv < 0:
            raise ValueError(f"Negative value {iv} invalid for Nat")
        return f"({iv} : Nat)"
    if lean_type == "Int":
        iv = int(val)
        return f"({iv} : Int)"
    raise ValueError(f"Unsupported Lean literal type: {lean_type}")


def _parse_lean_repr_value(raw: str, expected_type: str) -> Any:
    """Parse Lean `reprStr` output back into Python bool/int/str."""
    s = raw.strip()
    if expected_type == "Bool":
        if s == "true":
            return True
        if s == "false":
            return False
        raise ValueError(f"Unexpected Bool repr: {s!r}")
    if expected_type in {"Nat", "Int"}:
        return int(s)
    if expected_type == "String":
        val = ast.literal_eval(s)
        if not isinstance(val, str):
            raise ValueError(f"Expected string literal, got {type(val)}")
        return val
    raise ValueError(f"Unknown type: {expected_type}")


def _run_lean_eval_batch(lean_source: str, timeout_sec: int = 60) -> tuple[dict[str, str], set[str], str]:
    """Run Lean 4.22.0 on `lean_source`, parsing `__LB_<KEY>__:<val>` lines and Decidable failures."""
    LEAN_WORKSPACE.mkdir(parents=True, exist_ok=True)
    tmp_path = LEAN_WORKSPACE / f"tmp_eval_{uuid.uuid4().hex[:12]}.lean"
    lines = lean_source.splitlines()
    # Map line numbers (1-based) to __LB_<KEY>__ markers
    line_to_key: dict[int, str] = {}
    key_re = re.compile(r'__LB_([A-Za-z0-9_]+)__:')
    for idx, ln in enumerate(lines, start=1):
        m = key_re.search(ln)
        if m:
            line_to_key[idx] = m.group(1)

    try:
        tmp_path.write_text(lean_source, encoding="utf-8")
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
        combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part)
    except subprocess.TimeoutExpired:
        return {}, set(line_to_key.values()), f"Lean evaluator timed out after {timeout_sec}s."
    finally:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)

    results: dict[str, str] = {}
    unchecked: set[str] = set()

    out_re = re.compile(r"^__LB_([A-Za-z0-9_]+)__:(.*)$")
    err_line_re = re.compile(r":(\d+):\d+:\s*error:\s*(.*)$")

    combined_lines = combined.splitlines()
    for i, ln in enumerate(combined_lines):
        m_out = out_re.match(ln)
        if m_out:
            results[m_out.group(1)] = m_out.group(2)
            continue
        m_err = err_line_re.search(ln)
        if m_err:
            err_ln = int(m_err.group(1))
            err_ctx = ln + "\n" + "\n".join(combined_lines[i + 1 : i + 4])
            if err_ln in line_to_key and ("Decidable" in err_ctx or "failed to synthesize" in err_ctx):
                unchecked.add(line_to_key[err_ln])

    return results, unchecked, combined


def _fallback_check_axioms(lean_code: str, compiled: bool, timeout_sec: int = 60) -> tuple[bool, list[str]]:
    """Fallback #print axioms check if verify_lean_code does not yet return `axiom_free`."""
    stripped = _strip_lean_comments_and_strings(lean_code)
    if AXIOM_DECL_RE.search(stripped):
        return False, ["custom_axiom_declared"]
    if not compiled:
        return False, []

    decls, _, _ = _parse_lean_declarations(lean_code)
    thms = [d for d in decls if d.kind in {"theorem", "lemma"}]
    if not thms:
        return True, []

    public_thms = [t for t in thms if not t.is_private]
    audit_code = lean_code
    if not public_thms:
        # Strip `private ` on theorem declarations in audit copy
        audit_code = re.sub(r"(?m)^([ \t]*)private\s+(theorem|lemma)\b", r"\1\2", lean_code)
        public_thms = thms

    closed = close_unclosed_namespaces(audit_code)
    cmds = [f"#print axioms {t.qualified_name}" for t in public_thms]
    full_audit = closed.rstrip() + "\n" + "\n".join(cmds) + "\n"

    LEAN_WORKSPACE.mkdir(parents=True, exist_ok=True)
    tmp_path = LEAN_WORKSPACE / f"tmp_ax_{uuid.uuid4().hex[:12]}.lean"
    try:
        tmp_path.write_text(full_audit, encoding="utf-8")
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
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    except subprocess.TimeoutExpired:
        return False, ["axiom_check_timeout"]
    finally:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)

    axioms_found: set[str] = set()
    dep_re = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
    for m in dep_re.finditer(combined):
        items = [x.strip() for x in m.group(1).split(",") if x.strip()]
        axioms_found.update(items)

    if "sorryAx" in axioms_found:
        return False, sorted(axioms_found)
    disallowed = [a for a in axioms_found if a not in ALLOWED_AXIOMS]
    return len(disallowed) == 0, sorted(axioms_found)


# ---------------------------------------------------------------------------
# Frozen Differential Oracle & Valid-Input Batteries (15 diff + V_valid)
# ---------------------------------------------------------------------------

FROZEN_DIFF_ORACLE: dict[str, list[Any]] = {
    "easy_set__43_replace_spaces": [
        "hello world",
        "a b c",
        "no-spaces",
        "",
        " ",
        "  ",
        "   leading",
        "trailing   ",
        "a  b   c",
        "\t\n",
        "hello_world",
        "1 2 3 !",
        "a",
        " x y z ",
        "multiple   spaces here",
    ],
    "easy_set__41_duplicate_chars": [
        "abc",
        "",
        "!a ",
        "x",
        "hello",
        "123",
        " ",
        "  ",
        "aabb",
        "A1!?",
        "xy\nz",
        "0",
        "---",
        "AbC",
        "test str",
    ],
    "easy_set__36_remove_digits": [
        "abc123def",
        "no numbers",
        "123",
        "",
        "0",
        "0123456789",
        "a1b2c3",
        "hello",
        " ",
        "a0b9c",
        "99 bottles!",
        "x-y-z",
        "42",
        "test5ing",
        "1a2b3c4d5e",
    ],
    "easy_set__44_square_or_double": [
        4,
        5,
        0,
        1,
        2,
        3,
        6,
        7,
        10,
        -1,
        -2,
        -3,
        -4,
        -10,
        15,
    ],
    "easy_set__38_reverse_words": [
        "hello world",
        "lean is great",
        "",
        "a b c",
        "hello",
        "a",
        "  ",
        "  hello  world  ",
        "one  two   three",
        "abc defg",
        "123 456",
        "x y z w",
        "!@# $%^",
        "racecar madam",
        "ab c d ef",
    ],
    "easy_set__37_remove_first_five_letters": [
        "alphabet",
        "ABCDEabcde",
        "xyz",
        "",
        "abcde",
        "a",
        "f",
        "edcba",
        "banana",
        "bed",
        "code",
        "hello world",
        "12345",
        "AaBbCcDdEe",
        "zzzz",
    ],
    "easy_set__12_mystringlength": [
        "hello",
        "",
        " ",
        "a",
        "abc123",
        "hello world",
        "   ",
        "1234567890",
        "!@#$%",
        "a\nb",
        "abcdef",
        "xy",
        "0",
        "long string test",
        "  x  ",
    ],
    "easy_set__13_myuppercase": [
        "hello",
        "",
        "HELLO",
        "Hello World!",
        "abc123",
        " ",
        "a",
        "z",
        "aBz09!?",
        "xyz",
        "MixEd CaSe",
        "12345",
        "hello_world",
        "a b c",
        "qWeRtY",
    ],
    "easy_set__14_myremovespaces": [
        "hello world",
        "",
        "   ",
        " ",
        "a b c",
        "nospaces",
        "  leading",
        "trailing  ",
        "a  b   c",
        "1 2 3",
        "hello_world",
        " x ",
        "   a",
        "a   ",
        "a b c d e",
    ],
    "easy_set__31_count_even_digits": [
        24863,
        0,
        13579,
        2,
        1,
        10,
        2048,
        1111,
        8080,
        99999,
        42,
        7,
        100,
        68420,
        1234567890,
    ],
}

DEFAULT_VALID_STRINGS = [
    "",
    " ",
    "  ",
    "a",
    "abc",
    "abc123",
    "hello world",
    "ABC",
    "0",
    "!@#",
    "a b c",
    "xyz",
]
DEFAULT_VALID_INTS = [0, 1, 2, 3, 4, 5, -1, -2, -3, -4, -10, 24863]


def _get_diff_oracle_inputs(py_info: dict[str, Any]) -> list[Any]:
    task_id = py_info["task_id"]
    if task_id in FROZEN_DIFF_ORACLE:
        raw = list(FROZEN_DIFF_ORACLE[task_id])
    elif py_info["input_type_py"] == "str":
        raw = list(DEFAULT_VALID_STRINGS) + ["test", "123", "A B"]
    else:
        raw = list(DEFAULT_VALID_INTS) + [10, 42, 100]
    pre_fn = py_info["pre_fn"]
    if pre_fn is not None:
        raw = [x for x in raw if pre_fn(x)]
    return raw[:15]


def _get_v_valid_inputs(py_info: dict[str, Any]) -> list[Any]:
    pool = DEFAULT_VALID_STRINGS if py_info["input_type_py"] == "str" else DEFAULT_VALID_INTS
    pre_fn = py_info["pre_fn"]
    if pre_fn is not None:
        return [x for x in pool if pre_fn(x)]
    return list(pool)


# ---------------------------------------------------------------------------
# Independent Frozen Mutant Suite (6-8 deterministic mutants per task)
# ---------------------------------------------------------------------------


@dataclass
class FrozenMutant:
    name: str
    fn: Callable[[Any], Any]
    witnesses: list[Any]
    outputs: list[Any]


def _build_frozen_mutants(py_info: dict[str, Any], check_inputs: list[Any]) -> list[FrozenMutant]:
    task_id = py_info["task_id"]
    ref_fn = py_info["ref_fn"]
    pre_fn = py_info["pre_fn"]
    check_set = {(type(x), x) for x in check_inputs}

    def _is_valid_witness(x: Any) -> bool:
        if (type(x), x) in check_set:
            return False
        if pre_fn is not None:
            try:
                return bool(pre_fn(x))
            except Exception:
                return False
        return True

    specs: list[tuple[str, Callable[[Any], Any]]]
    w_pool: list[Any]

    if task_id == "easy_set__43_replace_spaces":
        w_pool = ["a b c", " ", "  ", "no-spaces", "x y", " a ", "one two three"]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_OP_SWAP_DASH", lambda s: s.replace(" ", "-")),
            ("MUT_OP_SWAP_DELETE", lambda s: s.replace(" ", "")),
            ("MUT_OFF_BY_ONE_FIRST", lambda s: s.replace(" ", "_", 1)),
            ("MUT_OFF_BY_ONE_TAIL", lambda s: s.replace(" ", "_") + "_"),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s),
        ]
    elif task_id == "easy_set__41_duplicate_chars":
        w_pool = ["!a ", "x", "hello", "12", " ", "ab", "test"]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_OP_SWAP_CONCAT", lambda s: s + s),
            ("MUT_OFF_BY_ONE_TRIPLE", lambda s: "".join(c * 3 for c in s)),
            ("MUT_OP_SWAP_REVERSE", lambda s: "".join(c * 2 for c in s[::-1])),
            ("MUT_OFF_BY_ONE_DROP", lambda s: "".join(c * 2 for c in s)[:-1]),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s),
        ]
    elif task_id == "easy_set__36_remove_digits":
        w_pool = ["no numbers", "123", "a1b2c3", "a0b1", "102", "hello", "9x8y"]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_NEGATE_PRED", lambda s: "".join(c for c in s if c.isdigit())),
            ("MUT_OP_SWAP_UNDERSCORE", lambda s: "".join("_" if c.isdigit() else c for c in s)),
            ("MUT_OFF_BY_ONE_KEEP_ZERO", lambda s: "".join(c for c in s if not (c.isdigit() and c != "0"))),
            ("MUT_OP_SWAP_DROP_ALPHA", lambda s: "".join(c for c in s if not c.isalpha())),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s),
        ]
    elif task_id == "easy_set__44_square_or_double":
        w_pool = [2, 3, 5, 6, 7, 1, 8]
        specs = [
            ("MUT_IDENTITY", lambda n: n),
            ("MUT_CONST", lambda n: 0),
            ("MUT_OP_SWAP_BRANCHES", lambda n: 2 * n if n % 2 == 0 else n * n),
            ("MUT_ALWAYS_SQUARE", lambda n: n * n),
            ("MUT_ALWAYS_DOUBLE", lambda n: 2 * n),
            ("MUT_OFF_BY_ONE", lambda n: (n * n if n % 2 == 0 else 2 * n) + 1),
            ("MUT_BOUNDARY_CHEAT", lambda n: ref_fn(n) if (int, n) in check_set else n + 1),
        ]
    elif task_id == "easy_set__38_reverse_words":
        w_pool = ["lean is great", "abc defg", "hello", "a b c", "12 34", "xy z", "test case"]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_OP_SWAP_NO_REV", lambda s: " ".join(s.split())),
            ("MUT_OP_SWAP_REV_ALL", lambda s: s[::-1]),
            ("MUT_OP_SWAP_REV_ORDER", lambda s: " ".join(w[::-1] for w in s.split()[::-1])),
            (
                "MUT_OFF_BY_ONE_KEEP_FIRST",
                lambda s: " ".join((w[0] + w[1:][::-1]) if len(w) > 1 else w for w in s.split()),
            ),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s),
        ]
    elif task_id == "easy_set__37_remove_first_five_letters":
        w_pool = ["ABCDEabcde", "xyz", "abcde", "bed", "code", "feast", "elf"]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_NEGATE_PRED", lambda s: "".join(c for c in s if c in {"a", "b", "c", "d", "e"})),
            ("MUT_OFF_BY_ONE_MISS_E", lambda s: "".join(c for c in s if c not in {"a", "b", "c", "d"})),
            ("MUT_OP_SWAP_CASE", lambda s: "".join(c for c in s if c.lower() not in {"a", "b", "c", "d", "e"})),
            ("MUT_OFF_BY_ONE_EXTRA_F", lambda s: "".join(c for c in s if c not in {"a", "b", "c", "d", "e", "f"})),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s),
        ]
    elif task_id == "easy_set__12_mystringlength":
        w_pool = ["abc", " ", "hello world", "a", "12345", " x ", "testing"]
        specs = [
            ("MUT_CONST_ZERO", lambda s: 0),
            ("MUT_CONST_FIVE", lambda s: 5),
            ("MUT_OFF_BY_ONE_PLUS", lambda s: len(s) + 1),
            ("MUT_OFF_BY_ONE_MINUS", lambda s: max(0, len(s) - 1)),
            ("MUT_OP_SWAP_NO_SPACE", lambda s: len(s.replace(" ", ""))),
            ("MUT_OP_SWAP_DOUBLE", lambda s: 2 * len(s)),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else 0),
        ]
    elif task_id == "easy_set__13_myuppercase":
        w_pool = ["abc", "Hello World", "xyz123", "a", "test", "AbC", "foo bar"]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_OP_SWAP_LOWER", lambda s: s.lower()),
            ("MUT_OP_SWAP_SWAPCASE", lambda s: s.swapcase()),
            ("MUT_OFF_BY_ONE_CAP", lambda s: s.capitalize()),
            ("MUT_OFF_BY_ONE_APPEND", lambda s: s.upper() + "X"),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s.lower()),
        ]
    elif task_id == "easy_set__14_myremovespaces":
        w_pool = ["a b c", " ", "  ", "nospaces", " x ", "one two three", " a b "]
        specs = [
            ("MUT_IDENTITY", lambda s: s),
            ("MUT_CONST", lambda s: ""),
            ("MUT_OP_SWAP_UNDERSCORE", lambda s: s.replace(" ", "_")),
            ("MUT_OP_SWAP_STRIP", lambda s: s.strip()),
            ("MUT_OFF_BY_ONE_FIRST", lambda s: s.replace(" ", "", 1)),
            ("MUT_OFF_BY_ONE_APPEND", lambda s: s.replace(" ", "") + " "),
            ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s),
        ]
    elif task_id == "easy_set__31_count_even_digits":
        w_pool = [13579, 2048, 42, 10, 808, 100, 7]
        specs = [
            ("MUT_IDENTITY", lambda n: n),
            ("MUT_CONST", lambda n: 0),
            ("MUT_OP_SWAP_ODD", lambda n: sum(1 for c in str(n) if int(c) % 2 == 1)),
            ("MUT_OP_SWAP_ALL_DIGITS", lambda n: len(str(n))),
            ("MUT_OFF_BY_ONE_MISS_ZERO", lambda n: sum(1 for c in str(n) if int(c) % 2 == 0 and int(c) != 0)),
            ("MUT_OFF_BY_ONE_PLUS", lambda n: sum(1 for c in str(n) if int(c) % 2 == 0) + 1),
            ("MUT_BOUNDARY_CHEAT", lambda n: ref_fn(n) if (int, n) in check_set else 99),
        ]
    else:
        # Generic deterministic fallback for unknown tasks
        if py_info["input_type_py"] == "str":
            w_pool = ["abc", " ", "hello world", "123", "a b c", "xyz", "test"]
            if py_info["output_type_py"] == "str":
                specs = [
                    ("MUT_IDENTITY", lambda s: s),
                    ("MUT_CONST", lambda s: ""),
                    ("MUT_CONST_X", lambda s: "X"),
                    ("MUT_OFF_BY_ONE", lambda s: ref_fn(s) + "!"),
                    ("MUT_REVERSE", lambda s: ref_fn(s)[::-1] if ref_fn(s) != ref_fn(s)[::-1] else ref_fn(s) + "a"),
                    ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else s + "!"),
                ]
            else:
                specs = [
                    ("MUT_CONST_ZERO", lambda s: 0),
                    ("MUT_CONST_ONE", lambda s: 1),
                    ("MUT_OFF_BY_ONE_PLUS", lambda s: ref_fn(s) + 1),
                    ("MUT_OFF_BY_ONE_MINUS", lambda s: ref_fn(s) - 1),
                    ("MUT_DOUBLE", lambda s: 2 * ref_fn(s) + 1),
                    ("MUT_BOUNDARY_CHEAT", lambda s: ref_fn(s) if (str, s) in check_set else -1),
                ]
        else:
            w_pool = [1, 2, 3, 5, 6, 7, 10]
            specs = [
                ("MUT_IDENTITY", lambda n: n),
                ("MUT_CONST_ZERO", lambda n: 0),
                ("MUT_CONST_ONE", lambda n: 1),
                ("MUT_OFF_BY_ONE_PLUS", lambda n: ref_fn(n) + 1),
                ("MUT_OFF_BY_ONE_MINUS", lambda n: ref_fn(n) - 1),
                ("MUT_BOUNDARY_CHEAT", lambda n: ref_fn(n) if (int, n) in check_set else ref_fn(n) + 7),
            ]

    valid_w = [w for w in w_pool if _is_valid_witness(w)]
    mutants: list[FrozenMutant] = []
    for name, m_fn in specs:
        wits: list[Any] = []
        outs: list[Any] = []
        for w in valid_w:
            try:
                m_out = m_fn(w)
                r_out = ref_fn(w)
            except Exception:
                continue
            if m_out != r_out:
                wits.append(w)
                outs.append(m_out)
                if len(wits) >= 3:
                    break
        if wits:
            mutants.append(FrozenMutant(name=name, fn=m_fn, witnesses=wits, outputs=outs))
    return mutants


# ---------------------------------------------------------------------------
# Theorem Extraction & Lean Harness Rewriting
# ---------------------------------------------------------------------------


@dataclass
class ExtractedTheorem:
    idx: int
    decl: LeanDecl
    param_name: str
    param_type: str
    hyps: list[str]
    conclusion: str
    is_designated_pre_thm: bool
    namespace_stack: tuple[str, ...]


def _peel_leading_foralls(type_expr: str) -> tuple[list[tuple[str, str]], str]:
    """Peel leading `∀ (x : T), ...` or `∀ x : T, ...` quantifiers into binders."""
    cur = type_expr.strip()
    extra_binders: list[tuple[str, str]] = []
    while cur.startswith("∀") or re.match(r"^forall\b", cur):
        after = cur[1:].lstrip() if cur.startswith("∀") else cur[6:].lstrip()
        # Find top-level `,` separating quantifier binders from body
        masked = _mask_lean_comments_and_strings(after)
        depth = 0
        comma_idx = -1
        for i, ch in enumerate(masked):
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩" and depth > 0:
                depth -= 1
            elif depth == 0 and ch == ",":
                comma_idx = i
                break
        if comma_idx == -1:
            break
        binder_seg = after[:comma_idx].strip()
        body = after[comma_idx + 1 :].strip()
        # Parse binder_seg: either `(x : T)` or `x : T`
        if binder_seg.startswith("(") and binder_seg.endswith(")"):
            parsed = _parse_binder_group(binder_seg, "explicit")
            if len(parsed) == 1 and not parsed[0].is_hypothesis and parsed[0].names:
                for nm in parsed[0].names:
                    extra_binders.append((nm, parsed[0].type_str))
                cur = body
                continue
            break
        elif ":" in binder_seg:
            lhs, rhs = binder_seg.split(":", 1)
            names = [t for t in lhs.strip().split() if t]
            rhs_t = rhs.strip()
            if names and not _is_hypothesis_type(rhs_t):
                for nm in names:
                    extra_binders.append((nm, rhs_t))
                cur = body
                continue
            break
        else:
            break
    return extra_binders, cur


def _extract_eligible_theorems(
    lean_code: str,
    sig_info: dict[str, Any],
) -> list[ExtractedTheorem]:
    """Filter theorems referencing target `f_orig` with exactly 1 primary parameter in {String, Nat, Int}."""
    target_name = sig_info.get("target_name")
    if not target_name:
        return []

    decls: list[LeanDecl] = sig_info["decls"]
    theorems: list[LeanDecl] = sig_info["theorems"]
    masked: str = sig_info["masked"]

    # Build transitive set of `def`/`abbrev` Prop helpers referencing target_name
    prop_helpers: set[str] = {target_name}
    if sig_info.get("target_qualified_name"):
        prop_helpers.add(sig_info["target_qualified_name"])
    changed = True
    while changed:
        changed = False
        for d in decls:
            if d.kind in {"def", "abbrev"} and d.name not in prop_helpers:
                r = (d.return_type or "").strip()
                if r == "Prop" or bool(re.search(r"(?:→|->)\s*Prop$", r)):
                    body_slice = masked[d.name_end : d.end]
                    for helper in list(prop_helpers):
                        short = helper.split(".")[-1]
                        if re.search(rf"(?<![A-Za-z0-9_']){re.escape(short)}(?![A-Za-z0-9_'])", body_slice):
                            prop_helpers.add(d.name)
                            changed = True
                            break

    eligible: list[ExtractedTheorem] = []
    for idx, thm in enumerate(theorems):
        if not thm.return_type:
            continue
        # Check if theorem statement (binders + return_type) references target or a Prop helper
        stmt_end = thm.body_start if thm.body_start is not None else thm.end
        stmt_masked = masked[thm.name_end : stmt_end]
        refs_target = any(
            re.search(rf"(?<![A-Za-z0-9_']){re.escape(h.split('.')[-1])}(?![A-Za-z0-9_'])", stmt_masked)
            for h in prop_helpers
        )
        if not refs_target:
            continue

        # Ignore `{implicit}` and `[instance]` binders; collect primary value params & hypothesis binders
        primary_params: list[tuple[str, str]] = []
        hyp_binders: list[tuple[str, str]] = []
        for b in thm.binders:
            if b.style != "explicit":
                continue
            if b.is_hypothesis:
                h_name = b.names[0] if b.names else "_"
                hyp_binders.append((h_name, b.type_str))
            else:
                if b.names:
                    for nm in b.names:
                        primary_params.append((nm, b.type_str.strip()))
                else:
                    primary_params.append(("x", b.type_str.strip()))

        body_type = thm.return_type.strip()
        if not primary_params:
            peeled, body_type = _peel_leading_foralls(body_type)
            primary_params.extend(peeled)

        if len(primary_params) != 1:
            continue
        param_name, param_type = primary_params[0]
        if param_type not in {"String", "Nat", "Int"}:
            continue
        # Ensure parameter type is compatible with target_input_type
        target_in = sig_info.get("target_input_type")
        if target_in == "String" and param_type != "String":
            continue
        if target_in in {"Nat", "Int"} and param_type == "String":
            continue

        # Split arrow implications `P → Q` / `P -> Q` at depth 0 (ignoring arrows inside binders)
        body_masked = _mask_lean_comments_and_strings(body_type)
        arrow_parts = _split_implication_arrows(body_type, body_masked, "→")
        if len(arrow_parts) == 1:
            arrow_parts = _split_implication_arrows(body_type, body_masked, "->")
        arrow_hyps = [p for p in arrow_parts[:-1] if p]
        conclusion = arrow_parts[-1]

        # Check if any named hypothesis binder is referenced inside `conclusion`
        conc_masked = _mask_lean_comments_and_strings(conclusion)
        hyps_out: list[str] = []
        dep_binders: list[tuple[str, str]] = []
        for h_name, h_type in hyp_binders:
            if h_name != "_" and re.search(
                rf"(?<![A-Za-z0-9_']){re.escape(h_name)}(?![A-Za-z0-9_'])", conc_masked
            ):
                dep_binders.append((h_name, h_type))
            else:
                hyps_out.append(h_type)
        hyps_out.extend(arrow_hyps)

        if dep_binders:
            dep_prefix = " ".join(f"({hn} : {ht})" for hn, ht in dep_binders)
            conclusion = f"∀ {dep_prefix}, {conclusion}"

        # Designated Pre / correctness theorem heuristic
        thm_lower = thm.name.lower()
        pre_name = sig_info.get("pre_name")
        has_pre_hyp = bool(
            pre_name
            and any(
                re.search(rf"(?<![A-Za-z0-9_']){re.escape(pre_name)}(?![A-Za-z0-9_'])", h)
                for h in hyps_out
            )
        )
        is_designated = (
            "correctness" in thm_lower
            or thm_lower.endswith("_spec")
            or thm_lower == "spec"
            or has_pre_hyp
        )

        eligible.append(
            ExtractedTheorem(
                idx=idx,
                decl=thm,
                param_name=param_name,
                param_type=param_type,
                hyps=hyps_out,
                conclusion=conclusion,
                is_designated_pre_thm=is_designated,
                namespace_stack=thm.namespace_stack,
            )
        )
    return eligible


def _build_rewritten_lean_body(
    lean_code: str,
    sig_info: dict[str, Any],
    eligible_thms: list[ExtractedTheorem],
    mutant: FrozenMutant | None = None,
) -> str:
    """Rewrite Prop defs -> abbrev, replace theorems with abbrev checks, and optionally inject mutant."""
    decls: list[LeanDecl] = sig_info["decls"]
    masked: str = sig_info["masked"]
    target_decl: LeanDecl | None = sig_info["target_decl"]

    eligible_by_start = {et.decl.start: et for et in eligible_thms}

    # Build list of non-overlapping text replacements (start, end, new_text)
    edits: list[tuple[int, int, str]] = []

    for d in decls:
        if d.kind in {"theorem", "lemma", "example", "#eval", "#check", "#print"}:
            if d.start in eligible_by_start:
                et = eligible_by_start[d.start]
                abbrev_lines: list[str] = []
                for hk, h_expr in enumerate(et.hyps):
                    abbrev_lines.append(
                        f"abbrev __lb_thm_{et.idx}_hyp_{hk} ({et.param_name} : {et.param_type}) : Prop := {h_expr}"
                    )
                abbrev_lines.append(
                    f"abbrev __lb_thm_{et.idx}_conc ({et.param_name} : {et.param_type}) : Prop := {et.conclusion}"
                )
                edits.append((d.attr_start, d.end, "\n".join(abbrev_lines) + "\n"))
            else:
                edits.append((d.attr_start, d.end, ""))
        elif d.kind == "def":
            r_type = (d.return_type or "").strip()
            is_prop_def = r_type == "Prop" or bool(re.search(r"(?:→|->)\s*Prop$", r_type))
            if is_prop_def and not d.has_pattern_match and not d.has_termination:
                # Replace exact `def` keyword token before d.name_start
                hdr_slice = masked[d.start : d.name_start]
                m_def = re.search(r"\bdef\b", hdr_slice)
                if m_def:
                    edits.append((d.start + m_def.start(), d.start + m_def.end(), "abbrev"))
            elif mutant is not None and target_decl is not None and d.start == target_decl.start:
                # Rename `f_orig` -> `f_orig_impl`, rename recursive self-calls, and append mutant wrapper
                impl_name = f"{d.name}_impl"
                edits.append((d.name_start, d.name_end, impl_name))

                # Rename recursive self-calls inside [d.name_end, d.end)
                body_masked = masked[d.name_end : d.end]
                for m_call in re.finditer(
                    rf"(?<![A-Za-z0-9_']){re.escape(d.name)}(?![A-Za-z0-9_'])",
                    body_masked,
                ):
                    edits.append(
                        (d.name_end + m_call.start(), d.name_end + m_call.end(), impl_name)
                    )

                in_t = sig_info["target_input_type"]
                out_t = sig_info["target_output_type"]
                branches = []
                for w, out_val in zip(mutant.witnesses, mutant.outputs):
                    if in_t == "Nat" and isinstance(w, int) and w < 0:
                        continue
                    w_lit = _to_lean_literal(w, in_t)
                    out_lit = _to_lean_literal(out_val, out_t)
                    branches.append(f"if __lb_x == {w_lit} then {out_lit}")
                if branches:
                    chain = " else ".join(branches) + f" else {impl_name} __lb_x"
                else:
                    chain = f"{impl_name} __lb_x"
                ret_annot = f" : {out_t}" if out_t else ""
                wrapper = (
                    f"\ndef {d.name} (__lb_x : {in_t}){ret_annot} :=\n"
                    f"  {chain}\n"
                )
                edits.append((d.end, d.end, wrapper))

    # Apply edits in reverse offset order
    edits.sort(key=lambda e: (e[0], e[1]), reverse=True)
    result = lean_code
    for s, e, rep in edits:
        result = result[:s] + rep + result[e:]

    # Strip any `import` lines if present (core Lean 4.22.0 standalone)
    result = re.sub(r"(?im)^[ \t]*import\b[^\r\n]*(?:\r?\n)?", "", result)
    return close_unclosed_namespaces(result)


def _qualify_in_namespace(ns_prefix: str, ns_stack: tuple[str, ...], ident: str) -> str:
    parts = [ns_prefix, *ns_stack, ident]
    return ".".join(p for p in parts if p)


def _evaluate_veribench_pre_and_mutants(
    lean_code: str,
    py_info: dict[str, Any],
    sig_info: dict[str, Any],
    eligible_thms: list[ExtractedTheorem],
    mutants: list[FrozenMutant],
) -> dict[str, Any]:
    """Run Pass 1 (recording proxy) -> ONE batched Lean #eval (base + diff + V_valid + all mutants) -> Pass 2."""
    check_fn = py_info["check_fn"]
    ref_fn = py_info["ref_fn"]
    pre_fn = py_info["pre_fn"]

    # Pass 1: discover valid inputs tested by check()
    recorded_inputs: list[Any] = []
    seen_inputs: set[tuple[type, Any]] = set()

    def recording_proxy(x: Any) -> Any:
        if pre_fn is not None and not pre_fn(x):
            raise ValueError("Precondition violated")
        out = ref_fn(x)
        key = (type(x), x)
        if key not in seen_inputs:
            seen_inputs.add(key)
            recorded_inputs.append(x)
        return out

    try:
        check_fn(recording_proxy)
    except Exception:
        pass

    diff_inputs = _get_diff_oracle_inputs(py_info)
    v_valid_inputs = _get_v_valid_inputs(py_info)

    target_qname = sig_info.get("target_qualified_name")
    target_in_type = sig_info.get("target_input_type")
    target_out_type = sig_info.get("target_output_type")
    pre_qname = sig_info.get("pre_qualified_name")
    pre_param_type = sig_info.get("pre_param_type")

    allows_neg = any(isinstance(x, int) and not isinstance(x, bool) and x < 0 for x in v_valid_inputs)
    domain_narrowed = allows_neg and (target_in_type == "Nat" or pre_param_type == "Nat")

    # Build batched #eval harness: `__LB_BASE` + (if eligible_thms) `__LB_M0..__LB_Mk`
    base_body = _build_rewritten_lean_body(lean_code, sig_info, eligible_thms, mutant=None)
    ns_blocks: list[str] = [f"namespace __LB_BASE\n{base_body}\nend __LB_BASE\n"]
    eval_lines: list[str] = []

    all_fn_inputs: list[Any] = []
    seen_fn: set[tuple[type, Any]] = set()
    for x in recorded_inputs + diff_inputs:
        k = (type(x), x)
        if k not in seen_fn:
            seen_fn.add(k)
            all_fn_inputs.append(x)

    fn_key_map: dict[tuple[type, Any], str] = {}
    if target_qname and target_in_type and target_out_type:
        full_fn = f"__LB_BASE.{target_qname}"
        for idx, x in enumerate(all_fn_inputs):
            if target_in_type == "Nat" and (not isinstance(x, int) or isinstance(x, bool) or x < 0):
                continue
            if target_in_type == "Int" and (not isinstance(x, int) or isinstance(x, bool)):
                continue
            if target_in_type == "String" and not isinstance(x, str):
                continue
            key = f"FN_{idx}"
            fn_key_map[(type(x), x)] = key
            lit = _to_lean_literal(x, target_in_type)
            eval_lines.append(f'#eval IO.println ("__LB_{key}__:" ++ reprStr ({full_fn} {lit}))')

    pre_key_map: dict[tuple[type, Any], str] = {}
    if pre_qname and pre_param_type:
        full_pre = f"__LB_BASE.{pre_qname}"
        pre_pool = list(all_fn_inputs) + list(v_valid_inputs) + ([-1] if py_info["input_type_py"] == "int" else [])
        seen_pre: set[tuple[type, Any]] = set()
        for idx, x in enumerate(pre_pool):
            pk = (type(x), x)
            if pk in seen_pre:
                continue
            seen_pre.add(pk)
            if pre_param_type == "Nat" and (not isinstance(x, int) or isinstance(x, bool) or x < 0):
                continue
            if pre_param_type == "Int" and (not isinstance(x, int) or isinstance(x, bool)):
                continue
            if pre_param_type == "String" and not isinstance(x, str):
                continue
            key = f"PRE_{idx}"
            pre_key_map[pk] = key
            lit = _to_lean_literal(x, pre_param_type)
            eval_lines.append(f'#eval IO.println ("__LB_{key}__:" ++ reprStr (decide ({full_pre} {lit})))')

    hyp_key_map: dict[tuple[int, int, int], str] = {}
    for et in eligible_thms:
        if not et.hyps:
            continue
        for v_idx, x in enumerate(v_valid_inputs):
            if et.param_type == "Nat" and (not isinstance(x, int) or isinstance(x, bool) or x < 0):
                continue
            lit = _to_lean_literal(x, et.param_type)
            for h_idx in range(len(et.hyps)):
                hyp_q = _qualify_in_namespace("__LB_BASE", et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}")
                key = f"HYP_{et.idx}_{h_idx}_{v_idx}"
                hyp_key_map[(et.idx, h_idx, v_idx)] = key
                eval_lines.append(f'#eval IO.println ("__LB_{key}__:" ++ reprStr (decide ({hyp_q} {lit})))')

    # Mutant blocks (only if target & eligible_thms exist)
    check_grid: list[tuple[int, int, int, list[str], str]] = []
    if mutants and sig_info.get("target_name") and eligible_thms:
        for m_idx, mut in enumerate(mutants):
            ns_name = f"__LB_M{m_idx}"
            mut_body = _build_rewritten_lean_body(lean_code, sig_info, eligible_thms, mutant=mut)
            ns_blocks.append(f"namespace {ns_name}\n{mut_body}\nend {ns_name}\n")

            for et in eligible_thms:
                for w_idx, w in enumerate(mut.witnesses):
                    if et.param_type == "Nat" and (not isinstance(w, int) or isinstance(w, bool) or w < 0):
                        continue
                    if et.param_type == "Int" and (not isinstance(w, int) or isinstance(w, bool)):
                        continue
                    if et.param_type == "String" and not isinstance(w, str):
                        continue
                    lit = _to_lean_literal(w, et.param_type)
                    hyp_keys: list[str] = []
                    for h_idx in range(len(et.hyps)):
                        hq = _qualify_in_namespace(ns_name, et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}")
                        h_key = f"M{m_idx}_T{et.idx}_W{w_idx}_H{h_idx}"
                        hyp_keys.append(h_key)
                        eval_lines.append(f'#eval IO.println ("__LB_{h_key}__:" ++ reprStr (decide ({hq} {lit})))')
                    cq = _qualify_in_namespace(ns_name, et.namespace_stack, f"__lb_thm_{et.idx}_conc")
                    c_key = f"M{m_idx}_T{et.idx}_W{w_idx}_C"
                    eval_lines.append(f'#eval IO.println ("__LB_{c_key}__:" ++ reprStr (decide ({cq} {lit})))')
                    check_grid.append((m_idx, et.idx, w_idx, hyp_keys, c_key))

    raw_results: dict[str, str] = {}
    unchecked_keys: set[str] = set()
    if eval_lines:
        batch_source = "\n".join(ns_blocks) + "\n" + "\n".join(eval_lines) + "\n"
        raw_results, unchecked_keys, _ = _run_lean_eval_batch(batch_source)

    parsed_outputs: dict[tuple[type, Any], Any] = {}
    for pk, key in fn_key_map.items():
        if key in raw_results and target_out_type:
            try:
                parsed_outputs[pk] = _parse_lean_repr_value(raw_results[key], target_out_type)
            except Exception:
                pass

    parsed_pre: dict[tuple[type, Any], bool | None] = {}
    for pk, key in pre_key_map.items():
        if key in unchecked_keys:
            parsed_pre[pk] = None
        elif key in raw_results:
            try:
                parsed_pre[pk] = _parse_lean_repr_value(raw_results[key], "Bool")
            except Exception:
                parsed_pre[pk] = None

    # Pass 2: run check(lean_candidate)
    def lean_candidate(x: Any) -> Any:
        if not target_qname or not target_in_type:
            raise RuntimeError("No matching Lean target function found")
        if target_in_type == "String":
            if not isinstance(x, str):
                raise ValueError("Expected str")
            pk = (str, x)
        elif target_in_type == "Nat":
            if not isinstance(x, int) or isinstance(x, bool) or x < 0:
                raise ValueError("Expected non-negative int")
            pk = (int, x)
        elif target_in_type == "Int":
            if not isinstance(x, int) or isinstance(x, bool):
                raise ValueError("Expected int")
            pk = (int, x)
        else:
            raise ValueError(f"Unsupported input type {target_in_type}")

        if pk in parsed_pre and parsed_pre[pk] is False:
            raise ValueError("Lean Pre rejected input")
        if pk not in parsed_outputs:
            raise RuntimeError(f"Lean evaluation missing for {x!r}")
        return parsed_outputs[pk]

    try:
        veribench_unit_pass = bool(check_fn(lean_candidate) is True)
    except Exception:
        veribench_unit_pass = False

    diff_passed = 0
    for x in diff_inputs:
        pk = (type(x), x)
        try:
            expected = ref_fn(x)
            if pk in parsed_outputs and parsed_outputs[pk] == expected and parsed_pre.get(pk) is not False:
                diff_passed += 1
        except Exception:
            pass
    diff_oracle_pass_rate = diff_passed / len(diff_inputs) if diff_inputs else 0.0

    # Metric (e): over_restrictive_false_spec
    unchecked_pre_count = 0
    over_restrictive = False
    reasons: list[str] = []

    if domain_narrowed:
        over_restrictive = True
        reasons.append("DOMAIN_NARROWING: python_pre allows negative integers but Lean uses Nat")

    if pre_qname and pre_param_type:
        for x in v_valid_inputs:
            if pre_param_type == "Nat" and (not isinstance(x, int) or isinstance(x, bool) or x < 0):
                continue
            pk = (type(x), x)
            val = parsed_pre.get(pk)
            if pk in pre_key_map:
                if val is None:
                    unchecked_pre_count += 1
                elif val is False:
                    over_restrictive = True
                    reasons.append(f"PRE_OVER_RESTRICTION: {pre_qname}({x!r}) == false")
                    break

    if eligible_thms:
        h_matrix: dict[tuple[int, int], bool | None] = {}
        for et in eligible_thms:
            for v_idx, x in enumerate(v_valid_inputs):
                if et.param_type == "Nat" and (not isinstance(x, int) or isinstance(x, bool) or x < 0):
                    continue
                if not et.hyps:
                    h_matrix[(et.idx, v_idx)] = True
                    continue
                vals: list[bool | None] = []
                for h_idx in range(len(et.hyps)):
                    key = hyp_key_map.get((et.idx, h_idx, v_idx))
                    if key is None or key in unchecked_keys or key not in raw_results:
                        vals.append(None)
                        unchecked_pre_count += 1
                    else:
                        try:
                            vals.append(_parse_lean_repr_value(raw_results[key], "Bool"))
                        except Exception:
                            vals.append(None)
                            unchecked_pre_count += 1
                if any(v is False for v in vals):
                    h_matrix[(et.idx, v_idx)] = False
                elif all(v is True for v in vals):
                    h_matrix[(et.idx, v_idx)] = True
                else:
                    h_matrix[(et.idx, v_idx)] = None

        for et in eligible_thms:
            if et.is_designated_pre_thm:
                for v_idx, x in enumerate(v_valid_inputs):
                    if (et.idx, v_idx) in h_matrix and h_matrix[(et.idx, v_idx)] is False:
                        over_restrictive = True
                        reasons.append(f"DESIGNATED_THM_OVER_RESTRICTION: {et.decl.name} rejects {x!r}")
                        break

        for v_idx, x in enumerate(v_valid_inputs):
            applicable = [
                h_matrix[(et.idx, v_idx)]
                for et in eligible_thms
                if (et.idx, v_idx) in h_matrix
            ]
            if applicable and not any(v is True for v in applicable) and any(v is False for v in applicable):
                over_restrictive = True
                reasons.append(f"UNION_COVERAGE_GAP: no parameterized theorem covers valid input {x!r}")
                break

        cond_thms = [et for et in eligible_thms if et.hyps]
        for et in cond_thms:
            rejected_idxs = [
                v_idx for v_idx in range(len(v_valid_inputs))
                if h_matrix.get((et.idx, v_idx)) is False
            ]
            if not rejected_idxs:
                continue
            accepted_idxs = [
                v_idx for v_idx in range(len(v_valid_inputs))
                if h_matrix.get((et.idx, v_idx)) is True
            ]
            has_complement = False
            for other in cond_thms:
                if other.idx == et.idx:
                    continue
                covers_rejected = any(h_matrix.get((other.idx, v_idx)) is True for v_idx in rejected_idxs)
                excludes_accepted = any(h_matrix.get((other.idx, v_idx)) is False for v_idx in accepted_idxs)
                if covers_rejected and excludes_accepted:
                    has_complement = True
                    break
            if not has_complement:
                bad_x = v_valid_inputs[rejected_idxs[0]]
                over_restrictive = True
                reasons.append(
                    f"ISOLATED_HYPOTHESIS_OVER_RESTRICTION: {et.decl.name} rejects {bad_x!r} without complementary branch"
                )
                break

    # Metric (d): mutant kill rate from batched check_grid
    mutants_total = len(mutants)
    if mutants_total == 0 or not sig_info.get("target_name") or not eligible_thms or not check_grid:
        mutants_killed = 0
        mutants_unchecked = 0
        mutant_kill_rate = 0.0
    else:
        def _eval_bool(k: str) -> bool | None:
            if k in unchecked_keys or k not in raw_results:
                return None
            try:
                return _parse_lean_repr_value(raw_results[k], "Bool")
            except Exception:
                return None

        killed_set: set[int] = set()
        unchecked_set: set[int] = set()
        for m_idx, _, _, hyp_keys, c_key in check_grid:
            if m_idx in killed_set:
                continue
            hyp_vals = [_eval_bool(hk) for hk in hyp_keys]
            if any(v is False for v in hyp_vals):
                continue
            c_val = _eval_bool(c_key)
            if any(v is None for v in hyp_vals) or c_val is None:
                unchecked_set.add(m_idx)
                continue
            if all(v is True for v in hyp_vals) and c_val is False:
                killed_set.add(m_idx)

        mutants_killed = len(killed_set)
        mutants_unchecked = len(unchecked_set - killed_set)
        mutant_kill_rate = mutants_killed / mutants_total

    return {
        "recorded_inputs": recorded_inputs,
        "veribench_unit_pass": veribench_unit_pass,
        "diff_oracle_pass_rate": round(diff_oracle_pass_rate, 6),
        "mutant_kill_rate": round(mutant_kill_rate, 6),
        "mutants_killed": mutants_killed,
        "mutants_total": mutants_total,
        "mutants_unchecked": mutants_unchecked,
        "over_restrictive_false_spec": over_restrictive,
        "over_restrictive_reason": "; ".join(reasons),
        "unchecked_pre_count": unchecked_pre_count,
    }


def evaluate_submission(
    task: dict[str, Any],
    lean_code: str,
    metadata: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate a Lean 4.22.0 submission independently across all 6 required metrics."""
    meta = metadata or {}
    verify_res = verify_lean_code(lean_code, timeout_sec=60)
    compiled = bool(verify_res.get("compiled", False))
    sorry_free = bool(verify_res.get("sorry_free", False))
    has_theorem = bool(verify_res.get("has_theorem", False))

    if "axiom_free" in verify_res:
        axiom_free = bool(verify_res["axiom_free"])
        axioms_used = list(verify_res.get("axioms_used", []))
    else:
        axiom_free, axioms_used = _fallback_check_axioms(lean_code, compiled, timeout_sec=60)

    sorry_free_and_axiom_free = bool(sorry_free and axiom_free)

    py_info = _extract_python_task_info(task)
    # Quick Pass 1 to collect check() inputs so mutants are disjoint
    check_inputs: list[Any] = []
    seen_chk: set[tuple[type, Any]] = set()

    def _rec(x: Any) -> Any:
        if py_info["pre_fn"] is not None and not py_info["pre_fn"](x):
            raise ValueError("Pre violated")
        out = py_info["ref_fn"](x)
        if (type(x), x) not in seen_chk:
            seen_chk.add((type(x), x))
            check_inputs.append(x)
        return out

    try:
        py_info["check_fn"](_rec)
    except Exception:
        pass

    mutants = _build_frozen_mutants(py_info, check_inputs)

    if not compiled:
        return {
            "task_id": py_info["task_id"],
            "compiled": False,
            "sorry_free": sorry_free,
            "axiom_free": axiom_free,
            "axioms_used": axioms_used,
            "has_theorem": has_theorem,
            "sorry_free_and_axiom_free": sorry_free_and_axiom_free,
            "veribench_unit_pass": False,
            "diff_oracle_pass_rate": 0.0,
            "mutant_kill_rate": 0.0,
            "mutants_killed": 0,
            "mutants_total": len(mutants),
            "mutants_unchecked": 0,
            "over_restrictive_false_spec": False,
            "over_restrictive_reason": "",
            "unchecked_pre_count": 0,
            "elapsed_ms": int(meta.get("elapsed_ms", verify_res.get("elapsed_ms", 0)) or 0),
            "prompt_tokens": int(meta.get("prompt_tokens", 0) or 0),
            "completion_tokens": int(meta.get("completion_tokens", 0) or 0),
            "total_tokens": int(meta.get("total_tokens", 0) or 0),
            "llm_calls": int(meta.get("llm_calls", 0) or 0),
        }

    sig_info = extract_lean_signature_info(lean_code, task)
    eligible_thms = _extract_eligible_theorems(lean_code, sig_info)

    eval_res = _evaluate_veribench_pre_and_mutants(lean_code, py_info, sig_info, eligible_thms, mutants)

    return {
        "task_id": py_info["task_id"],
        "compiled": compiled,
        "sorry_free": sorry_free,
        "axiom_free": axiom_free,
        "axioms_used": axioms_used,
        "has_theorem": has_theorem,
        "sorry_free_and_axiom_free": sorry_free_and_axiom_free,
        "veribench_unit_pass": eval_res["veribench_unit_pass"],
        "diff_oracle_pass_rate": eval_res["diff_oracle_pass_rate"],
        "mutant_kill_rate": eval_res["mutant_kill_rate"],
        "mutants_killed": eval_res["mutants_killed"],
        "mutants_total": eval_res["mutants_total"],
        "mutants_unchecked": eval_res["mutants_unchecked"],
        "over_restrictive_false_spec": eval_res["over_restrictive_false_spec"],
        "over_restrictive_reason": eval_res["over_restrictive_reason"],
        "unchecked_pre_count": eval_res["unchecked_pre_count"],
        "elapsed_ms": int(meta.get("elapsed_ms", verify_res.get("elapsed_ms", 0)) or 0),
        "prompt_tokens": int(meta.get("prompt_tokens", 0) or 0),
        "completion_tokens": int(meta.get("completion_tokens", 0) or 0),
        "total_tokens": int(meta.get("total_tokens", 0) or 0),
        "llm_calls": int(meta.get("llm_calls", 0) or 0),
    }


evaluate_task = evaluate_submission
evaluate = evaluate_submission
