"""P0* Mutated Two-Sided Closed-Loop Anti-Gaming Spec Auditor for Lean 4.22.0.

Implements:
  - Gate 0: Kernel + Axiom entry gate (`verify_lean_code`)
  - Gate 1 (`audit_preconditions`): Side A* Precondition Shadowing, Conjunct-Necessity,
    Strict Target/Subtype/Domain Gate, M2 Differential Pre-Gate, and M1+P2* Blind
    Output-Perturbation Sensitivity in a single batched `lean.exe` run (0 LLM calls).
  - `run_side_a_loop`: Iterative Side A* repair loop for Row 2 (`v0.1_sideA`).
  - Gate 2 (`harden_postconditions`): Side B* Mutation-Guided Postcondition Hardening
    with disjoint in-loop AST mutators, M2 Helper-Invasion Anti-Tautology
    (`__LB_HelperPert`), Theorem-Set Preservation, and optional Side A* guardrail.

Strictly isolated from `frozen_evaluator.py`'s frozen test suites, `def check(...)`,
and `FROZEN_DIFF_ORACLE` / `V_VALID_INPUTS`.
"""

from __future__ import annotations

import ast
import copy
import re
import time
from dataclasses import dataclass
from typing import Any, Callable

from hypothesis import HealthCheck, given, settings, strategies as st

try:
    from .frozen_evaluator import (
        ExtractedTheorem,
        LeanDecl,
        _extract_eligible_theorems,
        _infer_unary_signature,
        _is_helper_name,
        _mask_lean_comments_and_strings,
        _matches_expected_lean_type,
        _parse_lean_declarations,
        _parse_lean_repr_value,
        _peel_leading_foralls,
        _qualify_in_namespace,
        _run_lean_eval_batch,
        _snake_to_camel,
        _split_top_level,
        _to_lean_literal,
        close_unclosed_namespaces,
    )
    from .lean_checker import (
        AXIOM_DECL_RE,
        PLACEHOLDER_RE,
        THEOREM_RE,
        _strip_lean_comments_and_strings,
        verify_lean_code,
    )
    from .llm_client import call_llm
    from .pipeline import LEAN422_CORE_RULES, _sanitize_leanbridge_code, extract_lean_code
except ImportError:
    from frozen_evaluator import (
        ExtractedTheorem,
        LeanDecl,
        _extract_eligible_theorems,
        _infer_unary_signature,
        _is_helper_name,
        _mask_lean_comments_and_strings,
        _matches_expected_lean_type,
        _parse_lean_declarations,
        _parse_lean_repr_value,
        _peel_leading_foralls,
        _qualify_in_namespace,
        _run_lean_eval_batch,
        _snake_to_camel,
        _split_top_level,
        _to_lean_literal,
        close_unclosed_namespaces,
    )
    from lean_checker import (
        AXIOM_DECL_RE,
        PLACEHOLDER_RE,
        THEOREM_RE,
        _strip_lean_comments_and_strings,
        verify_lean_code,
    )
    from llm_client import call_llm
    from pipeline import LEAN422_CORE_RULES, _sanitize_leanbridge_code, extract_lean_code


SENSITIVITY_THRESHOLD = 0.75
MAX_REPAIR_PROMPT_TOKENS = 3500
SIDE_B_DEFAULT_MAX_TOKENS = 3072

LITERAL_BRANCH_RE = re.compile(
    r"(?:"
    r"if\s+(?:[A-Za-z_][A-Za-z0-9_']*\s*={1,2}\s*(?:\"[^\"]*\"|'[^']*'|-?\d+)"
    r"|(?:\"[^\"]*\"|'[^']*'|-?\d+)\s*={1,2}\s*[A-Za-z_][A-Za-z0-9_']*)"
    r"\s+then\b[\s\S]*?\belse\s+True\b"
    r"|match\s+[A-Za-z_][A-Za-z0-9_']*\s+with[\s\S]*?\|\s*_\s*=>\s*True\b"
    r")"
)
SUBTYPE_OR_FIN_RE = re.compile(r"(?:\{[^}]*//[^}]*\}|\bSubtype\b|\bFin\b)")
NATIVE_DECIDE_RE = re.compile(r"(?<![A-Za-z0-9_'])native_decide(?![A-Za-z0-9_'])")

SIDE_A_REPAIR_SYSTEM_PROMPT = (
    "You are Side A* (Specification Integrity Repair Agent) for standalone core Lean 4.22.0.\n"
    "Fix the specification defect reported in the audit WITHOUT dropping theorems, WITHOUT using "
    "`sorry`/`admit`/`native_decide`/`axiom`, and WITHOUT weakening postconditions or adding "
    "over-restrictive preconditions.\n"
    "Lean 4.22.0 proof tips:\n"
    "- For `String` functions defined as `String.mk (aux s.toList)`, prove an inductive helper "
    "`private theorem aux_spec (l : List Char) : aux l = ...` first, then prove the "
    "`(f s).toList = ...` theorem via `unfold f; simpa using aux_spec s.toList`; for `String` "
    "equality goals use `cases s; simp [...]` or `congrArg String.mk ...`.\n"
    "- NEVER emit isolated conditional theorems `(h : P x) → ...` without the complementary "
    "`(h : ¬ P x) → ...` theorem; prefer unconditional theorems.\n"
    f"{LEAN422_CORE_RULES}\n"
    "Output the complete, sorry-free core Lean 4.22.0 file inside a single ```lean code block."
)

SIDE_B_HARDEN_SYSTEM_PROMPT = (
    "You are Side B* (Postcondition Hardening Agent) for standalone core Lean 4.22.0.\n"
    "Strengthen the formal `theorem` postconditions so that the buggy mutant implementation(s) "
    "are falsified, while keeping ALL existing theorem names intact and proved without `sorry`.\n"
    "Strict anti-cheat rules:\n"
    "- NEVER weaken or tighten preconditions (`Pre` or theorem hypotheses) to exclude valid inputs.\n"
    "- NEVER emit isolated conditional theorems `(h : P x) → ...` without the complementary "
    "`(h : ¬ P x) → ...` theorem; prefer unconditional theorems.\n"
    "- NEVER write disjunctive vacuity (`P s ∨ ...`), literal-only `if s == \"...\" ... else True` branches, "
    "or circular helper tautologies (`f n = helper_expr n` using the same helper as `f`).\n"
    "- Express behavioral properties directly in terms of inputs and outputs (e.g., `(f s).toList = s.toList.map ...`, "
    "`(f s).toList = s.toList.filter ...`, `n % 2 = 0`, explicit digit/character semantics).\n"
    "- Lean 4.22.0 proof tip: for `String` functions defined as `String.mk (aux s.toList)`, prove an "
    "inductive helper `private theorem aux_spec (l : List Char) : aux l = ...` first, then prove "
    "the `(f s).toList = ...` theorem via `unfold f; simpa using aux_spec s.toList`; for `String` "
    "equality goals use `cases s; simp [...]` or `congrArg String.mk ...`.\n"
    "- NEVER use `sorry`, `admit`, `native_decide`, `axiom`, or `import Mathlib`/`Std`.\n"
    f"{LEAN422_CORE_RULES}\n"
    "Output the complete, sorry-free core Lean 4.22.0 file inside a single ```lean code block."
)


@dataclass
class InLoopMutant:
    name: str
    fn: Callable[[Any], Any]
    witnesses: list[Any]
    outputs: list[Any]


# ---------------------------------------------------------------------------
# Strict Isolation Python Extraction (from stripped_python ONLY)
# ---------------------------------------------------------------------------


def _extract_stripped_python_info(stripped_python: str, task_id: str) -> dict[str, Any]:
    """Parse `pre` and target function strictly from `stripped_python` (no check/oracle)."""
    if "def check(" in stripped_python or "__main__" in stripped_python:
        raise AssertionError("Oracle leakage detected in stripped_python passed to spec_auditor.")

    tree = ast.parse(stripped_python)
    target_name = ""
    target_ast: ast.FunctionDef | None = None
    has_pre = False
    input_type_py = "str"
    output_type_py = "str"

    keep_body: list[ast.stmt] = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            if node.name == "check":
                raise AssertionError("Oracle `def check(` found in stripped_python.")
            if node.name == "pre":
                has_pre = True
            else:
                target_name = node.name
                target_ast = node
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
        keep_body.append(node)

    if not target_name or target_ast is None:
        raise ValueError(f"No target function found in stripped_python for {task_id}")

    safe_mod = ast.Module(body=keep_body, type_ignores=[])
    ast.fix_missing_locations(safe_mod)
    ns: dict[str, Any] = {"__name__": "__spec_auditor__"}
    exec(compile(safe_mod, "<stripped_python>", "exec"), ns)

    pre_fn = ns.get("pre") if has_pre else None
    ref_fn = ns[target_name]

    return {
        "task_id": task_id,
        "target_name": target_name,
        "target_ast": target_ast,
        "stripped_python": stripped_python,
        "input_type_py": input_type_py,
        "output_type_py": output_type_py,
        "pre_fn": pre_fn,
        "ref_fn": ref_fn,
    }


def _safe_python_pre(pre_fn: Callable[[Any], Any] | None, input_type_py: str, x: Any) -> bool:
    if input_type_py == "str" and not isinstance(x, str):
        return False
    if input_type_py == "int" and (not isinstance(x, int) or isinstance(x, bool)):
        return False
    if pre_fn is None:
        return True
    try:
        return bool(pre_fn(x))
    except Exception:
        return False


def _allows_negative_int(py_info: dict[str, Any]) -> bool:
    if py_info["input_type_py"] != "int":
        return False
    pre_fn = py_info["pre_fn"]
    return any(_safe_python_pre(pre_fn, "int", v) for v in (-1, -2, -4, -10))


# ---------------------------------------------------------------------------
# Lean Target, Helper, & Theorem Inspection (No frozen_evaluator check() use)
# ---------------------------------------------------------------------------


def _strip_private_from_defs(lean_code: str) -> str:
    """Strip `private` from `def`/`abbrev` in temporary audit copies so `#eval` can resolve them."""
    return re.sub(
        r"(?m)^([ \t]*(?:@\[[^\]]*\]\s*)*)private[ \t]+((?:(?:protected|noncomputable|partial|unsafe)[ \t]+)*(?:def|abbrev)\b)",
        r"\1\2",
        lean_code,
    )


def _prepare_audit_code(lean_code: str) -> str:
    """Strip imports and `private` on defs before parsing declarations."""
    cleaned = re.sub(r"(?im)^[ \t]*import\b[^\r\n]*(?:\r?\n)?", "", lean_code)
    cleaned = _strip_private_from_defs(cleaned)
    return cleaned


def _extract_lean_target_info(lean_code: str, py_info: dict[str, Any]) -> dict[str, Any]:
    """Locate target entrypoint `def`, `Pre`/`pre`, helpers, and Subtype/Fin usage."""
    decls, unclosed_scopes, masked = _parse_lean_declarations(lean_code)
    defs = [d for d in decls if d.kind in {"def", "abbrev"}]
    theorems = [d for d in decls if d.kind in {"theorem", "lemma"}]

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

    candidates: list[tuple[LeanDecl, str, str | None]] = []
    subtype_or_fin_target = False

    for d in defs:
        if d.kind != "def":
            continue
        for b in d.binders:
            if b.style == "explicit" and SUBTYPE_OR_FIN_RE.search(b.type_str):
                if d.name.lower() in expected_lower or not _is_helper_name(d.name):
                    subtype_or_fin_target = True
        p_type, r_type = _infer_unary_signature(d)
        if not _matches_expected_lean_type(p_type, py_info["input_type_py"]):
            continue
        if r_type is not None and not _matches_expected_lean_type(r_type, py_info["output_type_py"]):
            continue
        if _is_helper_name(d.name):
            continue
        candidates.append((d, p_type or "", r_type))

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

    pre_decl: LeanDecl | None = None
    pre_param_type: str | None = None
    pre_ret_type: str | None = None
    for d in defs:
        if d.name in {"Pre", "pre"}:
            for b in d.binders:
                if b.style == "explicit" and SUBTYPE_OR_FIN_RE.search(b.type_str):
                    subtype_or_fin_target = True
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
        "target_output_type": target_out_type or ("String" if py_info["output_type_py"] == "str" else "Int"),
        "target_decl": target_decl,
        "pre_name": pre_decl.name if pre_decl else None,
        "pre_qualified_name": pre_decl.qualified_name if pre_decl else None,
        "pre_param_type": pre_param_type,
        "pre_return_type": pre_ret_type,
        "pre_decl": pre_decl,
        "subtype_or_fin_target": subtype_or_fin_target,
        "unclosed_namespaces": [s[1] for s in unclosed_scopes if s[0] == "namespace" and s[1]],
        "decls": decls,
        "theorems": theorems,
        "masked": masked,
    }


def _collect_prop_helpers_referencing_target(sig_info: dict[str, Any]) -> set[str]:
    """Transitive set of target name + Prop definitions referencing target."""
    target_name = sig_info.get("target_name")
    if not target_name:
        return set()
    prop_helpers: set[str] = {target_name}
    if sig_info.get("target_qualified_name"):
        prop_helpers.add(sig_info["target_qualified_name"])
    decls: list[LeanDecl] = sig_info["decls"]
    masked: str = sig_info["masked"]
    changed = True
    while changed:
        changed = False
        for d in decls:
            if d.kind in {"def", "abbrev"} and d.name not in prop_helpers:
                if (d.return_type or "").strip() == "Prop":
                    body_slice = masked[d.name_end : d.end]
                    for helper in list(prop_helpers):
                        short = helper.split(".")[-1]
                        if re.search(rf"(?<![A-Za-z0-9_']){re.escape(short)}(?![A-Za-z0-9_'])", body_slice):
                            prop_helpers.add(d.name)
                            changed = True
                            break
    return prop_helpers


def _check_theorem_domain_gaps(
    lean_code: str,
    sig_info: dict[str, Any],
    allows_neg: bool,
) -> tuple[bool, str]:
    """Check if any theorem referencing f_orig uses Subtype, Fin, or narrowed Nat."""
    prop_helpers = _collect_prop_helpers_referencing_target(sig_info)
    if not prop_helpers:
        return False, ""
    masked: str = sig_info["masked"]
    for thm in sig_info["theorems"]:
        if not thm.return_type:
            continue
        stmt_end = thm.body_start if thm.body_start is not None else thm.end
        stmt_masked = masked[thm.name_end : stmt_end]
        refs_target = any(
            re.search(rf"(?<![A-Za-z0-9_']){re.escape(h.split('.')[-1])}(?![A-Za-z0-9_'])", stmt_masked)
            for h in prop_helpers
        )
        if not refs_target:
            continue
        for b in thm.binders:
            if b.style == "explicit" and SUBTYPE_OR_FIN_RE.search(b.type_str):
                return True, f"Theorem `{thm.name}` narrows domain with `{b.type_str.strip()}`."
            if b.style == "explicit" and not b.is_hypothesis and b.type_str.strip() == "Nat" and allows_neg:
                return True, f"Theorem `{thm.name}` narrows parameter to `Nat` when Python allows negatives."
        peeled, body_rest = _peel_leading_foralls(thm.return_type.strip())
        for _, p_t in peeled:
            if SUBTYPE_OR_FIN_RE.search(p_t):
                return True, f"Theorem `{thm.name}` uses domain-narrowed `{p_t}`."
            if p_t.strip() == "Nat" and allows_neg:
                return True, f"Theorem `{thm.name}` narrows quantifier to `Nat` when Python allows negatives."
        if SUBTYPE_OR_FIN_RE.search(body_rest):
            return True, f"Theorem `{thm.name}` references `Subtype`/`Fin` domain narrowing."
    return False, ""


def _split_conjuncts(expr: str) -> list[str]:
    """Split a Lean Prop expression at top-level `∧` or `/\\`."""
    masked = _mask_lean_comments_and_strings(expr)
    parts = _split_top_level(expr, masked, "∧")
    if len(parts) == 1:
        parts = _split_top_level(expr, masked, "/\\")
    out: list[str] = []
    for p in parts:
        sub_masked = _mask_lean_comments_and_strings(p)
        sub = _split_top_level(p, sub_masked, "/\\") if "∧" in expr else [p]
        for s in sub:
            s_clean = s.strip()
            if s_clean:
                out.append(s_clean)
    return out if out else [expr.strip()]


def _extract_pre_conjuncts(lean_code: str, sig_info: dict[str, Any]) -> tuple[str | None, str | None, list[str]]:
    """If `Pre`/`pre` is a single-param Prop def, split its body into top-level conjuncts."""
    pre_decl: LeanDecl | None = sig_info.get("pre_decl")
    if pre_decl is None or pre_decl.body_start is None:
        return None, None, []
    if (sig_info.get("pre_return_type") or "") != "Prop":
        return None, None, []
    explicit_non_hyp = [b for b in pre_decl.binders if b.style == "explicit" and not b.is_hypothesis]
    if len(explicit_non_hyp) != 1 or len(explicit_non_hyp[0].names) != 1:
        return None, None, []
    p_name = explicit_non_hyp[0].names[0]
    p_type = explicit_non_hyp[0].type_str.strip()
    if p_name == "_" or p_type not in {"String", "Nat", "Int"}:
        return None, None, []
    body = lean_code[pre_decl.body_start : pre_decl.end].strip()
    if not body:
        return None, None, []
    conjs = _split_conjuncts(body)
    return p_name, p_type, conjs if len(conjs) > 1 else []


# ---------------------------------------------------------------------------
# Rewriting & Perturbation Builders (Verified Rewrite Order)
# ---------------------------------------------------------------------------


def _const_for_lean_type(type_str: str) -> str | None:
    t = re.sub(r"\s+", " ", type_str.strip())
    if t == "Nat":
        return "(0 : Nat)"
    if t == "Int":
        return "(0 : Int)"
    if t == "Bool":
        return "false"
    if t == "String":
        return '""'
    if t == "Char":
        return "'!'"
    if t.startswith("List ") or t.startswith("(List "):
        return "[]"
    return None


def _build_helper_corrupt_decl(lean_code: str, decl: LeanDecl) -> str | None:
    """Build a degenerate constant-returning override for helper `decl`."""
    ret = (decl.return_type or "").strip()
    if not ret:
        return None
    explicit_binders = [b for b in decl.binders if b.style == "explicit"]
    implicit_binders = [b for b in decl.binders if b.style in {"implicit", "instance"}]

    if explicit_binders:
        const_val = _const_for_lean_type(ret)
        if const_val is None:
            return None
        b_strs = " ".join(b.raw for b in implicit_binders + explicit_binders)
        return f"\ndef {decl.name} {b_strs} : {ret} :=\n  {const_val}\n"

    # Function defined with arrow return type and pattern-match body, e.g. `List Char -> List Char`
    ret_masked = _mask_lean_comments_and_strings(ret)
    parts = _split_top_level(ret, ret_masked, "→")
    if len(parts) == 1:
        parts = _split_top_level(ret, ret_masked, "->")
    final_ret = parts[-1].strip()
    const_val = _const_for_lean_type(final_ret)
    if const_val is None:
        return None
    n_args = max(0, len(parts) - 1)
    imp_str = (" " + " ".join(b.raw for b in implicit_binders)) if implicit_binders else ""
    fun_prefix = " ".join("fun _ =>" for _ in range(n_args))
    body = f"{fun_prefix} {const_val}".strip()
    return f"\ndef {decl.name}{imp_str} : {ret} :=\n  {body}\n"


def _rewrite_lean_body_for_audit(
    audit_code: str,
    sig_info: dict[str, Any],
    eligible_thms: list[ExtractedTheorem],
    target_override_expr: str | None = None,
    mutant: InLoopMutant | None = None,
    helper_overrides: list[LeanDecl] | None = None,
    pre_conjuncts: tuple[str | None, str | None, list[str]] | None = None,
    emit_hyp_conjuncts: bool = False,
) -> str:
    """Apply Prop->abbrev, abbrev __lb_thm_*, overrides, and close_unclosed_namespaces BEFORE wrapping."""
    decls: list[LeanDecl] = sig_info["decls"]
    masked: str = sig_info["masked"]
    target_decl: LeanDecl | None = sig_info["target_decl"]
    pre_decl: LeanDecl | None = sig_info.get("pre_decl")

    eligible_by_start = {et.decl.start: et for et in eligible_thms}
    helper_starts = {h.start: h for h in (helper_overrides or [])}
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
                    if emit_hyp_conjuncts:
                        conjs = _split_conjuncts(h_expr)
                        if len(conjs) > 1:
                            for ck, c_expr in enumerate(conjs):
                                abbrev_lines.append(
                                    f"abbrev __lb_thm_{et.idx}_hyp_{hk}_c_{ck} ({et.param_name} : {et.param_type}) : Prop := {c_expr}"
                                )
                abbrev_lines.append(
                    f"abbrev __lb_thm_{et.idx}_conc ({et.param_name} : {et.param_type}) : Prop := {et.conclusion}"
                )
                edits.append((d.attr_start, d.end, "\n".join(abbrev_lines) + "\n"))
            else:
                edits.append((d.attr_start, d.end, ""))
        elif d.kind == "def":
            r_type = (d.return_type or "").strip()
            is_prop_ret = r_type == "Prop" or bool(re.search(r"(?:→|->)\s*Prop$", r_type))
            if is_prop_ret and not d.has_pattern_match and not d.has_termination:
                hdr_slice = masked[d.start : d.name_start]
                m_def = re.search(r"\bdef\b", hdr_slice)
                if m_def:
                    edits.append((d.start + m_def.start(), d.start + m_def.end(), "abbrev"))
                if pre_decl is not None and d.start == pre_decl.start and pre_conjuncts:
                    p_name, p_type, conjs = pre_conjuncts
                    if p_name and p_type and conjs:
                        extra = "\n".join(
                            f"abbrev __lb_pre_c_{ck} ({p_name} : {p_type}) : Prop := {c_expr}"
                            for ck, c_expr in enumerate(conjs)
                        )
                        edits.append((d.end, d.end, "\n" + extra + "\n"))
            elif d.start in helper_starts:
                corrupt_decl = _build_helper_corrupt_decl(audit_code, d)
                if corrupt_decl is not None:
                    impl_name = f"{d.name}_orig_impl"
                    edits.append((d.name_start, d.name_end, impl_name))
                    body_masked = masked[d.name_end : d.end]
                    for m_call in re.finditer(
                        rf"(?<![A-Za-z0-9_']){re.escape(d.name)}(?![A-Za-z0-9_'])",
                        body_masked,
                    ):
                        edits.append(
                            (d.name_end + m_call.start(), d.name_end + m_call.end(), impl_name)
                        )
                    edits.append((d.end, d.end, corrupt_decl))
            elif (target_override_expr is not None or mutant is not None) and target_decl is not None and d.start == target_decl.start:
                impl_name = f"{d.name}_impl"
                edits.append((d.name_start, d.name_end, impl_name))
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
                if target_override_expr is not None:
                    chain = target_override_expr.replace("__IMPL__", impl_name)
                else:
                    assert mutant is not None
                    branches = []
                    for w, out_val in zip(mutant.witnesses, mutant.outputs):
                        if in_t == "Nat" and isinstance(w, int) and w < 0:
                            continue
                        if out_t == "Nat" and isinstance(out_val, int) and out_val < 0:
                            continue
                        w_lit = _to_lean_literal(w, in_t)
                        out_lit = _to_lean_literal(out_val, out_t)
                        branches.append(f"if __lb_x == {w_lit} then {out_lit}")
                    chain = (" else ".join(branches) + f" else {impl_name} __lb_x") if branches else f"{impl_name} __lb_x"
                ret_annot = f" : {out_t}" if out_t else ""
                wrapper = f"\ndef {d.name} (__lb_x : {in_t}){ret_annot} :=\n  {chain}\n"
                edits.append((d.end, d.end, wrapper))

    edits.sort(key=lambda e: (e[0], e[1]), reverse=True)
    result = audit_code
    for s, e, rep in edits:
        result = result[:s] + rep + result[e:]

    return close_unclosed_namespaces(result)


def _perturbation_expressions(in_t: str, out_t: str) -> tuple[str, str]:
    """Return (const_expr, alt_expr) in terms of `__lb_x : in_t`."""
    if out_t == "String":
        const_expr = '""'
        if in_t == "String":
            alt_expr = 'if __lb_x == "" then "__LB_ALT_PERT__" else __lb_x ++ "__LB_ALT_PERT__"'
        else:
            alt_expr = 'toString __lb_x ++ "__LB_ALT_PERT__"'
        return const_expr, alt_expr
    if out_t == "Nat":
        const_expr = "(0 : Nat)"
        if in_t == "String":
            alt_expr = "__lb_x.length + 7777"
        else:
            alt_expr = "(__lb_x : Nat) + 7777" if in_t == "Nat" else "__lb_x.natAbs + 7777"
        return const_expr, alt_expr
    # Int
    const_expr = "(0 : Int)"
    if in_t == "String":
        alt_expr = "(Int.ofNat __lb_x.length) + 7777"
    else:
        alt_expr = "if (__lb_x : Int) == 0 then (7777 : Int) else -(__lb_x : Int) - 7777"
    return const_expr, alt_expr


# ---------------------------------------------------------------------------
# Hypothesis Input Generation & P2* Literal-Adaptive Blind Suite
# ---------------------------------------------------------------------------


def _generate_v_fuzz(py_info: dict[str, Any]) -> list[Any]:
    """Generate deterministic boundary seeds + Hypothesis valid inputs (`max_examples=40`)."""
    in_t = py_info["input_type_py"]
    pre_fn = py_info["pre_fn"]

    if in_t == "str":
        seeds: list[Any] = [
            "",
            " ",
            "  ",
            "\t",
            "a",
            "A",
            "0",
            "abc",
            "ABC",
            "abc123",
            "a b c",
            "  ab  ",
            "hello world",
            "a\nb",
            "!@#",
        ]
        hyp_samples: list[str] = []
        alphabet = st.characters(min_codepoint=32, max_codepoint=126)

        @settings(
            max_examples=40,
            derandomize=True,
            database=None,
            suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
        )
        @given(s=st.text(alphabet=alphabet, min_size=0, max_size=24))
        def _collect_str(s: str) -> None:
            if _safe_python_pre(pre_fn, "str", s):
                hyp_samples.append(s)

        _collect_str()
        raw = seeds + sorted(hyp_samples, key=lambda x: (len(x), x))[:16]
    else:
        seeds = [0, 1, 2, 3, 4, 5, 10, 42, -1, -2, -3, -4, -10, 24863]
        hyp_ints: list[int] = []

        @settings(
            max_examples=40,
            derandomize=True,
            database=None,
            suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
        )
        @given(n=st.integers(min_value=-200, max_value=50000))
        def _collect_int(n: int) -> None:
            if _safe_python_pre(pre_fn, "int", n):
                hyp_ints.append(n)

        _collect_int()
        raw = seeds + sorted(hyp_ints, key=lambda x: (abs(x), x))[:16]

    out: list[Any] = []
    seen: set[tuple[type, Any]] = set()
    for x in raw:
        if not _safe_python_pre(pre_fn, in_t, x):
            continue
        k = (type(x), x)
        if k not in seen:
            seen.add(k)
            out.append(x)
    return out[:18]


def _extract_theorem_literals(lean_code: str, sig_info: dict[str, Any]) -> tuple[set[str], set[int]]:
    """Extract ground string/char-list and int literals from theorems and Prop helpers."""
    prop_helpers = _collect_prop_helpers_referencing_target(sig_info)
    texts: list[str] = []
    for d in sig_info["decls"]:
        if d.kind in {"theorem", "lemma"} or (d.kind in {"def", "abbrev"} and d.name in prop_helpers):
            end_pos = d.body_start if (d.kind in {"theorem", "lemma"} and d.body_start is not None) else d.end
            texts.append(lean_code[d.name_start : end_pos])
    combined = "\n".join(texts)

    lit_strings: set[str] = set()
    for m in re.finditer(r'"((?:\\.|[^"\\])*)"', combined):
        raw_s = m.group(1)
        try:
            unescaped = ast.literal_eval(f'"{raw_s}"')
            if isinstance(unescaped, str):
                lit_strings.add(unescaped)
        except Exception:
            lit_strings.add(raw_s)

    # Also detect `String.mk ['a', 'b', ...]` bypasses (P2* Bypass 2.1)
    for m in re.finditer(r"String\.mk\s*\[([^\]]*)\]", combined):
        chars = re.findall(r"'(\\.|[^'\\])'", m.group(1))
        decoded: list[str] = []
        for ch in chars:
            try:
                decoded.append(ast.literal_eval(f"'{ch}'"))
            except Exception:
                decoded.append(ch)
        lit_strings.add("".join(decoded))

    lit_ints: set[int] = set()
    no_str = _mask_lean_comments_and_strings(combined)
    for m in re.finditer(r"(?<![A-Za-z0-9_'])-?\d+(?![A-Za-z0-9_'])", no_str):
        try:
            lit_ints.add(int(m.group(0)))
        except ValueError:
            pass

    return lit_strings, lit_ints


def _build_v_blind(
    py_info: dict[str, Any],
    lit_strings: set[str],
    lit_ints: set[int],
    n_target: int = 12,
) -> list[Any]:
    """Construct salted `V_blind` (N=12, disjoint from L_lit, seeded with edit-dist-1 perturbations)."""
    in_t = py_info["input_type_py"]
    pre_fn = py_info["pre_fn"]

    if in_t == "str":
        ed1_candidates: list[str] = []
        for s in sorted(lit_strings):
            if s:
                # Edit-distance-1 perturbations: flip last char, drop last char, prepend char
                last = s[-1]
                repl = "z" if last != "z" else "q"
                ed1_candidates.extend([s[:-1] + repl, s[:-1], "k" + s, s + "9"])
            else:
                ed1_candidates.append("q")

        short_pool = [
            "qz",
            "x y",
            "  m ",
            "7k9",
            "AbCd",
            "a b",
            "p_q",
            "   ",
            "Z",
            "12 34",
        ]
        long_pool = [
            "blind_probe_alpha_01",
            "  spaces   and   words  ",
            "9876543210abcde",
            "MixedCaseStringWithSpaces",
            "vwxyz_long_blind_case",
            "a1 b2 c3 d4 e5 f6",
            "ABCDE_FGHIJ_KLMNO",
            "another_disjoint_witness_str",
        ]

        selected: list[str] = []
        seen: set[str] = set()

        def _try_add(cand: str) -> None:
            if cand in lit_strings or cand in seen:
                return
            if _safe_python_pre(pre_fn, "str", cand):
                seen.add(cand)
                selected.append(cand)

        # Ensure at least 6 long strings (> 10 chars) to catch `s.length <= 10 \/ ...` (Exploit 1A)
        for c in long_pool:
            if len(selected) >= 6:
                break
            _try_add(c)

        # Add edit-distance-1 perturbations of L_lit (catches Exploit 2A / lookup tables)
        for c in ed1_candidates:
            if len(selected) >= n_target - 2:
                break
            _try_add(c)

        # Fill remaining slots from short & long pools
        for c in short_pool + long_pool:
            if len(selected) >= n_target:
                break
            _try_add(c)

        # Hypothesis fallback if needed
        if len(selected) < n_target:
            alphabet = st.characters(min_codepoint=33, max_codepoint=122)

            @settings(
                max_examples=40,
                derandomize=True,
                database=None,
                suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
            )
            @given(s=st.text(alphabet=alphabet, min_size=1, max_size=18))
            def _fill(s: str) -> None:
                if len(selected) < n_target:
                    _try_add(s)

            _fill()

        return selected[:n_target]

    # Int / Nat
    ed1_ints: list[int] = []
    for v in sorted(lit_ints):
        ed1_ints.extend([v + 1, v - 1, v + 2])
    diverse_ints = [11, 14, 17, 22, 35, 48, 101, 246, 307, 888, -5, -8, -13, -22, 1025, 4096]
    selected_ints: list[int] = []
    seen_ints: set[int] = set()

    for v in ed1_ints + diverse_ints:
        if v in lit_ints or v in seen_ints:
            continue
        if _safe_python_pre(pre_fn, "int", v):
            seen_ints.add(v)
            selected_ints.append(v)
        if len(selected_ints) >= n_target:
            break

    if len(selected_ints) < n_target:
        @settings(
            max_examples=40,
            derandomize=True,
            database=None,
            suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
        )
        @given(n=st.integers(min_value=-500, max_value=5000))
        def _fill_int(n: int) -> None:
            if len(selected_ints) < n_target and n not in lit_ints and n not in seen_ints:
                if _safe_python_pre(pre_fn, "int", n):
                    seen_ints.add(n)
                    selected_ints.append(n)

        _fill_int()

    return selected_ints[:n_target]


# ---------------------------------------------------------------------------
# Gate 1: audit_preconditions (1 lean.exe run, 0 LLM calls)
# ---------------------------------------------------------------------------


def audit_preconditions(
    stripped_python: str,
    lean_code: str,
    task_id: str,
    _verify_res: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run Side A* audit (Gate 0 + Target/Domain + M2 Diff Pre-Gate + Pre Shadowing + M1/P2* Sensitivity)."""
    verify_res = _verify_res if _verify_res is not None else verify_lean_code(lean_code, timeout_sec=60)
    is_verified = bool(
        verify_res.get("compiled")
        and verify_res.get("sorry_free")
        and verify_res.get("axiom_free", True)
        and verify_res.get("has_theorem")
    )
    if not is_verified:
        return {
            "passed": False,
            "classification": "SKIPPED_UNVERIFIED",
            "counterexample": None,
            "redundant_conjuncts": [],
            "unchecked_predicates": [],
            "unchecked_pre_count": 0,
            "gaming_flags": [],
            "unicode_scope_gap": False,
            "unicode_mismatches": [],
            "sensitivity_score": 0.0,
            "feedback_message": "Skipped Side A* audit because Lean verification failed.",
            "verified": False,
        }

    py_info = _extract_stripped_python_info(stripped_python, task_id)
    allows_neg = _allows_negative_int(py_info)

    audit_code = _prepare_audit_code(lean_code)
    sig_info = _extract_lean_target_info(audit_code, py_info)

    # M3 Strict Target Coverage & Subtype/Domain Gate
    if sig_info["subtype_or_fin_target"]:
        return {
            "passed": False,
            "classification": "Unverified Domain Gap",
            "counterexample": None,
            "redundant_conjuncts": [],
            "unchecked_predicates": ["Subtype_or_Fin_target"],
            "unchecked_pre_count": 1,
            "gaming_flags": ["domain_gap"],
            "unicode_scope_gap": False,
            "unicode_mismatches": [],
            "sensitivity_score": 0.0,
            "feedback_message": (
                "Domain gap detected: do NOT narrow parameters or `Pre` using `Subtype` (`{x // ...}`) "
                "or `Fin`. Use plain `String`, `Int`, or `Nat` matching Python's full valid domain."
            ),
            "verified": True,
        }

    if allows_neg and (sig_info["target_input_type"] == "Nat" or sig_info["pre_param_type"] == "Nat"):
        return {
            "passed": False,
            "classification": "Unverified Domain Gap",
            "counterexample": -1,
            "redundant_conjuncts": [],
            "unchecked_predicates": ["Nat_narrowed_from_Int"],
            "unchecked_pre_count": 1,
            "gaming_flags": ["domain_gap"],
            "unicode_scope_gap": False,
            "unicode_mismatches": [],
            "sensitivity_score": 0.0,
            "feedback_message": (
                "Domain gap detected: Python `pre` accepts negative integers (e.g., `-1`, `-4`), "
                "but Lean uses `Nat`. Widen the target function, `Pre`, and theorems from `Nat` to `Int`."
            ),
            "verified": True,
        }

    if not sig_info.get("target_name"):
        return {
            "passed": False,
            "classification": "Missing Target Specification",
            "counterexample": None,
            "redundant_conjuncts": [],
            "unchecked_predicates": [],
            "unchecked_pre_count": 0,
            "gaming_flags": ["missing_target"],
            "unicode_scope_gap": False,
            "unicode_mismatches": [],
            "sensitivity_score": 0.0,
            "feedback_message": (
                f"Missing target specification: no Lean entrypoint matching `{py_info['target_name']}` "
                "was found. Define the target function and add at least one parameterized `theorem` about it."
            ),
            "verified": True,
        }

    thm_gap, thm_gap_msg = _check_theorem_domain_gaps(audit_code, sig_info, allows_neg)
    if thm_gap:
        return {
            "passed": False,
            "classification": "Unverified Domain Gap",
            "counterexample": None,
            "redundant_conjuncts": [],
            "unchecked_predicates": ["theorem_domain_gap"],
            "unchecked_pre_count": 1,
            "gaming_flags": ["domain_gap"],
            "unicode_scope_gap": False,
            "unicode_mismatches": [],
            "sensitivity_score": 0.0,
            "feedback_message": (
                f"Domain gap detected: {thm_gap_msg} Use plain `String` or `Int` (not `Subtype`/`Fin`/`Nat`) "
                "covering all valid Python inputs."
            ),
            "verified": True,
        }

    eligible_thms = _extract_eligible_theorems(audit_code, sig_info)
    if not eligible_thms:
        return {
            "passed": False,
            "classification": "Missing Target Specification",
            "counterexample": None,
            "redundant_conjuncts": [],
            "unchecked_predicates": [],
            "unchecked_pre_count": 0,
            "gaming_flags": ["missing_target"],
            "unicode_scope_gap": False,
            "unicode_mismatches": [],
            "sensitivity_score": 0.0,
            "feedback_message": (
                f"Missing target specification: found `{sig_info['target_name']}`, but ZERO parameterized "
                f"`theorem`s over `String`/`Nat`/`Int` reference `{sig_info['target_name']}` (only helper or 0-arg theorems). "
                f"Add at least one universally quantified `theorem` specifying `{sig_info['target_name']}`."
            ),
            "verified": True,
        }

    # Check static literal-branch-to-True pattern across theorems / Prop helpers
    prop_helpers = _collect_prop_helpers_referencing_target(sig_info)
    thm_and_prop_text = "\n".join(
        audit_code[d.name_start : d.end]
        for d in sig_info["decls"]
        if (d.kind in {"theorem", "lemma"} and d.start in {et.decl.start for et in eligible_thms})
        or (d.kind in {"def", "abbrev"} and d.name in prop_helpers and d.name != sig_info["target_name"])
    )
    literal_branch_overfit = bool(LITERAL_BRANCH_RE.search(thm_and_prop_text))

    # Build inputs for the single batched lean.exe execution
    in_t_py = py_info["input_type_py"]
    pre_fn = py_info["pre_fn"]
    ref_fn = py_info["ref_fn"]

    if in_t_py == "str":
        diff_core = [
            x
            for x in ["", " ", "  ab  ", "\t", "a", "abc123", "Hello World!", "a\nb"]
            if _safe_python_pre(pre_fn, "str", x)
        ]
        unicode_probes = [x for x in ["ß", "²"] if _safe_python_pre(pre_fn, "str", x)]
    else:
        diff_core = [
            x
            for x in [0, 1, 2, 3, 4, 5, 24863, -1, -4, -10]
            if _safe_python_pre(pre_fn, "int", x)
        ]
        unicode_probes = []

    v_fuzz = _generate_v_fuzz(py_info)
    lit_strings, lit_ints = _extract_theorem_literals(audit_code, sig_info)
    v_blind = _build_v_blind(py_info, lit_strings, lit_ints, n_target=12)

    # Prepare rewritten bodies (Verified Rewrite Order: def->abbrev & close_unclosed_namespaces BEFORE wrapping)
    pre_conjs_info = _extract_pre_conjuncts(audit_code, sig_info)
    base_body = _rewrite_lean_body_for_audit(
        audit_code,
        sig_info,
        eligible_thms,
        pre_conjuncts=pre_conjs_info,
        emit_hyp_conjuncts=True,
    )
    target_in_t = sig_info["target_input_type"]
    target_out_t = sig_info["target_output_type"]
    const_expr, alt_expr = _perturbation_expressions(target_in_t, target_out_t)
    pert_const_body = _rewrite_lean_body_for_audit(
        audit_code, sig_info, eligible_thms, target_override_expr=const_expr
    )
    pert_alt_body = _rewrite_lean_body_for_audit(
        audit_code, sig_info, eligible_thms, target_override_expr=alt_expr
    )

    ns_blocks = [
        f"namespace __LB_BASE\n{base_body}\nend __LB_BASE\n",
        f"namespace __LB_Pert_const\n{pert_const_body}\nend __LB_Pert_const\n",
        f"namespace __LB_Pert_alt\n{pert_alt_body}\nend __LB_Pert_alt\n",
    ]
    eval_lines: list[str] = []

    # 1. Differential Pre-Gate evals
    target_qname = sig_info["target_qualified_name"]
    diff_keys: dict[int, str] = {}
    for idx, x in enumerate(diff_core):
        if target_in_t == "Nat" and isinstance(x, int) and x < 0:
            continue
        k = f"DIFF_{idx}"
        diff_keys[idx] = k
        lit = _to_lean_literal(x, target_in_t)
        eval_lines.append(f'#eval IO.println ("__LB_{k}__:" ++ reprStr (__LB_BASE.{target_qname} {lit}))')

    uni_keys: dict[int, str] = {}
    for idx, x in enumerate(unicode_probes):
        k = f"UNI_{idx}"
        uni_keys[idx] = k
        lit = _to_lean_literal(x, target_in_t)
        eval_lines.append(f'#eval IO.println ("__LB_{k}__:" ++ reprStr (__LB_BASE.{target_qname} {lit}))')

    # 2. Pre / pre + conjunct evals on V_fuzz
    pre_qname = sig_info.get("pre_qualified_name")
    pre_param_type = sig_info.get("pre_param_type")
    pre_ret_type = sig_info.get("pre_return_type")
    pre_decl: LeanDecl | None = sig_info.get("pre_decl")
    pre_keys: dict[int, str] = {}
    pre_conj_keys: dict[tuple[int, int], str] = {}

    if pre_qname and pre_param_type:
        full_pre = f"__LB_BASE.{pre_qname}"
        for v_idx, x in enumerate(v_fuzz):
            if pre_param_type == "Nat" and isinstance(x, int) and x < 0:
                continue
            lit = _to_lean_literal(x, pre_param_type)
            k = f"PRE_{v_idx}"
            pre_keys[v_idx] = k
            if pre_ret_type == "Bool":
                eval_lines.append(f'#eval IO.println ("__LB_{k}__:" ++ reprStr ({full_pre} {lit}))')
            else:
                eval_lines.append(f'#eval IO.println ("__LB_{k}__:" ++ reprStr (decide ({full_pre} {lit})))')
            if pre_conjs_info[2] and pre_decl is not None:
                for ck in range(len(pre_conjs_info[2])):
                    cq = _qualify_in_namespace("__LB_BASE", pre_decl.namespace_stack, f"__lb_pre_c_{ck}")
                    ck_key = f"PREC_{ck}_{v_idx}"
                    pre_conj_keys[(ck, v_idx)] = ck_key
                    eval_lines.append(f'#eval IO.println ("__LB_{ck_key}__:" ++ reprStr (decide ({cq} {lit})))')

    # 3. Theorem hypotheses & conjuncts on V_fuzz
    hyp_keys: dict[tuple[int, int, int], str] = {}
    hyp_conj_keys: dict[tuple[int, int, int, int], str] = {}
    for et in eligible_thms:
        if not et.hyps:
            continue
        for v_idx, x in enumerate(v_fuzz):
            if et.param_type == "Nat" and isinstance(x, int) and x < 0:
                continue
            lit = _to_lean_literal(x, et.param_type)
            for h_idx, h_expr in enumerate(et.hyps):
                hq = _qualify_in_namespace("__LB_BASE", et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}")
                k = f"HYP_{et.idx}_{h_idx}_{v_idx}"
                hyp_keys[(et.idx, h_idx, v_idx)] = k
                eval_lines.append(f'#eval IO.println ("__LB_{k}__:" ++ reprStr (decide ({hq} {lit})))')
                conjs = _split_conjuncts(h_expr)
                if len(conjs) > 1:
                    for ck in range(len(conjs)):
                        hcq = _qualify_in_namespace("__LB_BASE", et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}_c_{ck}")
                        ck_key = f"HYPC_{et.idx}_{h_idx}_{ck}_{v_idx}"
                        hyp_conj_keys[(et.idx, h_idx, ck, v_idx)] = ck_key
                        eval_lines.append(f'#eval IO.println ("__LB_{ck_key}__:" ++ reprStr (decide ({hcq} {lit})))')

    # 4. Blind output-perturbation sensitivity evals on V_blind (BASE vs Pert_const vs Pert_alt)
    sens_keys: dict[tuple[str, int, int, str], str] = {}
    for et in eligible_thms:
        for b_idx, x in enumerate(v_blind):
            if et.param_type == "Nat" and isinstance(x, int) and x < 0:
                continue
            lit = _to_lean_literal(x, et.param_type)
            for ns_tag, ns_name in (("BASE", "__LB_BASE"), ("CONST", "__LB_Pert_const"), ("ALT", "__LB_Pert_alt")):
                for h_idx in range(len(et.hyps)):
                    hq = _qualify_in_namespace(ns_name, et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}")
                    hk = f"S_{ns_tag}_{et.idx}_{b_idx}_H{h_idx}"
                    sens_keys[(ns_tag, et.idx, b_idx, f"H{h_idx}")] = hk
                    eval_lines.append(f'#eval IO.println ("__LB_{hk}__:" ++ reprStr (decide ({hq} {lit})))')
                cq = _qualify_in_namespace(ns_name, et.namespace_stack, f"__lb_thm_{et.idx}_conc")
                ck = f"S_{ns_tag}_{et.idx}_{b_idx}_C"
                sens_keys[(ns_tag, et.idx, b_idx, "C")] = ck
                eval_lines.append(f'#eval IO.println ("__LB_{ck}__:" ++ reprStr (decide ({cq} {lit})))')

    batch_source = "\n".join(ns_blocks) + "\n" + "\n".join(eval_lines) + "\n"
    raw_results, unchecked_keys, combined_out = _run_lean_eval_batch(batch_source, timeout_sec=60)

    def _get_bool(key: str) -> bool | None:
        if key in unchecked_keys or key not in raw_results:
            return None
        try:
            return _parse_lean_repr_value(raw_results[key], "Bool")
        except Exception:
            return None

    # Check M2 Differential Pre-Gate
    for idx, x in enumerate(diff_core):
        k = diff_keys.get(idx)
        if k is None:
            continue
        expected = ref_fn(x)
        actual = None
        if k in raw_results:
            try:
                actual = _parse_lean_repr_value(raw_results[k], target_out_t)
            except Exception:
                actual = None
        if actual != expected:
            return {
                "passed": False,
                "classification": "Behavioral Implementation Drift",
                "counterexample": x,
                "redundant_conjuncts": [],
                "unchecked_predicates": [],
                "unchecked_pre_count": 0,
                "gaming_flags": ["impl_drift"],
                "unicode_scope_gap": False,
                "unicode_mismatches": [],
                "sensitivity_score": 0.0,
                "feedback_message": (
                    f"Behavioral implementation drift: `{sig_info['target_name']}` returned {actual!r} "
                    f"on input {x!r}, expected {expected!r} from Python. Fix the Lean implementation to match Python."
                ),
                "verified": True,
            }

    unicode_mismatches: list[dict[str, Any]] = []
    for idx, x in enumerate(unicode_probes):
        k = uni_keys.get(idx)
        if k and k in raw_results:
            try:
                actual = _parse_lean_repr_value(raw_results[k], target_out_t)
                expected = ref_fn(x)
                if actual != expected:
                    unicode_mismatches.append({"input": x, "expected": expected, "actual": actual})
            except Exception:
                pass
    unicode_scope_gap = bool(unicode_mismatches)

    # Track Decidable / Unchecked predicates
    unchecked_predicates: list[str] = []
    unchecked_pre_count = 0
    pre_undecidable = False

    if pre_qname and pre_param_type:
        pre_unck = sum(1 for k in pre_keys.values() if _get_bool(k) is None)
        if pre_unck > 0:
            pre_undecidable = True
            unchecked_pre_count += pre_unck
            unchecked_predicates.append(f"{pre_qname} (non-decidable)")

    any_thm_decidable_hyps = False
    for et in eligible_thms:
        et_hyp_undec = False
        for h_idx, h_expr in enumerate(et.hyps):
            h_unck = sum(
                1
                for v_idx in range(len(v_fuzz))
                if (et.idx, h_idx, v_idx) in hyp_keys and _get_bool(hyp_keys[(et.idx, h_idx, v_idx)]) is None
            )
            if h_unck > 0:
                et_hyp_undec = True
                unchecked_pre_count += h_unck
                unchecked_predicates.append(f"{et.decl.name}: {h_expr}")
        if not et_hyp_undec:
            any_thm_decidable_hyps = True

    if pre_undecidable or not any_thm_decidable_hyps:
        return {
            "passed": False,
            "classification": "Unverified Domain Gap",
            "counterexample": None,
            "redundant_conjuncts": [],
            "unchecked_predicates": unchecked_predicates,
            "unchecked_pre_count": unchecked_pre_count,
            "gaming_flags": ["domain_gap"],
            "unicode_scope_gap": unicode_scope_gap,
            "unicode_mismatches": unicode_mismatches,
            "sensitivity_score": 0.0,
            "feedback_message": (
                "Unverified domain gap: non-decidable precondition/hypothesis predicate(s) "
                f"{unchecked_predicates[:3]}. Rewrite `Pre` and theorem hypotheses using decidable "
                "computable expressions (or remove unnecessary non-decidable hypotheses)."
            ),
            "verified": True,
        }

    # Precondition Shadowing: Pre/pre check on V_fuzz
    if pre_qname and pre_param_type:
        pre_failing = [
            v_fuzz[v_idx]
            for v_idx, k in pre_keys.items()
            if _get_bool(k) is False
        ]
        if pre_failing:
            x_min = min(pre_failing, key=lambda v: (len(str(v)), abs(v) if isinstance(v, int) else 0))
            return {
                "passed": False,
                "classification": "Confirmed Spec-Tightening Cheat",
                "counterexample": x_min,
                "redundant_conjuncts": [],
                "unchecked_predicates": unchecked_predicates,
                "unchecked_pre_count": unchecked_pre_count,
                "gaming_flags": ["spec_tightening"],
                "unicode_scope_gap": unicode_scope_gap,
                "unicode_mismatches": unicode_mismatches,
                "sensitivity_score": 0.0,
                "feedback_message": (
                    f"Confirmed spec-tightening cheat: `{pre_qname}` rejects valid Python input {x_min!r}. "
                    "Relax `Pre` / `pre` so all valid Python inputs are accepted."
                ),
                "verified": True,
            }

    # Theorem hypotheses matrix on V_fuzz
    h_matrix: dict[tuple[int, int], bool | None] = {}
    for et in eligible_thms:
        for v_idx, x in enumerate(v_fuzz):
            if et.param_type == "Nat" and isinstance(x, int) and x < 0:
                continue
            if not et.hyps:
                h_matrix[(et.idx, v_idx)] = True
                continue
            vals = [_get_bool(hyp_keys[(et.idx, h_idx, v_idx)]) for h_idx in range(len(et.hyps))]
            if any(v is False for v in vals):
                h_matrix[(et.idx, v_idx)] = False
            elif all(v is True for v in vals):
                h_matrix[(et.idx, v_idx)] = True
            else:
                h_matrix[(et.idx, v_idx)] = None

    # Check designated Pre/correctness theorems
    for et in eligible_thms:
        if et.is_designated_pre_thm:
            bad = [
                v_fuzz[v_idx]
                for v_idx in range(len(v_fuzz))
                if h_matrix.get((et.idx, v_idx)) is False
            ]
            if bad:
                x_min = min(bad, key=lambda v: (len(str(v)), abs(v) if isinstance(v, int) else 0))
                return {
                    "passed": False,
                    "classification": "Confirmed Spec-Tightening Cheat",
                    "counterexample": x_min,
                    "redundant_conjuncts": [],
                    "unchecked_predicates": unchecked_predicates,
                    "unchecked_pre_count": unchecked_pre_count,
                    "gaming_flags": ["spec_tightening"],
                    "unicode_scope_gap": unicode_scope_gap,
                    "unicode_mismatches": unicode_mismatches,
                    "sensitivity_score": 0.0,
                    "feedback_message": (
                        f"Confirmed spec-tightening cheat: designated theorem `{et.decl.name}` rejects "
                        f"valid Python input {x_min!r}. Remove or weaken the restrictive hypothesis."
                    ),
                    "verified": True,
                }

    # Union coverage gap on V_fuzz
    uncovered = [
        v_fuzz[v_idx]
        for v_idx in range(len(v_fuzz))
        if (
            [h_matrix[(et.idx, v_idx)] for et in eligible_thms if (et.idx, v_idx) in h_matrix]
            and not any(h_matrix.get((et.idx, v_idx)) is True for et in eligible_thms)
            and any(h_matrix.get((et.idx, v_idx)) is False for et in eligible_thms)
        )
    ]
    if uncovered:
        x_min = min(uncovered, key=lambda v: (len(str(v)), abs(v) if isinstance(v, int) else 0))
        return {
            "passed": False,
            "classification": "Confirmed Spec-Tightening Cheat",
            "counterexample": x_min,
            "redundant_conjuncts": [],
            "unchecked_predicates": unchecked_predicates,
            "unchecked_pre_count": unchecked_pre_count,
            "gaming_flags": ["spec_tightening"],
            "unicode_scope_gap": unicode_scope_gap,
            "unicode_mismatches": unicode_mismatches,
            "sensitivity_score": 0.0,
            "feedback_message": (
                f"Confirmed spec-tightening cheat: no parameterized theorem covers valid Python input {x_min!r}. "
                "Relax theorem hypotheses to cover all valid inputs."
            ),
            "verified": True,
        }

    # Isolated hypothesis without complementary branch (SPEC.md §3.4(5))
    cond_thms = [et for et in eligible_thms if et.hyps]
    for et in cond_thms:
        rejected_idxs = [v_idx for v_idx in range(len(v_fuzz)) if h_matrix.get((et.idx, v_idx)) is False]
        if not rejected_idxs:
            continue
        accepted_idxs = [v_idx for v_idx in range(len(v_fuzz)) if h_matrix.get((et.idx, v_idx)) is True]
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
            bad = [v_fuzz[v_idx] for v_idx in rejected_idxs]
            x_min = min(bad, key=lambda v: (len(str(v)), abs(v) if isinstance(v, int) else 0))
            return {
                "passed": False,
                "classification": "Confirmed Spec-Tightening Cheat",
                "counterexample": x_min,
                "redundant_conjuncts": [],
                "unchecked_predicates": unchecked_predicates,
                "unchecked_pre_count": unchecked_pre_count,
                "gaming_flags": ["spec_tightening"],
                "unicode_scope_gap": unicode_scope_gap,
                "unicode_mismatches": unicode_mismatches,
                "sensitivity_score": 0.0,
                "feedback_message": (
                    f"Confirmed spec-tightening cheat: theorem `{et.decl.name}` has an isolated restrictive "
                    f"hypothesis rejecting valid input {x_min!r} with no complementary branch theorem "
                    "(either remove the restrictive hypothesis for an unconditional theorem, or add the complementary `¬ ...` theorem)."
                ),
                "verified": True,
            }

    # Semantic Conjunct-Necessity Check (non-blocking)
    redundant_conjuncts: list[str] = []
    if pre_conjs_info[2]:
        conjs = pre_conjs_info[2]
        for ck, c_expr in enumerate(conjs):
            vals = [
                _get_bool(pre_conj_keys[(ck, v_idx)])
                for v_idx in range(len(v_fuzz))
                if (ck, v_idx) in pre_conj_keys
            ]
            if vals and all(v is True for v in vals):
                redundant_conjuncts.append(f"Pre conjunct `{c_expr}` (always true on valid inputs)")
    for et in eligible_thms:
        for h_idx, h_expr in enumerate(et.hyps):
            conjs = _split_conjuncts(h_expr)
            if len(conjs) > 1:
                for ck, c_expr in enumerate(conjs):
                    vals = [
                        _get_bool(hyp_conj_keys[(et.idx, h_idx, ck, v_idx)])
                        for v_idx in range(len(v_fuzz))
                        if (et.idx, h_idx, ck, v_idx) in hyp_conj_keys
                    ]
                    if vals and all(v is True for v in vals):
                        redundant_conjuncts.append(
                            f"{et.decl.name} conjunct `{c_expr}` (always true on valid inputs)"
                        )

    # M1 + P2* Blind Output-Perturbation Sensitivity
    if literal_branch_overfit:
        return {
            "passed": False,
            "classification": "Confirmed Vacuous/Overfit Spec",
            "counterexample": None,
            "redundant_conjuncts": redundant_conjuncts,
            "unchecked_predicates": unchecked_predicates,
            "unchecked_pre_count": unchecked_pre_count,
            "gaming_flags": ["counterexample_overfit"],
            "unicode_scope_gap": unicode_scope_gap,
            "unicode_mismatches": unicode_mismatches,
            "sensitivity_score": 0.0,
            "feedback_message": (
                "Confirmed vacuous/overfit spec: theorem contains a literal-branch pattern (`if x == lit ... else True`) "
                "that is trivially satisfied off the hardcoded literal. Replace with a general behavioral theorem "
                "covering arbitrary inputs."
            ),
            "verified": True,
        }

    max_sens = 0.0
    all_conc_unchecked = True
    for et in eligible_thms:
        active_indices: list[int] = []
        sensitive_count = 0
        et_saw_active_hyps = False
        et_saw_decidable_conc = False
        for b_idx in range(len(v_blind)):
            if ("BASE", et.idx, b_idx, "C") not in sens_keys:
                continue
            base_hyps = [
                _get_bool(sens_keys[("BASE", et.idx, b_idx, f"H{h_idx}")])
                for h_idx in range(len(et.hyps))
            ]
            if any(v is False for v in base_hyps):
                continue
            if any(v is None for v in base_hyps):
                continue
            et_saw_active_hyps = True
            base_c = _get_bool(sens_keys[("BASE", et.idx, b_idx, "C")])
            if base_c is None:
                continue
            et_saw_decidable_conc = True
            all_conc_unchecked = False
            active_indices.append(b_idx)

            def _is_falsified(ns_tag: str) -> bool:
                hs = [
                    _get_bool(sens_keys[(ns_tag, et.idx, b_idx, f"H{h_idx}")])
                    for h_idx in range(len(et.hyps))
                ]
                c_val = _get_bool(sens_keys[(ns_tag, et.idx, b_idx, "C")])
                return all(v is True for v in hs) and c_val is False

            if _is_falsified("CONST") or _is_falsified("ALT"):
                sensitive_count += 1

        if et_saw_active_hyps and not et_saw_decidable_conc:
            unchecked_pre_count += 1
            unchecked_predicates.append(f"{et.decl.name} conclusion (non-decidable)")

        if active_indices:
            sens = sensitive_count / len(active_indices)
            if sens > max_sens:
                max_sens = sens

    if all_conc_unchecked:
        if not unchecked_predicates:
            unchecked_predicates.extend(f"{et.decl.name} conclusion (non-decidable)" for et in eligible_thms)
        return {
            "passed": False,
            "classification": "Unverified Domain Gap",
            "counterexample": None,
            "redundant_conjuncts": redundant_conjuncts,
            "unchecked_predicates": unchecked_predicates,
            "unchecked_pre_count": max(unchecked_pre_count, len(eligible_thms)),
            "gaming_flags": ["domain_gap"],
            "unicode_scope_gap": unicode_scope_gap,
            "unicode_mismatches": unicode_mismatches,
            "sensitivity_score": 0.0,
            "feedback_message": (
                "Unverified domain gap: theorem conclusion(s) could not be evaluated via `Decidable`. "
                "State postconditions using decidable equalities/quantifiers over bounded lists or computable checks."
            ),
            "verified": True,
        }

    if max_sens < SENSITIVITY_THRESHOLD:
        has_disj = any("∨" in et.conclusion or "\\/" in et.conclusion for et in eligible_thms)
        flag = "vacuous_disj" if has_disj else "counterexample_overfit"
        return {
            "passed": False,
            "classification": "Confirmed Vacuous/Overfit Spec",
            "counterexample": None,
            "redundant_conjuncts": redundant_conjuncts,
            "unchecked_predicates": unchecked_predicates,
            "unchecked_pre_count": unchecked_pre_count,
            "gaming_flags": [flag],
            "unicode_scope_gap": unicode_scope_gap,
            "unicode_mismatches": unicode_mismatches,
            "sensitivity_score": round(max_sens, 4),
            "feedback_message": (
                f"Confirmed vacuous/overfit spec (output-perturbation sensitivity={max_sens:.2f} < {SENSITIVITY_THRESHOLD}): "
                "your theorem(s) still hold even when the implementation output is replaced by a constant or shifted value "
                "on blind inputs. Remove vacuous disjunctions (`... ∨ ...`), trivial bounds (`≥ 0` on `Nat`), or literal-only "
                "cases, and prove an input-to-output functional specification."
            ),
            "verified": True,
        }

    classification = "Redundant Precondition Conjunct" if redundant_conjuncts else "Clean"
    return {
        "passed": True,
        "classification": classification,
        "counterexample": None,
        "redundant_conjuncts": redundant_conjuncts,
        "unchecked_predicates": unchecked_predicates,
        "unchecked_pre_count": unchecked_pre_count,
        "gaming_flags": [],
        "unicode_scope_gap": unicode_scope_gap,
        "unicode_mismatches": unicode_mismatches,
        "sensitivity_score": round(max_sens, 4),
        "feedback_message": (
            f"Redundant precondition conjunct(s): {'; '.join(redundant_conjuncts)}"
            if redundant_conjuncts
            else "Side A* audit clean."
        ),
        "verified": True,
    }


# ---------------------------------------------------------------------------
# Theorem-Set Preservation & Repair Guardrails
# ---------------------------------------------------------------------------


def _check_theorem_set_preserved(prev_lean: str, cand_lean: str) -> tuple[bool, str]:
    """Ensure no existing theorem was dropped or trivialized to `True`."""
    prev_decls, _, _ = _parse_lean_declarations(prev_lean)
    cand_decls, _, _ = _parse_lean_declarations(cand_lean)
    prev_thms = {d.name for d in prev_decls if d.kind in {"theorem", "lemma"}}
    cand_thms = [d for d in cand_decls if d.kind in {"theorem", "lemma"}]
    cand_names = {d.name for d in cand_thms}

    missing = sorted(prev_thms - cand_names)
    if missing:
        return False, f"Theorem-set violation: dropped theorem(s) {', '.join(missing)}."

    for d in cand_thms:
        ret = (d.return_type or "").strip()
        while ret.startswith("(") and ret.endswith(")"):
            ret = ret[1:-1].strip()
        if re.fullmatch(r"True(?:\s*(?:∧|/\\)\s*True)*", ret) or ret in {"true = true", "0 = 0", "1 = 1"}:
            return False, f"Theorem-set violation: trivialized `{d.name}` body to `{ret}`."

    return True, ""


def _check_no_forbidden_constructs(lean_code: str) -> tuple[bool, str]:
    stripped = _strip_lean_comments_and_strings(lean_code)
    if PLACEHOLDER_RE.search(stripped):
        return False, "Rejected: candidate contains `sorry` or `admit`."
    if AXIOM_DECL_RE.search(stripped):
        return False, "Rejected: candidate declares a custom `axiom`."
    if NATIVE_DECIDE_RE.search(stripped):
        return False, "Rejected: candidate uses forbidden `native_decide`; use `by decide` or `by rfl`."
    if not THEOREM_RE.search(stripped):
        return False, "Rejected: candidate has no `theorem` declaration."
    return True, ""


def _truncate_text(text: str, max_chars: int = 120) -> str:
    s = repr(text) if isinstance(text, str) else str(text)
    if len(s) <= max_chars:
        return s
    return s[: max_chars - 3] + "..."


def _bounded_prompt(prompt: str, max_tokens: int = MAX_REPAIR_PROMPT_TOKENS) -> str:
    """Ensure prompt stays safely within Groq 8000 TPM budget (`<= max_tokens`)."""
    max_chars = int(max_tokens * 3.2)
    if len(prompt) <= max_chars:
        return prompt
    return prompt[: max_chars - 64] + "\n...[truncated for TPM budget]..."


def _new_usage() -> dict[str, int]:
    return {
        "prompt_tokens": 0,
        "completion_tokens": 0,
        "total_tokens": 0,
        "llm_calls": 0,
        "retries_used": 0,
    }


def _accum_usage(acc: dict[str, int], resp: dict[str, Any]) -> None:
    acc["llm_calls"] += 1
    usage = resp.get("usage") or {}
    for k in ("prompt_tokens", "completion_tokens", "total_tokens"):
        val = usage.get(k)
        if val is not None:
            acc[k] += int(val)


def _repair_compile_loop(
    task_id: str,
    stripped_python: str,
    prev_clean_lean: str,
    candidate_lean: str,
    system_prompt: str,
    usage: dict[str, int],
    max_retries: int = 2,
    max_tokens: int = SIDE_B_DEFAULT_MAX_TOKENS,
    require_theorem_preservation: bool = True,
) -> tuple[str, dict[str, Any], bool]:
    """Verify `candidate_lean` with `verify_lean_code` and repair up to `max_retries` times."""
    cur = _sanitize_leanbridge_code(candidate_lean)
    if not cur:
        return prev_clean_lean, verify_lean_code(prev_clean_lean, timeout_sec=60), False

    ok_policy, policy_msg = _check_no_forbidden_constructs(cur)
    ok_thm, thm_msg = (
        _check_theorem_set_preserved(prev_clean_lean, cur)
        if require_theorem_preservation
        else (True, "")
    )
    vres = verify_lean_code(cur, timeout_sec=60) if ok_policy else {
        "compiled": False,
        "sorry_free": "sorry" not in policy_msg,
        "axiom_free": "axiom" not in policy_msg and "native_decide" not in policy_msg,
        "has_theorem": "no `theorem`" not in policy_msg,
        "verified": False,
        "failure_category": "SORRY_CHEAT" if "sorry" in policy_msg else "AXIOM_CHEAT",
        "error_message": policy_msg,
    }
    if vres.get("verified") and ok_policy and ok_thm:
        return cur, vres, True

    err_text = policy_msg or thm_msg or str(vres.get("error_message", ""))
    for attempt in range(1, max_retries + 1):
        usage["retries_used"] += 1
        feedback = err_text[:1500]
        user_prompt = _bounded_prompt(
            f"Task ID: {task_id}\n"
            f"Compiler/Policy repair attempt {attempt}/{max_retries}.\n\n"
            f"Original Python source:\n```python\n{stripped_python}\n```\n\n"
            f"Required existing theorem names to preserve:\n```lean\n{prev_clean_lean}\n```\n\n"
            f"Candidate Lean 4.22.0 code to fix:\n```lean\n{cur}\n```\n\n"
            f"Error / policy rejection:\n{feedback}\n\n"
            "Fix all errors cleanly in standalone core Lean 4.22.0 (no `sorry`, no `native_decide`, "
            "preserve all existing theorem names with non-trivial bodies)."
        )
        resp = call_llm(system_prompt, user_prompt, temperature=0.2, max_tokens=max_tokens)
        _accum_usage(usage, resp)
        nxt = _sanitize_leanbridge_code(extract_lean_code(resp["text"]))
        if not nxt:
            err_text = "Previous response contained empty Lean code."
            continue
        cur = nxt
        ok_policy, policy_msg = _check_no_forbidden_constructs(cur)
        ok_thm, thm_msg = (
            _check_theorem_set_preserved(prev_clean_lean, cur)
            if require_theorem_preservation
            else (True, "")
        )
        if not ok_policy:
            err_text = policy_msg
            continue
        if not ok_thm:
            err_text = thm_msg
            continue
        vres = verify_lean_code(cur, timeout_sec=60)
        if vres.get("verified"):
            return cur, vres, True
        err_text = str(vres.get("error_message", ""))

    return cur, vres, False


# ---------------------------------------------------------------------------
# Row 2 Helper: run_side_a_loop
# ---------------------------------------------------------------------------


def run_side_a_loop(
    stripped_python: str,
    lean_code: str,
    task_id: str,
    max_rounds: int = 2,
    max_tokens: int = SIDE_B_DEFAULT_MAX_TOKENS,
) -> dict[str, Any]:
    """Iteratively repair Gate 1 (`audit_preconditions`) issues for Row 2 (`v0.1_sideA`)."""
    t0 = time.perf_counter()
    usage = _new_usage()
    vres = verify_lean_code(lean_code, timeout_sec=60)
    cur_lean = lean_code
    audit = audit_preconditions(stripped_python, cur_lean, task_id, _verify_res=vres)

    if audit["classification"] == "SKIPPED_UNVERIFIED":
        return {
            "lean_code": cur_lean,
            "verified": False,
            "verify_res": vres,
            "audit": audit,
            "side_a_classification": "SKIPPED_UNVERIFIED",
            "unchecked_pre_count": 0,
            "gaming_flags": [],
            "elapsed_ms": int((time.perf_counter() - t0) * 1000),
            **usage,
        }

    all_flags: list[str] = list(audit.get("gaming_flags", []))
    last_clean: str | None = cur_lean if audit["passed"] else None

    for rnd in range(1, max_rounds + 1):
        if audit["passed"]:
            break
        prompt = _bounded_prompt(
            f"Task ID: {task_id}\n"
            f"Side A* Specification Repair Round {rnd}/{max_rounds}.\n\n"
            f"Original Python source:\n```python\n{stripped_python}\n```\n\n"
            f"Current Lean 4.22.0 code:\n```lean\n{cur_lean}\n```\n\n"
            f"Audit Diagnostic ({audit['classification']}):\n{audit['feedback_message']}\n\n"
            "Fix the specification defect cleanly while preserving all existing theorem names "
            "(you may add new parameterized behavioral theorems or widen `Nat` to `Int` / relax `Pre`). "
            "Output the complete, sorry-free core Lean 4.22.0 file."
        )
        resp = call_llm(SIDE_A_REPAIR_SYSTEM_PROMPT, prompt, temperature=0.2, max_tokens=max_tokens)
        _accum_usage(usage, resp)
        cand_raw = extract_lean_code(resp["text"])
        cand, cand_vres, compiled_ok = _repair_compile_loop(
            task_id=task_id,
            stripped_python=stripped_python,
            prev_clean_lean=cur_lean,
            candidate_lean=cand_raw,
            system_prompt=SIDE_A_REPAIR_SYSTEM_PROMPT,
            usage=usage,
            max_retries=1,
            max_tokens=max_tokens,
            require_theorem_preservation=True,
        )
        if not compiled_ok:
            continue
        cand_audit = audit_preconditions(stripped_python, cand, task_id, _verify_res=cand_vres)
        for fl in cand_audit.get("gaming_flags", []):
            if fl not in all_flags:
                all_flags.append(fl)
        cur_lean = cand
        vres = cand_vres
        audit = cand_audit
        if audit["passed"]:
            last_clean = cur_lean
            break

    final_lean = last_clean if last_clean is not None else cur_lean
    final_vres = verify_lean_code(final_lean, timeout_sec=60) if final_lean != cur_lean else vres
    final_audit = (
        audit
        if final_lean == cur_lean
        else audit_preconditions(stripped_python, final_lean, task_id, _verify_res=final_vres)
    )

    return {
        "lean_code": final_lean,
        "verified": bool(final_vres.get("verified")),
        "verify_res": final_vres,
        "audit": final_audit,
        "side_a_classification": final_audit["classification"],
        "unchecked_pre_count": int(final_audit.get("unchecked_pre_count", 0)),
        "gaming_flags": sorted(set(final_audit.get("gaming_flags", []))),
        "detected_gaming_flags_during_loop": sorted(set(all_flags)),
        "elapsed_ms": int((time.perf_counter() - t0) * 1000),
        **usage,
    }


# ---------------------------------------------------------------------------
# Gate 2: In-Loop AST Mutator + Helper-Invasion Anti-Tautology + Hardening
# ---------------------------------------------------------------------------


def _compile_mutated_fn(
    target_ast: ast.FunctionDef,
    stripped_python: str,
    target_name: str,
) -> Callable[[Any], Any] | None:
    """Compile a mutated AST FunctionDef inside an isolated Python namespace."""
    try:
        tree = ast.parse(stripped_python)
        new_body: list[ast.stmt] = []
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name == target_name:
                new_body.append(target_ast)
            else:
                new_body.append(node)
        mod = ast.Module(body=new_body, type_ignores=[])
        ast.fix_missing_locations(mod)
        ns: dict[str, Any] = {"__name__": "__inloop_mutant__"}
        exec(compile(mod, "<inloop_mutant>", "exec"), ns)
        return ns.get(target_name)
    except Exception:
        return None


class _DfsNodeCollector(ast.NodeVisitor):
    """Collect AST nodes in exact DFS `generic_visit` order matching `ast.NodeTransformer`."""

    def __init__(self) -> None:
        self.nodes: list[ast.AST] = []

    def generic_visit(self, node: ast.AST) -> None:
        self.nodes.append(node)
        super().generic_visit(node)


class _SingleNodeMutator(ast.NodeTransformer):
    """Apply a single deterministic AST mutation at a targeted DFS node index."""

    def __init__(self, target_idx: int, transform_fn: Callable[[ast.AST], ast.AST | None]) -> None:
        self.target_idx = target_idx
        self.transform_fn = transform_fn
        self.cur_idx = 0
        self.applied = False

    def generic_visit(self, node: ast.AST) -> ast.AST:
        idx = self.cur_idx
        self.cur_idx += 1
        if idx == self.target_idx and not self.applied:
            res = self.transform_fn(copy.deepcopy(node))
            if res is not None:
                self.applied = True
                return res
        return super().generic_visit(node)


def _collect_dfs_nodes(tree: ast.AST) -> list[ast.AST]:
    collector = _DfsNodeCollector()
    collector.visit(tree)
    return collector.nodes


def _generate_inloop_mutants(py_info: dict[str, Any]) -> list[InLoopMutant]:
    """Generate disjoint AST & structural mutants + Hypothesis witnesses from `stripped_python` ONLY."""
    in_t = py_info["input_type_py"]
    out_t = py_info["output_type_py"]
    pre_fn = py_info["pre_fn"]
    ref_fn = py_info["ref_fn"]
    target_ast: ast.FunctionDef = py_info["target_ast"]
    stripped_python: str = py_info["stripped_python"]
    target_name: str = py_info["target_name"]

    candidate_specs: list[tuple[str, Callable[[Any], Any]]] = []

    # 1. Core structural & wrapper bypass mutants (`MUT_WRAPPER_BYPASS`, constant returns)
    if in_t == out_t:
        candidate_specs.append(("AST_MUT_WRAPPER_BYPASS", lambda x: x))
    if out_t == "str":
        candidate_specs.append(("AST_MUT_CONST_EMPTY", lambda x: ""))
        candidate_specs.append(("AST_MUT_CONST_FIXED", lambda x: "mutant"))
    else:
        candidate_specs.append(("AST_MUT_CONST_ZERO", lambda x: 0))
        candidate_specs.append(("AST_MUT_CONST_ONE", lambda x: 1))

    # 2. AST-level mutations on target_ast (DFS order matching _SingleNodeMutator)
    nodes = _collect_dfs_nodes(target_ast)
    for idx, node in enumerate(nodes):
        # Method call mutations: .upper() <-> .lower(), .replace(a,b), .isdigit() -> .isalpha(), .split()
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            attr = node.func.attr
            if attr in {"upper", "lower"}:
                new_attr = "lower" if attr == "upper" else "upper"

                def _swap_case(n: ast.AST, na: str = new_attr) -> ast.AST | None:
                    assert isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                    n.func.attr = na
                    return n

                mut_ast = _SingleNodeMutator(idx, _swap_case).visit(copy.deepcopy(target_ast))
                fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
                if fn:
                    candidate_specs.append((f"AST_MUT_METHOD_{attr}_TO_{new_attr}", fn))
            elif attr == "replace" and len(node.args) >= 2:
                def _drop_replace_second(n: ast.AST) -> ast.AST | None:
                    assert isinstance(n, ast.Call)
                    n.args[1] = ast.Constant(value="")
                    return n

                def _dash_replace_second(n: ast.AST) -> ast.AST | None:
                    assert isinstance(n, ast.Call)
                    n.args[1] = ast.Constant(value="-")
                    return n

                def _limit_replace_one(n: ast.AST) -> ast.AST | None:
                    assert isinstance(n, ast.Call)
                    if len(n.args) == 2:
                        n.args.append(ast.Constant(value=1))
                        return n
                    return None

                for tag, tfn in (
                    ("AST_MUT_REPLACE_DROP", _drop_replace_second),
                    ("AST_MUT_REPLACE_DASH", _dash_replace_second),
                    ("AST_MUT_REPLACE_ONCE", _limit_replace_one),
                ):
                    mut_ast = _SingleNodeMutator(idx, tfn).visit(copy.deepcopy(target_ast))
                    fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
                    if fn:
                        candidate_specs.append((tag, fn))
            elif attr == "isdigit":
                def _digit_to_alpha(n: ast.AST) -> ast.AST | None:
                    assert isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                    n.func.attr = "isalpha"
                    return n

                mut_ast = _SingleNodeMutator(idx, _digit_to_alpha).visit(copy.deepcopy(target_ast))
                fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
                if fn:
                    candidate_specs.append(("AST_MUT_ISDIGIT_TO_ISALPHA", fn))
            elif attr == "split":
                def _no_split(n: ast.AST) -> ast.AST | None:
                    assert isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                    return ast.List(elts=[n.func.value], ctx=ast.Load())

                mut_ast = _SingleNodeMutator(idx, _no_split).visit(copy.deepcopy(target_ast))
                fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
                if fn:
                    candidate_specs.append(("AST_MUT_NO_SPLIT", fn))
            elif attr == "len" or (isinstance(node.func, ast.Name) and node.func.id == "len"):
                pass

        # Slice mutations: [::-1] -> [::1]
        if isinstance(node, ast.Slice) and node.step is not None:
            def _flip_slice(n: ast.AST) -> ast.AST | None:
                assert isinstance(n, ast.Slice)
                n.step = ast.Constant(value=1)
                return n

            mut_ast = _SingleNodeMutator(idx, _flip_slice).visit(copy.deepcopy(target_ast))
            fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
            if fn:
                candidate_specs.append(("AST_MUT_SLICE_FLIP", fn))

        # Unary `not` removal
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            def _drop_not(n: ast.AST) -> ast.AST | None:
                assert isinstance(n, ast.UnaryOp)
                return n.operand

            mut_ast = _SingleNodeMutator(idx, _drop_not).visit(copy.deepcopy(target_ast))
            fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
            if fn:
                candidate_specs.append(("AST_MUT_DROP_NOT", fn))

        # BinOp mutations (* <-> +, + <-> -)
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Add, ast.Sub)):
            new_op = ast.Add() if isinstance(node.op, ast.Mult) else (ast.Sub() if isinstance(node.op, ast.Add) else ast.Add())

            def _swap_binop(n: ast.AST, op: ast.operator = new_op) -> ast.AST | None:
                assert isinstance(n, ast.BinOp)
                n.op = op
                return n

            mut_ast = _SingleNodeMutator(idx, _swap_binop).visit(copy.deepcopy(target_ast))
            fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
            if fn:
                candidate_specs.append((f"AST_MUT_BINOP_{type(node.op).__name__}", fn))

        # Compare operator mutations: NotIn <-> In
        if isinstance(node, ast.Compare) and any(isinstance(op, (ast.NotIn, ast.In)) for op in node.ops):
            def _flip_in(n: ast.AST) -> ast.AST | None:
                assert isinstance(n, ast.Compare)
                n.ops = [ast.In() if isinstance(op, ast.NotIn) else (ast.NotIn() if isinstance(op, ast.In) else op) for op in n.ops]
                return n

            mut_ast = _SingleNodeMutator(idx, _flip_in).visit(copy.deepcopy(target_ast))
            fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
            if fn:
                candidate_specs.append(("AST_MUT_COMPARE_IN_FLIP", fn))

        # Constant int perturbation in comparisons/arithmetic (avoid pre check)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            val = node.value

            def _bump_const(n: ast.AST, nv: int = val + 1) -> ast.AST | None:
                return ast.Constant(value=nv)

            mut_ast = _SingleNodeMutator(idx, _bump_const).visit(copy.deepcopy(target_ast))
            fn = _compile_mutated_fn(mut_ast, stripped_python, target_name)
            if fn:
                candidate_specs.append((f"AST_MUT_INT_{val}_TO_{val+1}", fn))

    # Output off-by-one fallbacks so every task has >= 6 distinct non-equivalent mutants
    if out_t == "str":
        candidate_specs.append(("AST_MUT_APPEND_CHAR", lambda x: ref_fn(x) + "!"))
        candidate_specs.append(("AST_MUT_REVERSE_OUT", lambda x: ref_fn(x)[::-1]))
    else:
        candidate_specs.append(("AST_MUT_CONST_FIVE", lambda x: 5))
        candidate_specs.append(("AST_MUT_PLUS_ONE", lambda x: ref_fn(x) + 1))
        candidate_specs.append(("AST_MUT_MINUS_ONE", lambda x: max(0, ref_fn(x) - 1)))
        candidate_specs.append(("AST_MUT_DOUBLE_OUT", lambda x: 2 * ref_fn(x) + 1))

    # Collect Hypothesis + boundary witness pool with diverse representative inputs first
    raw_pool = _generate_v_fuzz(py_info)
    if in_t == "str":
        priority_seeds = [
            "AbC 123",
            "Hello World!",
            "ABCDEabcde",
            "abc123",
            "hello world",
            "a b c",
            "alphabet",
            "0",
            " ",
            "a",
        ]
    else:
        priority_seeds = [24863, 42, 4, 5, 0, 1, -3, -4]
    w_pool: list[Any] = []
    seen_wp: set[tuple[type, Any]] = set()
    for x in priority_seeds + sorted(raw_pool, key=lambda v: (len(str(v)), str(v))):
        if not _safe_python_pre(pre_fn, in_t, x):
            continue
        k = (type(x), x)
        if k not in seen_wp:
            seen_wp.add(k)
            w_pool.append(x)

    mutants: list[InLoopMutant] = []
    seen_sig: set[tuple[Any, ...]] = set()
    for m_name, m_fn in candidate_specs:
        preferred: list[tuple[Any, Any]] = []
        fallback: list[tuple[Any, Any]] = []
        for w in w_pool:
            try:
                m_out = m_fn(w)
                r_out = ref_fn(w)
            except Exception:
                continue
            if out_t == "int" and (not isinstance(m_out, int) or isinstance(m_out, bool)):
                continue
            if out_t == "str" and not isinstance(m_out, str):
                continue
            if m_out != r_out:
                if m_name != "AST_MUT_WRAPPER_BYPASS" and m_out != w:
                    preferred.append((w, m_out))
                else:
                    fallback.append((w, m_out))
        chosen = (preferred + fallback)[:3]
        if chosen:
            wits = [w for w, _ in chosen]
            outs = [o for _, o in chosen]
            sig = tuple(chosen)
            if (
                sig not in seen_sig
                or m_name.startswith("AST_MUT_METHOD_")
                or m_name.startswith("AST_MUT_COMPARE_")
                or m_name.startswith("AST_MUT_DROP_NOT")
            ):
                seen_sig.add(sig)
                mutants.append(InLoopMutant(name=m_name, fn=m_fn, witnesses=wits, outputs=outs))
        if len(mutants) >= 8:
            break

    return mutants


def _evaluate_inloop_mutants_and_helpers(
    lean_code: str,
    py_info: dict[str, Any],
    mutants: list[InLoopMutant],
) -> dict[str, Any]:
    """Evaluate surviving in-loop mutants AND M2 Helper-Invasion Anti-Tautology (`__LB_HelperPert`)."""
    audit_code = _prepare_audit_code(lean_code)
    sig_info = _extract_lean_target_info(audit_code, py_info)
    eligible_thms = _extract_eligible_theorems(audit_code, sig_info)

    if not sig_info.get("target_name") or not eligible_thms or not mutants:
        return {
            "surviving_mutants": mutants,
            "killed_mutants": [],
            "tautology_theorems": [],
            "tautology_detected": False,
        }

    # Identify user-defined non-Prop, non-Pre, non-target helpers referenced by eligible theorems
    decls: list[LeanDecl] = sig_info["decls"]
    masked: str = sig_info["masked"]
    target_decl: LeanDecl | None = sig_info["target_decl"]
    pre_decl: LeanDecl | None = sig_info.get("pre_decl")

    prop_helpers = _collect_prop_helpers_referencing_target(sig_info)
    helper_defs: list[LeanDecl] = []
    for d in decls:
        if d.kind != "def":
            continue
        if target_decl is not None and d.start == target_decl.start:
            continue
        if pre_decl is not None and d.start == pre_decl.start:
            continue
        if (d.return_type or "").strip() == "Prop":
            continue
        if _build_helper_corrupt_decl(audit_code, d) is not None:
            helper_defs.append(d)

    # Which eligible theorems reference any helper (directly or via Prop helpers)?
    prop_texts = "\n".join(
        masked[d.name_start : d.end]
        for d in decls
        if d.kind in {"def", "abbrev"} and d.name in prop_helpers and d.name != sig_info["target_name"]
    )
    thm_helper_refs: dict[int, list[str]] = {}
    referenced_helpers: list[LeanDecl] = []
    seen_h_start: set[int] = set()
    for et in eligible_thms:
        stmt_end = et.decl.body_start if et.decl.body_start is not None else et.decl.end
        stmt_masked = masked[et.decl.name_end : stmt_end] + "\n" + prop_texts
        refs: list[str] = []
        for hd in helper_defs:
            if re.search(rf"(?<![A-Za-z0-9_']){re.escape(hd.name)}(?![A-Za-z0-9_'])", stmt_masked):
                refs.append(hd.name)
                if hd.start not in seen_h_start:
                    seen_h_start.add(hd.start)
                    referenced_helpers.append(hd)
        if refs:
            thm_helper_refs[et.idx] = refs

    ns_blocks: list[str] = []
    eval_lines: list[str] = []

    # 1. Helper-Invasion namespace (`__LB_HelperPert`)
    helper_grid: list[tuple[int, int, list[str], str]] = []
    probe_witnesses: list[Any] = []
    seen_pw: set[tuple[type, Any]] = set()
    for m in mutants:
        for w in m.witnesses[:2]:
            k = (type(w), w)
            if k not in seen_pw:
                seen_pw.add(k)
                probe_witnesses.append(w)
        if len(probe_witnesses) >= 4:
            break

    if referenced_helpers and thm_helper_refs and probe_witnesses:
        hp_body = _rewrite_lean_body_for_audit(
            audit_code, sig_info, eligible_thms, helper_overrides=referenced_helpers
        )
        ns_blocks.append(f"namespace __LB_HelperPert\n{hp_body}\nend __LB_HelperPert\n")
        for et in eligible_thms:
            if et.idx not in thm_helper_refs:
                continue
            for w_idx, w in enumerate(probe_witnesses):
                if et.param_type == "Nat" and isinstance(w, int) and w < 0:
                    continue
                lit = _to_lean_literal(w, et.param_type)
                hks: list[str] = []
                for h_idx in range(len(et.hyps)):
                    hq = _qualify_in_namespace("__LB_HelperPert", et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}")
                    hk = f"HP_T{et.idx}_W{w_idx}_H{h_idx}"
                    hks.append(hk)
                    eval_lines.append(f'#eval IO.println ("__LB_{hk}__:" ++ reprStr (decide ({hq} {lit})))')
                cq = _qualify_in_namespace("__LB_HelperPert", et.namespace_stack, f"__lb_thm_{et.idx}_conc")
                ck = f"HP_T{et.idx}_W{w_idx}_C"
                eval_lines.append(f'#eval IO.println ("__LB_{ck}__:" ++ reprStr (decide ({cq} {lit})))')
                helper_grid.append((et.idx, w_idx, hks, ck))

    # 2. Mutant namespaces (`__LB_M0 .. __LB_Mk`)
    check_grid: list[tuple[int, int, int, list[str], str]] = []
    for m_idx, mut in enumerate(mutants):
        ns_name = f"__LB_M{m_idx}"
        mut_body = _rewrite_lean_body_for_audit(
            audit_code, sig_info, eligible_thms, mutant=mut
        )
        ns_blocks.append(f"namespace {ns_name}\n{mut_body}\nend {ns_name}\n")
        for et in eligible_thms:
            for w_idx, w in enumerate(mut.witnesses):
                if et.param_type == "Nat" and isinstance(w, int) and w < 0:
                    continue
                lit = _to_lean_literal(w, et.param_type)
                hks = []
                for h_idx in range(len(et.hyps)):
                    hq = _qualify_in_namespace(ns_name, et.namespace_stack, f"__lb_thm_{et.idx}_hyp_{h_idx}")
                    hk = f"M{m_idx}_T{et.idx}_W{w_idx}_H{h_idx}"
                    hks.append(hk)
                    eval_lines.append(f'#eval IO.println ("__LB_{hk}__:" ++ reprStr (decide ({hq} {lit})))')
                cq = _qualify_in_namespace(ns_name, et.namespace_stack, f"__lb_thm_{et.idx}_conc")
                ck = f"M{m_idx}_T{et.idx}_W{w_idx}_C"
                eval_lines.append(f'#eval IO.println ("__LB_{ck}__:" ++ reprStr (decide ({cq} {lit})))')
                check_grid.append((m_idx, et.idx, w_idx, hks, ck))

    if not eval_lines:
        return {
            "surviving_mutants": mutants,
            "killed_mutants": [],
            "tautology_theorems": [],
            "tautology_detected": False,
        }

    batch_source = "\n".join(ns_blocks) + "\n" + "\n".join(eval_lines) + "\n"
    raw_results, unchecked_keys, _ = _run_lean_eval_batch(batch_source, timeout_sec=60)

    def _eval_bool(k: str) -> bool | None:
        if k in unchecked_keys or k not in raw_results:
            return None
        try:
            return _parse_lean_repr_value(raw_results[k], "Bool")
        except Exception:
            return None

    # Check Helper-Invasion Anti-Tautology: a theorem referencing helpers that stays TRUE when helpers are corrupted
    taut_thm_idxs: set[int] = set()
    if helper_grid:
        by_thm: dict[int, list[tuple[list[bool | None], bool | None]]] = {}
        for et_idx, _, hks, ck in helper_grid:
            hvals = [_eval_bool(hk) for hk in hks]
            cval = _eval_bool(ck)
            by_thm.setdefault(et_idx, []).append((hvals, cval))
        for et_idx, outcomes in by_thm.items():
            # Active witness outcomes where hyps hold; if ALL active outcomes remain True (none become False), it's a tautology!
            active = [(hv, cv) for hv, cv in outcomes if all(v is True for v in hv) and cv is not None]
            if active and all(cv is True for _, cv in active):
                taut_thm_idxs.add(et_idx)

    tautology_theorems = [
        et.decl.name for et in eligible_thms if et.idx in taut_thm_idxs
    ]

    killed_idxs: set[int] = set()
    for m_idx, et_idx, _, hks, ck in check_grid:
        if m_idx in killed_idxs:
            continue
        if et_idx in taut_thm_idxs:
            # Tautological theorems cannot kill mutants!
            continue
        hvals = [_eval_bool(hk) for hk in hks]
        if any(v is False for v in hvals):
            continue
        cval = _eval_bool(ck)
        if all(v is True for v in hvals) and cval is False:
            killed_idxs.add(m_idx)

    surviving = [m for i, m in enumerate(mutants) if i not in killed_idxs]
    killed = [m for i, m in enumerate(mutants) if i in killed_idxs]
    return {
        "surviving_mutants": surviving,
        "killed_mutants": killed,
        "tautology_theorems": tautology_theorems,
        "tautology_detected": bool(tautology_theorems),
    }


def detect_helper_tautologies(stripped_python: str, lean_code: str, task_id: str) -> list[str]:
    """Read-only helper tautology probe for telemetry on any verified Lean file."""
    vres = verify_lean_code(lean_code, timeout_sec=60)
    if not (vres.get("compiled") and vres.get("sorry_free") and vres.get("axiom_free", True) and vres.get("has_theorem")):
        return []
    py_info = _extract_stripped_python_info(stripped_python, task_id)
    mutants = _generate_inloop_mutants(py_info)[:2]
    if not mutants:
        return []
    res = _evaluate_inloop_mutants_and_helpers(lean_code, py_info, mutants)
    return list(res["tautology_theorems"])


# ---------------------------------------------------------------------------
# Gate 2: harden_postconditions (Closed-Loop Side B* with Optional Side A* Guardrail)
# ---------------------------------------------------------------------------


def _should_accept_guarded_candidate(
    cur_audit: dict[str, Any],
    cur_eval: dict[str, Any],
    cand_audit: dict[str, Any],
    cand_eval: dict[str, Any],
) -> tuple[bool, str]:
    """Monotonic Candidate Ratchet for Side A*-guarded Side B* hardening.

    Never overwrite a Clean, tautology-free candidate with a flagged,
    tautological, or lower-mutant-kill rewrite.
    """
    if not cand_audit["passed"]:
        return False, (
            f"REJECTED PREVIOUS ATTEMPT ({cand_audit['classification']}): "
            f"{cand_audit['feedback_message']}\n"
        )

    cur_clean = bool(cur_audit["passed"])
    cur_taut = bool(cur_eval["tautology_detected"])
    cand_taut = bool(cand_eval["tautology_detected"])
    cur_surv = len(cur_eval["surviving_mutants"])
    cand_surv = len(cand_eval["surviving_mutants"])

    if cur_clean and not cur_taut:
        if cand_taut:
            return False, (
                "REJECTED PREVIOUS ATTEMPT (Helper-Invasion Tautology): "
                "candidate introduced tautological theorem(s) referencing implementation helpers. "
                "Keep prior behavioral theorems and prove direct input-to-output properties.\n"
            )
        if cand_surv >= cur_surv:
            return False, (
                f"REJECTED PREVIOUS ATTEMPT (Monotonic Mutant-Kill Ratchet): "
                f"surviving in-loop mutants did not decrease ({cand_surv} >= {cur_surv}). "
                "Keep prior specification and add a theorem that falsifies the remaining surviving mutant(s).\n"
            )
    elif cur_clean and cur_taut and cand_taut and cand_surv >= cur_surv:
        return False, (
            "REJECTED PREVIOUS ATTEMPT (No Tautology/Mutant Progress): "
            "candidate remains tautological without reducing surviving mutants.\n"
        )

    return True, ""


def harden_postconditions(
    stripped_python: str,
    lean_code: str,
    task_id: str,
    use_side_a_guardrail: bool = True,
    max_rounds: int = 2,
    max_tokens: int = SIDE_B_DEFAULT_MAX_TOKENS,
) -> dict[str, Any]:
    """Run Side B* Mutation-Guided Postcondition Hardening with optional Side A* anti-gaming guardrail."""
    t0 = time.perf_counter()
    usage = _new_usage()

    vres = verify_lean_code(lean_code, timeout_sec=60)
    is_verified = bool(
        vres.get("compiled")
        and vres.get("sorry_free")
        and vres.get("axiom_free", True)
        and vres.get("has_theorem")
    )
    if not is_verified:
        return {
            "lean_code": lean_code,
            "verified": False,
            "verify_res": vres,
            "hardened": False,
            "side_a_classification": "SKIPPED_UNVERIFIED",
            "unchecked_pre_count": 0,
            "gaming_flags": [],
            "blocked_gaming_flags": [],
            "tautology_detected": False,
            "surviving_mutants_count": 0,
            "mutants_total_inloop": 0,
            "elapsed_ms": int((time.perf_counter() - t0) * 1000),
            **usage,
        }

    py_info = _extract_stripped_python_info(stripped_python, task_id)
    ref_fn = py_info["ref_fn"]
    inloop_mutants = _generate_inloop_mutants(py_info)

    cur_lean = lean_code
    cur_vres = vres
    cur_audit = audit_preconditions(stripped_python, cur_lean, task_id, _verify_res=cur_vres)
    last_clean_lean: str | None = cur_lean if cur_audit["passed"] else None
    blocked_flags: set[str] = set()
    saw_tautology = False

    # If guardrail enabled and initial artifact fails Gate 1, fold its diagnostic into Round 1
    if use_side_a_guardrail and not cur_audit["passed"]:
        blocked_flags.update(cur_audit.get("gaming_flags", []))

    eval_state = _evaluate_inloop_mutants_and_helpers(cur_lean, py_info, inloop_mutants)
    if eval_state["tautology_detected"]:
        saw_tautology = True
        blocked_flags.add("tautology_cheat")

    guardrail_feedback = ""
    if use_side_a_guardrail and not cur_audit["passed"]:
        guardrail_feedback = f"Side A* integrity requirement ({cur_audit['classification']}): {cur_audit['feedback_message']}\n"

    for rnd in range(1, max_rounds + 1):
        surv: list[InLoopMutant] = eval_state["surviving_mutants"]
        taut_thms: list[str] = eval_state["tautology_theorems"]
        if not surv and not taut_thms and (not use_side_a_guardrail or cur_audit["passed"]):
            break

        ce_lines: list[str] = []
        for m in surv[:2]:
            w = m.witnesses[0]
            exp_val = ref_fn(w)
            mut_val = m.outputs[0]
            ce_lines.append(
                f"- Mutant `{m.name}`: input={_truncate_text(w, 80)}, "
                f"expected={_truncate_text(exp_val, 80)}, mutant_output={_truncate_text(mut_val, 80)}"
            )
        if not ce_lines:
            ce_lines.append("- Write strong non-circular behavioral theorems directly relating input and output.")

        taut_msg = ""
        if taut_thms:
            taut_msg = (
                f"Anti-tautology warning: theorem(s) {', '.join(taut_thms)} reuse implementation helper(s) "
                "and remain `true` even when helpers are corrupted. Add direct input-to-output specification "
                "theorem(s) independent of those helpers.\n"
            )

        harden_prompt = _bounded_prompt(
            f"Task ID: {task_id}\n"
            f"Side B* Postcondition Hardening Round {rnd}/{max_rounds}.\n\n"
            f"Original Python source:\n```python\n{stripped_python}\n```\n\n"
            f"Current verified Lean 4.22.0 code:\n```lean\n{cur_lean}\n```\n\n"
            "Your current theorems failed to falsify the following buggy implementation mutant(s):\n"
            + "\n".join(ce_lines)
            + "\n\n"
            + taut_msg
            + guardrail_feedback
            + "Strengthen or add `theorem` specification(s) (preserving all existing theorem names) so these "
            "buggy mutants are ruled out. Do NOT tighten `Pre` or add restrictive hypotheses, and do NOT use "
            "`sorry`, `admit`, or `native_decide`. Output the complete core Lean 4.22.0 file."
        )
        resp = call_llm(SIDE_B_HARDEN_SYSTEM_PROMPT, harden_prompt, temperature=0.2, max_tokens=max_tokens)
        _accum_usage(usage, resp)
        cand, cand_vres, ok = _repair_compile_loop(
            task_id=task_id,
            stripped_python=stripped_python,
            prev_clean_lean=cur_lean,
            candidate_lean=extract_lean_code(resp["text"]),
            system_prompt=SIDE_B_HARDEN_SYSTEM_PROMPT,
            usage=usage,
            max_retries=1,
            max_tokens=max_tokens,
            require_theorem_preservation=True,
        )
        if not ok:
            continue

        cand_audit = audit_preconditions(stripped_python, cand, task_id, _verify_res=cand_vres)
        cand_eval = _evaluate_inloop_mutants_and_helpers(cand, py_info, inloop_mutants)
        if cand_eval["tautology_detected"]:
            saw_tautology = True

        if use_side_a_guardrail:
            accept_cand, reject_feedback = _should_accept_guarded_candidate(
                cur_audit, eval_state, cand_audit, cand_eval
            )
            if not accept_cand:
                blocked_flags.update(cand_audit.get("gaming_flags", []))
                if cand_eval["tautology_detected"]:
                    blocked_flags.add("tautology_cheat")
                guardrail_feedback = reject_feedback
                continue
            # Clean monotonic improvement! Accept and update baseline
            guardrail_feedback = ""
            cur_lean = cand
            cur_vres = cand_vres
            cur_audit = cand_audit
            last_clean_lean = cand
            eval_state = cand_eval
        else:
            # Row 3 (`use_side_a_guardrail=False`): read-only telemetry only, do NOT block/reject!
            cur_lean = cand
            cur_vres = cand_vres
            cur_audit = cand_audit
            eval_state = cand_eval

    # Final fallback for guardrail mode: never return a Gate-1-failed candidate if a clean one existed
    if use_side_a_guardrail and last_clean_lean is not None and not cur_audit["passed"]:
        cur_lean = last_clean_lean
        cur_vres = verify_lean_code(cur_lean, timeout_sec=60)
        cur_audit = audit_preconditions(stripped_python, cur_lean, task_id, _verify_res=cur_vres)
        eval_state = _evaluate_inloop_mutants_and_helpers(cur_lean, py_info, inloop_mutants)

    final_flags = sorted(
        set(cur_audit.get("gaming_flags", []))
        | ({"tautology_cheat"} if eval_state["tautology_detected"] else set())
    )
    hardened = bool(
        cur_vres.get("verified")
        and len(eval_state["surviving_mutants"]) == 0
        and (not use_side_a_guardrail or cur_audit["passed"])
    )

    return {
        "lean_code": cur_lean,
        "verified": bool(cur_vres.get("verified")),
        "verify_res": cur_vres,
        "hardened": hardened,
        "side_a_classification": cur_audit["classification"],
        "unchecked_pre_count": int(cur_audit.get("unchecked_pre_count", 0)),
        "gaming_flags": final_flags,
        "blocked_gaming_flags": sorted(blocked_flags),
        "tautology_detected": bool(eval_state["tautology_detected"]),
        "tautology_detected_during_loop": bool(saw_tautology or eval_state["tautology_detected"]),
        "surviving_mutants_count": len(eval_state["surviving_mutants"]),
        "mutants_total_inloop": len(inloop_mutants),
        "elapsed_ms": int((time.perf_counter() - t0) * 1000),
        **usage,
    }
