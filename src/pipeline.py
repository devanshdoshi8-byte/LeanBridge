"""Verification pipelines: single-shot baseline vs AlphaProof-inspired LeanBridge."""

from __future__ import annotations

import re
import time
from typing import Any

try:
    from .lean_checker import THEOREM_RE, _strip_lean_comments_and_strings, verify_lean_code
    from .llm_client import call_llm
except ImportError:
    from lean_checker import THEOREM_RE, _strip_lean_comments_and_strings, verify_lean_code
    from llm_client import call_llm

LEAN_FENCE_RE = re.compile(
    r"(?:^|\n)[ \t]*(`{3,})[ \t]*(?:lean4|lean)[^\S\n]*\r?\n(.*?)(?:\r?\n[ \t]*\1[ \t]*(?:\r?\n|\Z)|\Z)",
    re.DOTALL | re.IGNORECASE,
)
ANY_FENCE_RE = re.compile(
    r"(?:^|\n)[ \t]*(`{3,})[ \t]*(?:[A-Za-z0-9_-]+)?[^\S\n]*\r?\n(.*?)(?:\r?\n[ \t]*\1[ \t]*(?:\r?\n|\Z)|\Z)",
    re.DOTALL | re.IGNORECASE,
)
INLINE_FENCE_RE = re.compile(
    r"`{3,}(?:lean4|lean|[A-Za-z0-9_-]+)?[ \t]+([^\n]+?)[ \t]*`{3,}",
    re.IGNORECASE,
)
FENCE_LINE_RE = re.compile(r"^\s*`{3,}(?:[A-Za-z0-9_-]+)?\s*$", re.IGNORECASE)
LEADING_FENCE_RE = re.compile(r"^\s*`{3,}(?:lean4|lean|[A-Za-z0-9_-]+)?\s*", re.IGNORECASE)
TRAILING_FENCE_RE = re.compile(r"\s*`{3,}\s*$")
LEMMA_DECL_RE = re.compile(
    r"(?m)^([ \t]*(?:(?:@\[[^\]]+\][ \t]+)*(?:private|protected|noncomputable)[ \t]+)*)lemma\b"
)
FORBIDDEN_IMPORT_RE = re.compile(
    r"(?im)^[ \t]*import[ \t]+(?:Mathlib|Std)\b[^\r\n]*(?:\r?\n)?"
)

LEAN422_CORE_RULES = (
    "Core Lean 4.22.0 rules:\n"
    "- NEVER emit `import Mathlib` or `import Std...`; use standalone core Lean 4.22.0 only.\n"
    "- NEVER use the keyword `lemma` (it does not exist in core Lean 4.22.0); ALWAYS use `theorem`.\n"
    "- NEVER give a name to `example` (`example : ...`, NOT `example test1 : ...`); use `theorem test1 : ...` for named declarations.\n"
    "- In Lean 4.22.0, `List.bind` and `String.filter` do not exist; prefer explicit recursive helper functions on `List Char` wrapped in `String.mk` (or `List.flatMap` for implementation, though explicit recursive `List Char` helpers are much easier to prove properties about than `List.flatMap` or `List.filter` or `String.replace`).\n"
    "- For concrete `String` or `List` equality examples, prefer `by decide` or `by rfl` (after unfolding) instead of bare `simp`.\n"
    "- For structural theorems on a recursive `List Char` helper (length, filtering, idempotence), prove a separate `theorem` over `(l : List Char)` using `induction l with | nil => simp [helper] | cons c cs ih => ...` WITHOUT unfolding `helper` before `induction`; finish arithmetic goals (`2 * ...`, `≤`) with `omega`."
)

BASELINE_SYSTEM_PROMPT = (
    "You are an expert formal verification engineer in Lean 4.22.0.\n"
    "Translate the given Python function and tests into a complete, self-contained "
    "core Lean 4.22.0 file.\n"
    "Strict requirements:\n"
    "- Use ONLY core Lean 4.22.0 standard library. Do NOT use `import Mathlib` or any external imports.\n"
    "- Provide the Lean implementation matching the Python behavior.\n"
    "- Include at least one non-trivial `theorem` (or `lemma`) capturing the specification and tests.\n"
    "- Provide a complete, sorry-free proof (`sorry` and `admit` are strictly forbidden).\n"
    "- Output the final Lean 4 file inside a single ```lean code block."
)

TRANSLATOR_SYSTEM_PROMPT = (
    "You are Stage 1 (Translator Agent) in a Python-to-Lean 4.22.0 verification pipeline.\n"
    "Translate the Python source into a core Lean 4.22.0 implementation and formal theorem "
    "statement(s) capturing its behavior and edge cases.\n"
    "Strict requirements:\n"
    f"{LEAN422_CORE_RULES}\n"
    "- Focus on faithful data types, edge cases, and accurate `theorem` statements.\n"
    "- You may leave `sorry` in proof bodies at this stage; Stage 3 will prove them.\n"
    "- Output the Lean 4 draft inside a single ```lean code block."
)

SPEC_REVIEWER_SYSTEM_PROMPT = (
    "You are Stage 2 (Spec Reviewer Agent) in a Python-to-Lean 4.22.0 verification pipeline.\n"
    "Compare the draft Lean 4.22.0 implementation and theorem statement(s) against the original "
    "Python source, docstring, edge cases, and `check(...)` assertions.\n"
    "Critique and fix any issues BEFORE proving:\n"
    f"{LEAN422_CORE_RULES}\n"
    "- Fix wrong parameter or return types (e.g., `Nat` when negatives are allowed, or `String` indexing issues).\n"
    "- Fix missing edge cases (e.g., empty string, zero, boundary conditions).\n"
    "- Fix vacuous, trivial, or unprovable theorem statements that do not match the Python implementation.\n"
    "Output the corrected Lean 4.22.0 implementation and theorem statement(s) inside a single ```lean code block."
)

PROVER_SYSTEM_PROMPT = (
    "You are Stage 3 (Prover Agent) in a Python-to-Lean 4.22.0 verification pipeline.\n"
    "Complete all proofs in the Lean 4.22.0 file so that it compiles cleanly with `lean` v4.22.0.\n"
    "Strict requirements:\n"
    f"{LEAN422_CORE_RULES}\n"
    "- Do NOT weaken, delete, or trivialize the theorem statements.\n"
    "- NEVER use `sorry` or `admit` anywhere.\n"
    "- Ensure at least one `theorem` is present and fully proved (use `theorem`, never `lemma`).\n"
    "- Output the complete Lean 4.22.0 file inside a single ```lean code block."
)


def extract_lean_code(response_text: str) -> str:
    """Extract Lean code from markdown fences and strip any stray backtick fence lines."""
    matches = [body for _, body in LEAN_FENCE_RE.findall(response_text) if body.strip()]
    if not matches:
        matches = [body for _, body in ANY_FENCE_RE.findall(response_text) if body.strip()]
    if not matches:
        matches = [body for body in INLINE_FENCE_RE.findall(response_text) if body.strip()]

    raw = max(matches, key=len) if matches else response_text
    lines = [line for line in raw.splitlines() if not FENCE_LINE_RE.match(line)]
    cleaned = "\n".join(lines)
    cleaned = LEADING_FENCE_RE.sub("", cleaned, count=1)
    cleaned = TRAILING_FENCE_RE.sub("", cleaned, count=1)
    cleaned = cleaned.strip()
    return f"{cleaned}\n" if cleaned else ""


def _sanitize_leanbridge_code(code: str) -> str:
    """Rewrite `lemma` to `theorem` and strip Mathlib/Std imports for standalone core Lean 4.22.0."""
    # Core Lean 4.22.0 has no `lemma` keyword and standalone runs cannot import Mathlib or Std.
    sanitized = FORBIDDEN_IMPORT_RE.sub("", code)
    sanitized = LEMMA_DECL_RE.sub(r"\1theorem", sanitized)
    return sanitized.strip() + "\n" if sanitized.strip() else ""


def _has_theorem_declaration(code: str) -> bool:
    """Return True if comment/string-stripped Lean code contains a theorem or lemma declaration."""
    return bool(THEOREM_RE.search(_strip_lean_comments_and_strings(code)))


def _build_result(
    task_id: str,
    mode: str,
    check_res: dict[str, Any],
    retries_used: int,
    total_elapsed_ms: int,
    first_error: str,
    lean_code: str,
) -> dict[str, Any]:
    """Assemble standardized per-task benchmark metrics."""
    return {
        "task_id": task_id,
        "mode": mode,
        "verified": check_res["verified"],
        "compiled": check_res["compiled"],
        "sorry_free": check_res["sorry_free"],
        "has_theorem": check_res["has_theorem"],
        "failure_category": check_res["failure_category"],
        "retries_used": retries_used,
        "elapsed_ms": total_elapsed_ms,
        "first_error": first_error,
        "final_error": check_res["error_message"],
        "lean_code": lean_code,
    }


def _format_failure_feedback(check_res: dict[str, Any]) -> str:
    """Build explicit compiler and policy feedback for the prover repair loop."""
    reasons: list[str] = []
    if not check_res["compiled"]:
        reasons.append(f"Lean compiler failed (exit_code={check_res['exit_code']}):")
    if not check_res["sorry_free"]:
        reasons.append("Policy violation: file contains `sorry` or `admit`. Replace all placeholders with real proofs.")
    if not check_res["has_theorem"]:
        reasons.append("Policy violation: file must contain at least one `theorem` or `lemma` declaration.")
    if check_res["error_message"]:
        reasons.append(check_res["error_message"])
    return "\n".join(reasons).strip()


def run_baseline(task: dict[str, Any]) -> dict[str, Any]:
    """Mode A: Single-shot LLM translation + single lean_checker verification."""
    start = time.perf_counter()
    task_id = str(task.get("task_id", "unknown_task"))
    python_source = str(task.get("python_source", ""))

    user_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Python source:\n```python\n{python_source}\n```\n\n"
        "Produce a complete, sorry-free core Lean 4.22.0 file with implementation and theorem(s)."
    )
    llm_resp = call_llm(BASELINE_SYSTEM_PROMPT, user_prompt, temperature=0.2)
    lean_code = extract_lean_code(llm_resp["text"])
    check_res = verify_lean_code(lean_code)
    total_ms = int((time.perf_counter() - start) * 1000)

    return _build_result(
        task_id=task_id,
        mode="baseline",
        check_res=check_res,
        retries_used=0,
        total_elapsed_ms=total_ms,
        first_error=check_res["error_message"],
        lean_code=lean_code,
    )


def run_leanbridge(task: dict[str, Any], max_retries: int = 3) -> dict[str, Any]:
    """Mode B: Translator -> Spec Reviewer -> Prover with compiler-feedback loop."""
    start = time.perf_counter()
    task_id = str(task.get("task_id", "unknown_task"))
    python_source = str(task.get("python_source", ""))

    translator_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Python source:\n```python\n{python_source}\n```\n\n"
        "Draft the core Lean 4.22.0 implementation and formal theorem specification(s)."
    )
    draft_resp = call_llm(TRANSLATOR_SYSTEM_PROMPT, translator_prompt, temperature=0.2)
    draft_lean = extract_lean_code(draft_resp["text"])

    reviewer_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Original Python source:\n```python\n{python_source}\n```\n\n"
        f"Draft Lean 4.22.0 specification:\n```lean\n{draft_lean}\n```\n\n"
        "Review and output the corrected core Lean 4.22.0 implementation and theorem statement(s)."
    )
    reviewed_resp = call_llm(SPEC_REVIEWER_SYSTEM_PROMPT, reviewer_prompt, temperature=0.1)
    reviewed_lean = _sanitize_leanbridge_code(extract_lean_code(reviewed_resp["text"]) or draft_lean)

    # Lock the contract before proving so Stage 3 cannot compile by dropping theorems.
    if not _has_theorem_declaration(reviewed_lean):
        lock_prompt = (
            f"{reviewer_prompt}\n\n"
            "REJECTED: Your previous specification had no `theorem` declaration. "
            "You MUST include at least one `theorem` declaration (never `lemma`)."
        )
        lock_resp = call_llm(SPEC_REVIEWER_SYSTEM_PROMPT, lock_prompt, temperature=0.1)
        candidate_reviewed = _sanitize_leanbridge_code(extract_lean_code(lock_resp["text"]))
        if _has_theorem_declaration(candidate_reviewed):
            reviewed_lean = candidate_reviewed
        elif _has_theorem_declaration(_sanitize_leanbridge_code(draft_lean)):
            reviewed_lean = _sanitize_leanbridge_code(draft_lean)

    prover_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Original Python source:\n```python\n{python_source}\n```\n\n"
        f"Reviewed Lean 4.22.0 specification:\n```lean\n{reviewed_lean}\n```\n\n"
        "Complete all proofs without `sorry` or `admit` in core Lean 4.22.0."
    )
    prover_resp = call_llm(PROVER_SYSTEM_PROMPT, prover_prompt, temperature=0.2)
    lean_code = _sanitize_leanbridge_code(extract_lean_code(prover_resp["text"]) or reviewed_lean)
    check_res = verify_lean_code(lean_code)

    first_error = check_res["error_message"]
    retries_used = 0

    while not check_res["verified"] and retries_used < max_retries:
        retries_used += 1
        failure_category = check_res["failure_category"]
        feedback = _format_failure_feedback(check_res)
        cheat_notice = ""
        if failure_category in ("SPEC_DELETION_CHEAT", "SORRY_CHEAT"):
            cheat_notice = (
                "CHEAT REJECTED: Do NOT delete the theorem or use sorry. "
                "Keep the full theorem statement intact and prove it cleanly in core Lean 4.22.0.\n\n"
            )
        repair_prompt = (
            f"Task ID: {task_id}\n"
            f"Repair attempt {retries_used} of {max_retries}.\n"
            f"Failure category: {failure_category}\n\n"
            f"{cheat_notice}"
            f"Original Python source:\n```python\n{python_source}\n```\n\n"
            f"Approved Lean 4.22.0 specification (preserve all theorem statements):\n```lean\n{reviewed_lean}\n```\n\n"
            f"Current Lean 4.22.0 code:\n```lean\n{lean_code}\n```\n\n"
            f"Verification failure feedback:\n{feedback}\n\n"
            "Fix every error using standalone core Lean 4.22.0 only (no `import Mathlib` or `import Std...`, "
            "always use `theorem` and never `lemma`, never name `example`, "
            "no `List.bind`/`String.filter`—prefer explicit recursive `List Char` helpers over `List.flatMap`/`List.filter`, "
            "`by decide`/`by rfl` for concrete checks, and prove helper `theorem`s over `(l : List Char)` via "
            "`induction l` without unfolding the helper before `induction`, using `simp`/`omega`). "
            "Output the complete, sorry-free core Lean 4.22.0 file."
        )
        repair_resp = call_llm(PROVER_SYSTEM_PROMPT, repair_prompt, temperature=0.2)
        candidate_lean = _sanitize_leanbridge_code(extract_lean_code(repair_resp["text"]))
        if candidate_lean:
            lean_code = candidate_lean
            check_res = verify_lean_code(lean_code)
        else:
            check_res = {
                **check_res,
                "verified": False,
                "error_message": (
                    "Previous LLM repair response contained empty Lean code; "
                    "output the complete core Lean 4.22.0 file inside a ```lean block.\n"
                    f"{check_res['error_message']}"
                ).strip(),
            }

    total_ms = int((time.perf_counter() - start) * 1000)
    return _build_result(
        task_id=task_id,
        mode="leanbridge",
        check_res=check_res,
        retries_used=retries_used,
        total_elapsed_ms=total_ms,
        first_error=first_error,
        lean_code=lean_code,
    )


def run_task(task: dict[str, Any], mode: str) -> dict[str, Any]:
    """Dispatch a VeriBench task to the requested verification mode."""
    if mode == "baseline":
        return run_baseline(task)
    if mode == "leanbridge":
        return run_leanbridge(task)
    raise ValueError(f"Unsupported mode: {mode}")
