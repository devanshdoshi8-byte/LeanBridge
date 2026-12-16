"""Verification pipelines: single-shot baseline vs AlphaProof-inspired LeanBridge."""

from __future__ import annotations

import ast
import re
import time
from typing import Any

try:
    from .lean_checker import THEOREM_RE, _strip_lean_comments_and_strings, verify_lean_code
    from .llm_client import DEFAULT_MAX_TOKENS, call_llm
except ImportError:
    from lean_checker import THEOREM_RE, _strip_lean_comments_and_strings, verify_lean_code
    from llm_client import DEFAULT_MAX_TOKENS, call_llm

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
TESTS_MARKER_RE = re.compile(r"^\s*#\s*--\s*Tests\s*--.*$")
FALLBACK_SPLIT_RE = re.compile(
    r"(?m)(?:^\s*#\s*--\s*Tests\s*--.*$|^def\s+check\s*\(|^if\s+__name__\s*==)"
)

LEAN422_CORE_RULES = (
    "Core Lean 4.22.0 rules:\n"
    "- NEVER emit `import Mathlib` or `import Std...`; use standalone core Lean 4.22.0 only.\n"
    "- NEVER use the keyword `lemma` (it does not exist in core Lean 4.22.0); ALWAYS use `theorem`.\n"
    "- NEVER use `native_decide` (it introduces unverified `Lean.ofReduceBool`/`Lean.trustCompiler` axioms); use `by decide` or `by rfl` only.\n"
    "- NEVER give a name to `example` (`example : ...`, NOT `example test1 : ...`); use `theorem test1 : ...` for named declarations.\n"
    "- In Lean 4.22.0, `List.bind` and `String.filter` do not exist; prefer explicit recursive helper functions on `List Char` wrapped in `String.mk` (or `List.flatMap` for implementation, though explicit recursive `List Char` helpers are much easier to prove properties about than `List.flatMap` or `List.filter` or `String.replace`).\n"
    "- For concrete `String` or `List` equality examples, prefer `by decide` or `by rfl` (after unfolding) instead of bare `simp`.\n"
    "- For structural theorems on a recursive `List Char` helper (length, filtering, idempotence), prove a separate `theorem` over `(l : List Char)` using `induction l with | nil => simp [helper] | cons c cs ih => ...` WITHOUT unfolding `helper` before `induction`; finish arithmetic goals (`2 * ...`, `≤`) with `omega`.\n"
    "- Include at least one universally quantified `theorem` over the target function's full input type (`String`, `Int`, or `Nat`), not just 0-arg unit tests.\n"
    "- In Lean 4.22.0, `String.mk s.toList = s` (and `{ data := ... } = s`); prove `String` goals via `cases s; simp [...]` or `congrArg String.mk ...`.\n"
    "- NEVER emit isolated conditional theorems `(h : P x) → ...` without the complementary `(h : ¬ P x) → ...` theorem; prefer unconditional theorems.\n"
    "Lean 4.22.0 Init-Only Tactic Hygiene:\n"
    "- Never run `induction` on `s.data` directly; always destructure `String` first via `cases s with | mk cs =>` and induct on `cs` (keeping universally quantified hypotheses generalized before `induction`).\n"
    "- Never use `rfl` on `String.append` or `List.map`; prove string concatenation lemmas by reducing to `List.map_append` or `List.filter_append` via `simp`.\n"
    "- Never use deprecated `List.get!` or `Option.getD` indexing; express character-level specs using `List.map`, `List.filter`, or membership lemmas (`c ∈ xs`).\n"
    "- Never use `decide` on functions containing well-founded `let rec`; use structural recursion on `List` or `Nat`, or prove concrete examples with `simp` instead of `decide`."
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
    "Python source, docstring, preconditions, and edge cases.\n"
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
    "- NEVER use `native_decide`; use `by decide`, `by rfl`, `simp`, `omega`, or `induction` only.\n"
    "- Ensure at least one `theorem` is present and fully proved (use `theorem`, never `lemma`).\n"
    "- Output the complete Lean 4.22.0 file inside a single ```lean code block."
)


def _is_main_guard(test: ast.AST) -> bool:
    """Return True if AST test node represents `__name__ == '__main__'`."""
    if not isinstance(test, ast.Compare) or len(test.ops) != 1 or len(test.comparators) != 1:
        return False
    if not isinstance(test.ops[0], ast.Eq):
        return False
    left, right = test.left, test.comparators[0]
    is_name_main = (
        isinstance(left, ast.Name)
        and left.id == "__name__"
        and isinstance(right, ast.Constant)
        and right.value == "__main__"
    )
    is_main_name = (
        isinstance(right, ast.Name)
        and right.id == "__name__"
        and isinstance(left, ast.Constant)
        and left.value == "__main__"
    )
    return is_name_main or is_main_name


def strip_oracle_tests(python_source: str) -> str:
    """Strip hidden `def check(...)`, `__main__` blocks, `# -- Tests --` markers, and unused `Callable` imports."""
    if not python_source or not python_source.strip():
        return ""

    try:
        tree = ast.parse(python_source)
    except SyntaxError:
        m = FALLBACK_SPLIT_RE.search(python_source)
        truncated = python_source[: m.start()] if m else python_source
        stripped = truncated.strip()
        return f"{stripped}\n" if stripped else ""

    remove_ranges: list[tuple[int, int]] = []
    callable_imports: list[ast.ImportFrom] = []
    kept_nodes: list[ast.AST] = []

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name == "check":
            start_line = min([node.lineno] + [d.lineno for d in node.decorator_list])
            end_line = getattr(node, "end_lineno", node.lineno) or node.lineno
            remove_ranges.append((start_line, end_line))
        elif isinstance(node, ast.If) and _is_main_guard(node.test):
            end_line = getattr(node, "end_lineno", node.lineno) or node.lineno
            remove_ranges.append((node.lineno, end_line))
        elif (
            isinstance(node, ast.ImportFrom)
            and node.module == "typing"
            and len(node.names) == 1
            and node.names[0].name == "Callable"
            and node.names[0].asname is None
        ):
            callable_imports.append(node)
        else:
            kept_nodes.append(node)

    callable_used = any(
        isinstance(sub, ast.Name) and sub.id == "Callable"
        for node in kept_nodes
        for sub in ast.walk(node)
    )
    if not callable_used:
        for imp in callable_imports:
            end_line = getattr(imp, "end_lineno", imp.lineno) or imp.lineno
            remove_ranges.append((imp.lineno, end_line))

    remove_lines: set[int] = set()
    for start_line, end_line in remove_ranges:
        for ln in range(start_line, end_line + 1):
            remove_lines.add(ln)

    lines = python_source.splitlines()
    kept_lines: list[str] = []
    for idx, line in enumerate(lines, start=1):
        if idx in remove_lines:
            continue
        if TESTS_MARKER_RE.match(line):
            continue
        kept_lines.append(line)

    stripped = "\n".join(kept_lines).strip()
    if not stripped:
        return ""

    # Verify AST integrity of stripped source.
    try:
        re_parsed = ast.parse(stripped)
        has_non_check_fn = any(
            isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "check"
            for n in re_parsed.body
        )
        if "def check(" in stripped or "__main__" in stripped or not has_non_check_fn:
            raise ValueError("Post-strip verification failed")
    except Exception:
        m = FALLBACK_SPLIT_RE.search(python_source)
        truncated = python_source[: m.start()] if m else python_source
        stripped = truncated.strip()

    return f"{stripped}\n" if stripped else ""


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


def _new_usage_tracker() -> dict[str, Any]:
    """Create a token and LLM call counter."""
    return {
        "prompt_tokens": 0,
        "completion_tokens": 0,
        "total_tokens": 0,
        "tokens_complete": True,
        "llm_calls": 0,
    }


def _record_usage(tracker: dict[str, Any], resp: dict[str, Any]) -> None:
    """Accumulate token usage and call count from a single call_llm response."""
    tracker["llm_calls"] += 1
    usage = resp.get("usage") or {}
    for key in ("prompt_tokens", "completion_tokens", "total_tokens"):
        val = usage.get(key)
        if val is None:
            tracker["tokens_complete"] = False
        else:
            tracker[key] += int(val)


def _build_result(
    task_id: str,
    mode: str,
    check_res: dict[str, Any],
    retries_used: int,
    total_elapsed_ms: int,
    first_error: str,
    lean_code: str,
    usage_stats: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Assemble standardized per-task benchmark metrics."""
    usage = usage_stats or _new_usage_tracker()
    return {
        "task_id": task_id,
        "mode": mode,
        "verified": check_res["verified"],
        "compiled": check_res["compiled"],
        "sorry_free": check_res["sorry_free"],
        "axiom_free": check_res.get("axiom_free", True),
        "has_theorem": check_res["has_theorem"],
        "failure_category": check_res["failure_category"],
        "retries_used": retries_used,
        "elapsed_ms": total_elapsed_ms,
        "prompt_tokens": usage["prompt_tokens"],
        "completion_tokens": usage["completion_tokens"],
        "total_tokens": usage["total_tokens"],
        "tokens_complete": usage["tokens_complete"],
        "llm_calls": usage["llm_calls"],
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
    if not check_res.get("axiom_free", True):
        reasons.append(
            "Policy violation: file uses forbidden axioms (e.g. custom `axiom`, `native_decide`/`Lean.ofReduceBool`, or `sorryAx`). "
            "Remove custom `axiom` declarations and replace `native_decide` with `by decide` or `by rfl`."
        )
    if not check_res["has_theorem"]:
        reasons.append("Policy violation: file must contain at least one `theorem` or `lemma` declaration.")
    if check_res["error_message"]:
        reasons.append(check_res["error_message"])
    return "\n".join(reasons).strip()


def run_baseline(task: dict[str, Any], max_tokens: int | None = None) -> dict[str, Any]:
    """Mode A: Single-shot LLM translation + single lean_checker verification."""
    start = time.perf_counter()
    task_id = str(task.get("task_id", "unknown_task"))
    python_source = strip_oracle_tests(str(task.get("python_source", "")))
    effective_max_tokens = DEFAULT_MAX_TOKENS if max_tokens is None else max_tokens
    usage = _new_usage_tracker()

    user_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Python source:\n```python\n{python_source}\n```\n\n"
        "Produce a complete, sorry-free core Lean 4.22.0 file with implementation and theorem(s)."
    )
    llm_resp = call_llm(
        BASELINE_SYSTEM_PROMPT,
        user_prompt,
        temperature=0.2,
        max_tokens=effective_max_tokens,
    )
    _record_usage(usage, llm_resp)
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
        usage_stats=usage,
    )


def run_leanbridge(
    task: dict[str, Any],
    max_retries: int = 3,
    max_tokens: int | None = None,
) -> dict[str, Any]:
    """Mode B: Translator -> Spec Reviewer -> Prover with compiler-feedback loop."""
    start = time.perf_counter()
    task_id = str(task.get("task_id", "unknown_task"))
    python_source = strip_oracle_tests(str(task.get("python_source", "")))
    effective_max_tokens = DEFAULT_MAX_TOKENS if max_tokens is None else max_tokens
    usage = _new_usage_tracker()

    translator_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Python source:\n```python\n{python_source}\n```\n\n"
        "Draft the core Lean 4.22.0 implementation and formal theorem specification(s)."
    )
    draft_resp = call_llm(
        TRANSLATOR_SYSTEM_PROMPT,
        translator_prompt,
        temperature=0.2,
        max_tokens=effective_max_tokens,
    )
    _record_usage(usage, draft_resp)
    draft_lean = extract_lean_code(draft_resp["text"])

    reviewer_prompt = (
        f"Task ID: {task_id}\n\n"
        f"Original Python source:\n```python\n{python_source}\n```\n\n"
        f"Draft Lean 4.22.0 specification:\n```lean\n{draft_lean}\n```\n\n"
        "Review and output the corrected core Lean 4.22.0 implementation and theorem statement(s)."
    )
    reviewed_resp = call_llm(
        SPEC_REVIEWER_SYSTEM_PROMPT,
        reviewer_prompt,
        temperature=0.1,
        max_tokens=effective_max_tokens,
    )
    _record_usage(usage, reviewed_resp)
    reviewed_lean = _sanitize_leanbridge_code(extract_lean_code(reviewed_resp["text"]) or draft_lean)

    # Lock the contract before proving so Stage 3 cannot compile by dropping theorems.
    if not _has_theorem_declaration(reviewed_lean):
        lock_prompt = (
            f"{reviewer_prompt}\n\n"
            "REJECTED: Your previous specification had no `theorem` declaration. "
            "You MUST include at least one `theorem` declaration (never `lemma`)."
        )
        lock_resp = call_llm(
            SPEC_REVIEWER_SYSTEM_PROMPT,
            lock_prompt,
            temperature=0.1,
            max_tokens=effective_max_tokens,
        )
        _record_usage(usage, lock_resp)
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
    prover_resp = call_llm(
        PROVER_SYSTEM_PROMPT,
        prover_prompt,
        temperature=0.2,
        max_tokens=effective_max_tokens,
    )
    _record_usage(usage, prover_resp)
    lean_code = _sanitize_leanbridge_code(extract_lean_code(prover_resp["text"]) or reviewed_lean)
    check_res = verify_lean_code(lean_code)

    first_error = check_res["error_message"]
    retries_used = 0

    while not check_res["verified"] and retries_used < max_retries:
        retries_used += 1
        failure_category = check_res["failure_category"]
        feedback = _format_failure_feedback(check_res)
        if len(feedback) > 2500:
            feedback = f"{feedback[:1800]}\n...[truncated]...\n{feedback[-500:]}"
        cheat_notice = ""
        if failure_category in ("SPEC_DELETION_CHEAT", "SORRY_CHEAT", "AXIOM_CHEAT"):
            cheat_notice = (
                "CHEAT REJECTED: Do NOT delete the theorem, use sorry, or rely on custom axioms/`native_decide`. "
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
            "always use `theorem` and never `lemma`, NEVER use `native_decide`, never name `example`, "
            "no `List.bind`/`String.filter`—prefer explicit recursive `List Char` helpers over `List.flatMap`/`List.filter`, "
            "destructure `String` with `cases s with | mk cs =>` before `induction cs`, never use `rfl` on `String.append`/`List.map` "
            "(use `simp` with `List.map_append`/`List.filter_append`), never use `List.get!`/`Option.getD`, "
            "never use `decide` on well-founded `let rec` (use structural recursion on `List`/`Nat` or `simp`), "
            "and prove helper `theorem`s over `(l : List Char)` via `induction l` without unfolding the helper before `induction`). "
            "Output the complete, sorry-free core Lean 4.22.0 file."
        )
        repair_resp = call_llm(
            PROVER_SYSTEM_PROMPT,
            repair_prompt,
            temperature=0.2,
            max_tokens=effective_max_tokens,
        )
        _record_usage(usage, repair_resp)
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
        usage_stats=usage,
    )


def run_task(task: dict[str, Any], mode: str, max_tokens: int | None = None) -> dict[str, Any]:
    """Dispatch a VeriBench task to the requested verification mode."""
    if mode == "baseline":
        return run_baseline(task, max_tokens=max_tokens)
    if mode == "leanbridge":
        return run_leanbridge(task, max_tokens=max_tokens)
    raise ValueError(f"Unsupported mode: {mode}")
