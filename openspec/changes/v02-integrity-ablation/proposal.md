# Proposal

## Why

LeanBridge v0.1 (`main`) demonstrated that compiler-grounded multi-stage translation (`baseline` 0/10 vs. `leanbridge` 6/10 on `easyset_10.json`) eliminates `sorry` cheats and legacy API errors, but manual inspection of the passing v0.1 proofs revealed critical evaluation and specification integrity gaps:
- Generated specifications could pass `lean` compilation and `sorry`-free checks while proving only partial properties (e.g., length preservation or idempotence) instead of full Python behavioral equivalence.
- `Spec Reviewer` prompts on `main` had access to unstripped Python `check(...)` test assertions, risking oracle leakage.
- `DEFAULT_MAX_TOKENS = 1024` truncated repair outputs on harder tasks, and `lean_checker.py` did not audit `#print axioms` (`Lean.ofReduceBool` / `Lean.trustCompiler` / custom axioms).
- Without independent behavioral or anti-gaming checks, weak, vacuous, over-restrictive, or helper-tautological specifications can pass syntactic verification.

## What Changes

- Strip oracle `def check(...)` and `__main__` test blocks from Python inputs before LLM generation so models cannot copy hidden assertions.
- Raise generation token budgets (`1024` -> `4096`) to eliminate truncation confounds while keeping Lean 4.22.0 standalone `Init`-only verification.
- Add deterministic kernel axiom auditing (`#print axioms`) and independent behavioral evaluation (unit tests, differential oracle probing, and mutation testing).
- Add two-sided specification integrity auditing (precondition/domain/sensitivity checks + mutation-guided postcondition hardening with monotonic candidate ratcheting) to detect and repair weak or gamed specs without over-restricting valid inputs.
- Establish human-only manual specification analysis (`docs/V02_MANUAL_ANALYSIS.md`) and explicit AI-usage attribution (`AI_USAGE.md`).

## Capabilities

### New Capabilities
- `spec-integrity-gates`: Deterministic kernel axiom, oracle-isolation, anti-gaming specification audit, and independent behavioral evaluation gates for Lean 4.22.0 proofs.
- `human-manual-audit`: Structured human-authored specification analysis and dataset selection criteria separate from AI-generated artifacts.

### Modified Capabilities
- ``: None (no prior OpenSpec capabilities exist on `main`).

## Impact

- Affects `src/pipeline.py`, `src/lean_checker.py`, `src/llm_client.py`, and new v0.2 evaluation/auditing modules.
- Adds `AI_USAGE.md`, `docs/V02_MANUAL_ANALYSIS.md`, and OpenSpec artifacts under `openspec/`.
- Keeps `main` untouched until v0.2 specification, manual analysis, and integrity checks are reviewed and accepted.
