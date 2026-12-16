# Design

## Context

`LeanBridge` (`main` branch, v0.1) runs standalone core Lean 4.22.0 (`Init` only, no `Mathlib`/`Std`) via `src/lean_checker.py` and an OpenAI-compatible Groq client (`src/llm_client.py`) on `data/easyset_10.json`.

## Goals / Non-Goals

**Goals:**
- Remove v0.1 measurement confounds (oracle test leakage, `max_tokens=1024` truncation, missing `#print axioms` audit).
- Measure real behavioral specification quality via an isolated evaluator (unit pass, differential oracle, mutation kill rate, over-restriction detection) and two-sided anti-gaming repair gates.
- Keep human-authored analysis (`docs/V02_MANUAL_ANALYSIS.md`) and AI provenance (`AI_USAGE.md`) cleanly documented on a dedicated branch off `main`.

**Non-Goals:**
- Adding `Mathlib` or external Lean package dependencies.
- Modifying frozen `data/easyset_10.json` reference tasks or auto-filling human manual analysis questions.

## Decisions

- **Standalone Lean 4.22.0 `Init`-Only Verification**: Retain single-file `lean <tmp>.lean` execution in `lean_workspace/` for reproducibility and fast feedback, while exposing kernel axiom checks and Lean 4.22.0 `Init` tactic hygiene rules.
- **Frozen Evaluator Isolation**: Keep ground-truth unit assertions, differential oracle checks, and mutation suites separate from generator and repair prompts.
- **Controlled 5-Row Ablation & Monotonic Ratchet**: Compare `baseline`, `v0.1_4096`, `v0.1_sideA`, `v0.1_sideB`, and `v0.1_both` over identical `v0.1_4096` seeds, using a monotonic candidate ratchet so guarded refinement never overwrites a clean higher-kill candidate with a regressed one.

## Risks / Trade-offs

- **Groq API Rate Limits**: Open-weight models on Groq free tier (`200,000` TPD / `8,000` TPM) require pacing, bounded prompts, and `--resume` support for interrupted ablations.
- **Core `Init` Proof Difficulty**: Without `Mathlib`, open-weight models still hit tactic failures on `List Char` induction, `String.append`, and well-founded recursion.
