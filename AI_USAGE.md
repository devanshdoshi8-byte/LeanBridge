# AI Usage & Verification Attribution (`LeanBridge`)

This document records the exact AI tooling, open-weight LLM configurations, Lean 4.22.0 compiler setup, and human-vs-AI responsibility split used in `LeanBridge`.

---

## 1. AI Coding IDE & Orchestration Harness

- **IDE**: Google Antigravity IDE (`Antigravity`)
- **AI Assistant**: Gemini assistant inside Antigravity IDE
- **Local Governance & Skills**:
  - Workspace engineering rules: `.agents/rules/agent-rules.md` (present on experimental branches)
  - Workspace agent skills: `.agents/skills/` (loaded by Antigravity for Lean 4.22.0 core constraints, GroqCloud reasoning-model settings, and research loop discipline)

---

## 2. LLM Models, Providers, and Verified Configs

All pipeline LLM calls run through the OpenAI-compatible wrapper in `src/llm_client.py` (`openai` Python client, configured via `.env` from `.env.example`):

- **API Endpoint / Provider**: GroqCloud OpenAI-compatible API (`LLM_BASE_URL=https://api.groq.com/openai/v1` in `.env.example`)
- **Models**:
  - **`openai/gpt-oss-20b`**: Used for the 10-task `v0.1` benchmark documented in `README.md` (`results/benchmark_20261212_191509.csv`) and initial v0.2 probing (`results/ablation_20261213_130748.csv` on experimental branch).
  - **`openai/gpt-oss-120b`**: Used in `v0.2` experimental integrity ablation runs (`results/ablation_20261213_131833.csv` on `exp/v02-integrity-ablation`).
  - **`.env.example` template default**: `LLM_MODEL=llama-3.3-70b-versatile` (placeholder template; live benchmarks above used `openai/gpt-oss-*`).
- **Parameters & Client Settings (`src/llm_client.py` & `src/pipeline.py`)**:
  - **Temperatures**:
    - `0.2`: `run_baseline`, Stage 1 Translator (`TRANSLATOR_SYSTEM_PROMPT`), Stage 3 Prover (`PROVER_SYSTEM_PROMPT`), and Stage 3 repair retries (`max_retries=3` in `v0.1` `run_leanbridge`)
    - `0.1`: Stage 2 Spec Reviewer (`SPEC_REVIEWER_SYSTEM_PROMPT`, including theorem-lock check)
  - **`max_tokens`**:
    - `DEFAULT_MAX_TOKENS = 1024` in `v0.1` (`main` branch `src/llm_client.py`)
    - Increased to `4096` in `v0.2` experimental runs (`exp/v02-integrity-ablation`) to eliminate repair-loop truncation
  - **Reasoning budget guard**: `reasoning_effort="low"` is automatically added whenever `"gpt-oss"` appears in `model.lower()` (`src/llm_client.py`) so reasoning tokens do not exhaust completion tokens before emitting Lean code.
  - **Pacing & timeouts**: `PACING_DELAY_SECONDS = 2.0`, `MAX_RATE_LIMIT_RETRIES = 6`, `REQUEST_TIMEOUT_SECONDS = 60.0`, with fail-fast patterns (`"request too large"`, `"exceed the enforced limit"`).

---

## 3. Lean 4.22.0 Init-Only Compiler Verification Setup

- **Compiler**: `Lean (version 4.22.0, x86_64-w64-windows-gnu, commit ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05, Release)` installed via `elan` (`leanprover/lean4:v4.22.0`), resolved by `_resolve_lean_binary()` in `src/lean_checker.py` (`PATH` or `~/.elan/bin/lean.exe`).
- **Init-Only Core Environment**: Standalone `lean <tmp_file.lean>` execution in `lean_workspace/` (`timeout_sec=30`) with zero external libraries—`import Mathlib` and `import Std` are explicitly disallowed and classified as `HALLUCINATED_IMPORT`.
- **Deterministic Gates (`src/lean_checker.py`)**:
  - Real `lean` exit code `0` with zero errors (`compiled`).
  - Comment- and string-stripped regex checks enforcing at least one `theorem`/`lemma` declaration (`has_theorem`) and zero `sorry`/`admit` placeholders (`sorry_free`).
  - Machine-detected `failure_category` classification (`PASSED`, `SPEC_DELETION_CHEAT`, `SORRY_CHEAT`, `HALLUCINATED_IMPORT`, `LEGACY_LEAN_API`, `TACTIC_FAILURE`, `SYNTAX_OR_TYPE_ERROR`).
- **Offline Verification**: `src/test_checker.py` (verifies `valid_proof`, `sorry_proof`, `buggy_proof` against `lean` 4.22.0) and `lean_workspace/hello.lean`.

---

## 4. Division of Work & GitHub Issue Attribution

- **What AI Assists With**:
  - Drafting and refactoring Python pipeline, benchmark runner, and test-harness scaffolding (`src/`).
  - Generating candidate Lean 4.22.0 translations, specifications, and proof repairs during automated pipeline runs (`src/pipeline.py`).
  - Preparing documentation templates and structured Markdown/LaTeX tables from logged CSV outputs.
- **What Devansh Independently Reviews, Inspects, and Tests**:
  - Benchmark scope and task selection criteria (`data/easyset_10.json`, documented manually in `docs/V02_MANUAL_ANALYSIS.md`).
  - Manual line-by-line behavioral and specification audits of generated Lean 4 proofs (e.g., `docs/V02_MANUAL_ANALYSIS.md` and the manual v0.1 proof audit in `README.md`).
  - Reviewing all `src/` changes, running offline Lean 4.22.0 verification suites (`src/test_checker.py`), inspecting logged CSV results under `results/`, and approving all git branches, commits, and merges.
- **GitHub Issue-Based AI vs. Human Attribution**:
  - Each GitHub issue and PR should explicitly record attribution (e.g., via issue labels or a short `Attribution:` line in the issue/PR description) distinguishing **Human-authored** work (task selection, manual spec/proof audits, design reviews, acceptance criteria) from **AI-assisted** code/scaffolding (with the exact model/harness and human review checks noted) and **Pipeline-generated** benchmark artifacts under `results/`.
