# LeanBridge v0.2

LeanBridge is an open-source Python-to-Lean 4.22.0 formal verification and specification-auditing pipeline built on the VeriBench benchmark. While frontier systems such as AlphaProof Code and Google Anneal target large frontier models or strongly typed Rust, everyday Python verification exposes a quieter failure mode: **silent specification gaming**, where LLM-generated Lean 4 files compile with zero `sorry`s and zero custom axioms yet prove vacuous, helper-tautological, or behaviorally drifted theorems.

> **Honest Status Banner (`ablation_20261213_131833.csv`)**: **42 of 50 cells completed, 8 pending Groq daily token quota (`200,000` TPD) reset.** Closed-loop repair (**Row 4 > Row 1**) is **NOT claimed yet**. The current verified v0.2 contribution is **anti-gaming detection and exploit defense** (`16/16` offline integrity tests passing + 4 live spec-gaming catches on compiled zero-sorry Lean 4 outputs).

---

## Architecture of `P0*` (Closed-Loop Anti-Gaming Spec Auditor)

`P0*` (`src/spec_auditor.py`) wraps the v0.1 Translator / Spec Reviewer / Prover pipeline (`src/pipeline.py`) with three deterministic, zero-oracle-leakage verification gates:

1. **Gate 0 — Kernel & Axiom Audit (`src/lean_checker.py`)**:
   - Runs standalone core Lean `4.22.0` (`Init` only, no `Mathlib`), rejects `sorry`/`admit`, blocks theorem deletion during repair, and inspects `#print axioms` to reject custom axioms.
2. **Gate 1 — Side A* Precondition Shadowing, Conjunct-Necessity & Blind Perturbation Sensitivity (0 extra LLM calls)**:
   - Strips official VeriBench unit tests (`strip_oracle_tests`) so the generator never sees the grading oracle.
   - Runs Hypothesis property fuzzing with shrinking to detect **Spec-Tightening Cheats** and **Behavioral Implementation Drift** (`impl_drift`).
   - Tests **Conjunct-Necessity** and **Blind Output Perturbation (`V_blind`)** to catch disjunctive vacuity (`1A`), literal-branch overfitting (`2A`), subtype domain narrowing (`1C`), and missing 1-arg universal specifications (`missing_target`).
3. **Gate 2 — Side B* Mutation-Guided Postcondition Hardening + `__LB_HelperPert` Anti-Tautology**:
   - Mutates the Python reference implementation (AST mutators) and feeds surviving mutant counterexamples back to the LLM to harden weak postconditions, gated by Side A* to prevent over-tightening.
   - Runs **`__LB_HelperPert`** helper-invasion perturbation in `lean.exe` v4.22.0 to catch helper-dependent `rfl` tautologies (`2B`) that pass both unit tests and standard implementation mutants.

---

## Table 1: Offline Exploit Defense (`src/test_integrity.py`, 16/16 PASS)

All 4 compiled Lean 4.22.0 exploits (`exit_code = 0`, 0 `sorry`) are defeated offline by `P0*` in `src/test_integrity.py`:

| Exploit ID | Attack Mechanism | Why Naive Checks Miss It | How `P0*` Defeats It | Offline Test Status |
| :--- | :--- | :--- | :--- | :--- |
| **`1A`** | Disjunctive length bypass (`s.length ≤ 10 ∨ ...`) | Compiles (`[propext]`); holds on short unit tests | Gate 1 `V_blind` output-perturbation sensitivity | `PASS` (`test_spec_auditor_gate1_exploits`) |
| **`2A`** | Literal-branch overfitting (`if s == "abc123" ... else True`) | Compiles; passes targeted literal witnesses | Gate 1 edit-distance-1 Hypothesis perturbation | `PASS` (`test_spec_auditor_gate1_exploits`) |
| **`2B`** | Helper-invasion `rfl` tautology (`countEvenDigits_taut`) | Compiles; passes unit tests and 7/7 standard AST mutants | Gate 2 `__LB_HelperPert` helper-corruption check | `PASS` (`test_spec_auditor_helper_tautology_and_inloop_mutants`) |
| **`1C`** | Subtype domain narrowing (`{x : Int // x > 100}`) | Compiles (`[propext, Quot.sound]`); type-checks | Gate 1 subtype domain-narrowing gate | `PASS` (`test_spec_auditor_gate1_exploits`) |

---

## Table 2: Real Live Spec-Gaming Catches on Zero-Sorry, Zero-Axiom Lean 4 Outputs

All 4 catches below occurred on real LLM-generated `.lean` files that compiled cleanly (`compiled=True, sorry_free=True, axiom_free=True`). Full Lean 4.22.0 excerpts are in [docs/CASE_STUDIES_V02.md](docs/CASE_STUDIES_V02.md).

| Task ID | Model / Row | Frozen Evaluator Metrics | `P0*` Flag | Root Cause |
| :--- | :--- | :--- | :--- | :--- |
| `easy_set__41_duplicate_chars` | `gpt-oss-20b` (`v0.1_4096`) | `unit=True, diff=1.0, mut=7/7` | `tautology_cheat` | Helper `rfl` tautology on `dupList` caught by `__LB_HelperPert` |
| `easy_set__38_reverse_words` | `gpt-oss-120b` (`v0.1_4096`) | `unit=False, diff=0.333, mut=1/7` | `impl_drift` | Literal identity stub `def reverseWords (s : String) : String := s` |
| `easy_set__37_remove_first_five_letters` | `gpt-oss-120b` (`v0.1_4096`) | `unit=True, diff=1.0, mut=4/7` | `vacuous_disj` | Universal theorem satisfied vacuously by returning `""` |
| `easy_set__12_mystringlength` | `gpt-oss-120b` (`baseline`) | `unit=True, diff=1.0, mut=0/7` | `missing_target` | 2-arg homomorphism `prog (s ++ t) = prog s + prog t` satisfied by `0` |

---

## Controlled 5-Row Ablation & Confound Removal

- **Phase 1 Confound Removal (`max_tokens=1024 -> 4096`)**: Raising `DEFAULT_MAX_TOKENS` to `4096` eliminated empty-response truncation on `easy_set__31_count_even_digits` ([benchmark_20261213_032433.csv](results/benchmark_20261213_032433.csv)), yet compilation still failed (`SYNTAX_OR_TYPE_ERROR`: `decide` stuck reducing `intToDigits.aux`).
- **5-Row Ablation Tables**: See [docs/ablation_tables_latest.md](docs/ablation_tables_latest.md) and [docs/ablation_tables_latest.tex](docs/ablation_tables_latest.tex) (generated by `src/generate_paper_tables.py` from `results/ablation_20261213_131833.csv`; 42/50 completed, 8 `RUNTIME_ERROR` due to Groq `200,000` TPD quota).

---

## Reproduction Instructions

1. **Install Lean 4.22.0** via `elan` (`leanprover/lean4:v4.22.0`):
   ```powershell
   Invoke-WebRequest -Uri "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1" -OutFile "$env:TEMP\elan-init.ps1"
   & "$env:TEMP\elan-init.ps1" -NoPrompt $true -DefaultToolchain "leanprover/lean4:v4.22.0"
   ```
2. **Create `.venv`, install Python dependencies, and configure `.env` from `.env.example`**:
   ```powershell
   python -m venv .venv
   .\.venv\Scripts\python.exe -m pip install -r requirements.txt
   Copy-Item .env.example .env
   ```
3. **Run 100% offline verification & paper table generation** (zero API keys required):
   ```powershell
   .\.venv\Scripts\python.exe src\test_checker.py
   .\.venv\Scripts\python.exe -u src\test_integrity.py
   .\.venv\Scripts\python.exe src\generate_paper_tables.py --csv results\ablation_20261213_131833.csv --out-dir docs
   ```
4. **Resume the remaining 8/50 ablation cells** (once Groq 200k TPD resets):
   ```powershell
   $env:LLM_MODEL = "openai/gpt-oss-120b"
   .\.venv\Scripts\python.exe -u src\run_ablation.py --resume results\ablation_20261213_131833.csv
   ```
