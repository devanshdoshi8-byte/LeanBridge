# LeanBridge v0.1

LeanBridge v0.1 is an open-source Python-to-Lean 4.22.0 verification prototype built to study how compiler-grounded multi-stage agents perform on the VeriBench benchmark. In this first phase, I compared single-shot prompting (`baseline`) against a 3-stage Translator, Spec Reviewer, and Prover repair loop (`leanbridge`) with real Lean 4 compiler feedback across the 10 smallest `easy_set` tasks from `brando/veribench`.

## 10-Task Before vs After Results

All numbers below come directly from [benchmark_20261212_191509.csv](results/benchmark_20261212_191509.csv), run on `openai/gpt-oss-20b` via GroqCloud (`reasoning_effort="low"`, `max_tokens=1024`) and checked with `Lean (version 4.22.0)`.

| Mode | Tasks | Compiled | Sorry-Free | Has Theorem | Verified | Total Retries | Avg ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| baseline | 10 | 0/10 (0.0%) | 5/10 (50.0%) | 10/10 (100.0%) | 0/10 (0.0%) | 0 | 5590 |
| leanbridge | 10 | 6/10 (60.0%) | 10/10 (100.0%) | 10/10 (100.0%) | 6/10 (60.0%) | 22 | 91331 |

## Failure Root-Cause Breakdown

| Category | baseline | leanbridge |
| --- | ---: | ---: |
| PASSED | 0 | 6 |
| LEGACY_LEAN_API | 3 | 0 |
| SORRY_CHEAT | 5 | 0 |
| TACTIC_FAILURE | 2 | 4 |
| SPEC_DELETION_CHEAT | 0 | 0 |

## What Broke and Current Limits

- The checker runs standalone core Lean 4.22.0 without Mathlib and gates on three local checks (`compiled`, `sorry_free`, and `has_theorem`), not the official VeriBench SCSC evaluator.
- A manual audit of all 6 passing `leanbridge` proofs confirmed none used trivial `True` theorem cheats (4 used real structural induction on `List Char`), though 2 proved partial properties (string length preservation on `easy_set__13_myuppercase` and idempotence on `easy_set__14_myremovespaces`) rather than full Python behavioral equivalence.
- `easy_set__31_count_even_digits` failed on a well-founded recursion termination proof (`digits`) followed by output truncation at `max_tokens=1024` during retries; the other 3 failures (`41_duplicate_chars`, `36_remove_digits`, `38_reverse_words`) also ended in `TACTIC_FAILURE`.

## How to Run

1. Install Lean 4.22.0 via `elan` (example in PowerShell on Windows):

```powershell
Invoke-WebRequest -Uri "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1" -OutFile "$env:TEMP\elan-init.ps1"
& "$env:TEMP\elan-init.ps1" -NoPrompt $true -DefaultToolchain "leanprover/lean4:v4.22.0"
```

2. Create a virtual environment, install dependencies, and configure `.env` from `.env.example` with your API key:

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
Copy-Item .env.example .env
```

3. Run the offline Lean 4 checker self-test (no API key required):

```powershell
.\.venv\Scripts\python.exe src\test_checker.py
```

4. Run the 10-task VeriBench comparison benchmark:

```powershell
.\.venv\Scripts\python.exe src\run_benchmark.py --mode both --limit 10
```
