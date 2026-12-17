# Tasks

## 1. Documentation & Attribution Foundation

- [ ] 1.1 Maintain `AI_USAGE.md` with verified IDE, model, provider, Lean 4.22.0, and attribution records.
- [ ] 1.2 Complete `docs/V02_MANUAL_ANALYSIS.md` manually (Devansh only, zero AI answers): `easyset_10` selection criteria and v0.2 Manual Specification Analysis (7-question audit) for `easy_set__14_myremovespaces` and a second passing v0.1 task.

## 2. Verification & Anti-Gaming Pipeline (v0.2 Delta)

- [ ] 2.1 Enforce oracle test stripping (`strip_oracle_tests`), `max_tokens=4096`, and `#print axioms` auditing.
- [ ] 2.2 Implement isolated `frozen_evaluator` (unit, differential oracle, mutation kill rate, over-restriction checks) and `spec_auditor` anti-gaming gates with monotonic candidate ratcheting.
- [ ] 2.3 Verify all offline checks (`src/test_checker.py`, `src/test_integrity.py`) and complete controlled 5-row ablation reporting under `results/` and `docs/`.
