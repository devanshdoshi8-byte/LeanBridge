# Spec Delta

## Purpose
Define deterministic specification integrity, oracle isolation, and anti-gaming verification gates for LeanBridge v0.2 so compiled Lean 4.22.0 proofs cannot pass via hidden test leakage, forbidden axioms, vacuous postconditions, over-restrictive preconditions, or implementation drift.

## ADDED Requirements

### Requirement: Oracle Test Isolation and Kernel Axiom Auditing
The LeanBridge pipeline SHALL strip hidden test harnesses (`def check(...)`, `__main__` blocks) from Python source before any LLM prompt construction and SHALL reject any Lean 4.22.0 artifact using `sorry`, `admit`, `native_decide`, or non-standard axioms.

#### Scenario: Stripped prompt input and forbidden axiom rejection
- **WHEN** a Python task containing `def check(...)` is passed to the translator/reviewer pipeline or a Lean proof introduces `sorryAx` or `Lean.ofReduceBool`
- **THEN** the prompt input excludes `def check(...)` and the verifier marks the Lean artifact as unverified with an explicit `failure_category`.

### Requirement: Behavioral and Anti-Gaming Specification Auditing
The v0.2 verification suite SHALL evaluate compiled, axiom-free Lean 4.22.0 artifacts against independent behavioral checks and anti-gaming gates covering vacuity, helper tautologies, over-restrictive preconditions, and behavioral drift.

#### Scenario: Compiled weak or gamed specification is flagged
- **WHEN** a Lean 4.22.0 file compiles with exit code 0 and zero `sorry`s but fails differential checks, kills insufficient mutants, narrows valid input domains, or relies on helper-tautological `rfl` theorems
- **THEN** the integrity gate flags the exact defect category and prevents silent acceptance as behaviorally verified.
