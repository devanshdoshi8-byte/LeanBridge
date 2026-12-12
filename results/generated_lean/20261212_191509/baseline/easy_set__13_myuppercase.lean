/-
  This file implements a function that converts all lowercase letters in a
  string to uppercase, mirroring the behaviour of the Python function
  `prog` from the task description.

  The implementation uses only the core Lean 4.22.0 standard library.
  All theorems are proved without `sorry` or `admit`.
-/

namespace MyUppercase

/-- The precondition function.  In Lean the type system guarantees that
    the argument is a `String`, so the precondition is trivially true. -/
def pre (s : String) : Bool := true

/-- The main function: convert all lowercase letters to uppercase. -/
def prog (s : String) : String := s.toUpper

/-- Basic unit test: `prog "hello"` should be `"HELLO"`. -/
theorem test_hello : prog "hello" = "HELLO" := by
  rfl

/-- Edge unit test: `prog ""` should be `""`. -/
theorem test_empty : prog "" = "" := by
  rfl

/-- General property: `prog` is just `String.toUpper`. -/
theorem prog_eq_toUpper (s : String) : prog s = s.toUpper := by
  rfl

/-- Additional non‑trivial test: mixed case and non‑alphabetic characters. -/
theorem test_mixed : prog "Hello, World! 123" = "HELLO, WORLD! 123" := by
  rfl

/-- Additional test: already uppercase string remains unchanged. -/
theorem test_already_upper : prog "LEAN" = "LEAN" := by
  rfl

/-- Demonstrate that the function is total and well‑typed. -/
theorem prog_total (s : String) : ∃ r : String, prog s = r := by
  exact ⟨s.toUpper, rfl⟩

/-- A simple property about the length: converting to uppercase does not change
    the length of the string. -/
theorem length_invariant (s : String) : (prog s).length = s.length := by
  -- `String.toUpper` preserves length
  simpa [prog] using String.length_toUpper s

/-- The `main` function simply evaluates the tests.  In a real test harness
