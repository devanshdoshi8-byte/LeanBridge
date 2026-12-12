/-
  remove_digits
  =============

  This file provides a Lean implementation of the Python function
  `remove_digits` that removes all digit characters from a string.
  It includes examples corresponding to the doctests and a theorem
  stating the essential specification: the resulting string contains
  no digit characters.

  The implementation uses only the core Lean 4.22.0 library.
-/

import Std.Data.List.Lemmas   -- for `List.mem_filter`

/-! ### Implementation -/

def removeDigits (s : String) : String :=
  s.filter (fun c => not c.isDigit)

/-! ### Examples (matching the Python doctests) -/

example : removeDigits "abc123def" = "abcdef" := rfl
example : removeDigits "no numbers" = "no numbers" := rfl
example : removeDigits "123" = "" := rfl
example : removeDigits "" = "" := rfl

/-! ### Specification theorem

The result of `removeDigits` never contains a digit character.
-/

theorem noDigit_in_removeDigits
    (s : String) (c : Char) (h : c ∈ (removeDigits s).data) :
    ¬ c.isDigit :=
by
  -- unfold the definition of `removeDigits`
  have h' : c ∈ s.data.filter (fun c => not c.isDigit) := by
    simpa [removeDigits] using h
  -- `List.mem_filter` tells us that the element is in the original list
  -- and satisfies the predicate.
  rcases List.mem_filter.1 h' with ⟨_, hpred⟩
  -- `hpred` is an equality `not c.isDigit = true`; turn it into a proposition.
  exact (Bool.eq_true).1 hpred
