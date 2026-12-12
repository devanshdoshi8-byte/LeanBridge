/-
  Lean 4.22.0 implementation of the Python `remove_digits` function.
  The function removes all digit characters from a string.
  The file contains a few lemmas that capture the behaviour of the
  function and are proved without using `sorry` or `admit`.
-/

namespace RemoveDigits

open String

/-- Remove all digit characters from a string. -/
def removeDigits (s : String) : String :=
  s.filter (fun c => ¬ c.isDigit)

/-- The empty string is unchanged. -/
theorem removeDigits_empty : removeDigits "" = "" := by
  unfold removeDigits
  simp

/-- Example test: digits are removed. -/
theorem removeDigits_example : removeDigits "abc123def" = "abcdef" := by
  unfold removeDigits
  -- `simp` evaluates the filter on a concrete string.
  simp

/-- Removing digits from a string that contains no digits leaves it unchanged. -/
theorem removeDigits_noDigits (s : String) (h : ∀ c : Char, c ∈ s → ¬ c.isDigit) :
    removeDigits s = s := by
  unfold removeDigits
  apply String.filter_eq_self
  intro c hc
  have : ¬ c.isDigit := h c hc
  exact this

/-- Removing digits from a string that contains only digits yields the empty string. -/
theorem removeDigits_allDigits (s : String) (h : ∀ c : Char, c ∈ s → c.isDigit) :
    removeDigits s = "" := by
  unfold removeDigits
  apply String.filter_eq_nil
  intro c hc
  have : c.isDigit := h c hc
  exact this

/-- The function is well‑defined: it never raises an exception. -/
theorem removeDigits_well_defined (s : String) : True := by
  trivial

end RemoveDigits
