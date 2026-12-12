/-
  remove_digits.lean
  ------------------

  Implementation of the Python function `remove_digits` in core Lean 4.

  The function `removeDigits` takes a `String` and returns a new `String`
  where every digit character (`'0'` … `'9'`) has been removed.

  The file contains a small specification expressed as lemmas that
  correspond to the Python doctests and a few additional sanity checks.
-/

-- The original Python pre‑condition `pre(s)` simply checks that the
-- argument is a string.  In Lean the type system guarantees this, so we
-- provide a trivial Boolean version that is always `true` for a `String`.
def pre (s : String) : Bool :=
  true

/-- `removeDigits s` returns `s` with all digit characters removed. -/
def removeDigits (s : String) : String :=
  s.filter fun c => ¬c.isDigit

/-! ### Lemmas corresponding to the Python tests -/

-- Empty input returns empty output.
@[simp] theorem removeDigits_empty : removeDigits "" = "" := by
  simp [removeDigits]

-- Basic example from the docstring.
@[simp] theorem removeDigits_abc123def : removeDigits "abc123def" = "abcdef" := by
  simp [removeDigits]

-- String without any digits is unchanged.
@[simp] theorem removeDigits_noNumbers : removeDigits "no numbers" = "no numbers" := by
  simp [removeDigits]

-- A string consisting only of digits becomes empty.
@[simp] theorem removeDigits_allDigits : removeDigits "123" = "" := by
  simp [removeDigits]

/-! ### Additional specification lemma -/

-- The result never contains a digit character.
theorem removeDigits_noDigitChar (s : String) :
    ∀ c, c ∈ removeDigits s → ¬c.isDigit := by
  intro c hc
  -- Unfold the definition of `removeDigits`.
  have : c ∈ s.filter (fun d => ¬d.isDigit) := by
    simpa [removeDigits] using hc
  -- `String.mem_filter` gives the equivalence between membership in a
  -- filtered string and the predicate holding.
  rcases (String.mem_filter).1 this with ⟨hmem, hpred⟩
  exact hpred

/-
  The lemmas above are proved without any `sorry` or `admit`.  They
  together constitute a formal specification that mirrors the behaviour
  of the original Python implementation and its tests.
-/
