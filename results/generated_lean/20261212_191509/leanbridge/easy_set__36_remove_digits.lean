/-
  Core Lean 4.22.0 implementation of `removeDigits` and
  formal theorem statements capturing its behaviour.
-/

-- ------------------------------------------------------------------
-- 1.  Helper to filter a list of characters
-- ------------------------------------------------------------------
def filterNonDigits : List Char → List Char
| []        => []
| c :: cs   =>
    if c.isDigit then
      filterNonDigits cs
    else
      c :: filterNonDigits cs

-- ------------------------------------------------------------------
-- 2.  Main function: remove all digit characters from a string
-- ------------------------------------------------------------------
def removeDigits (s : String) : String :=
  String.mk (filterNonDigits s.toList)

-- ------------------------------------------------------------------
-- 3.  Theorems describing the behaviour of `removeDigits`
-- ------------------------------------------------------------------
theorem removeDigits_empty : removeDigits "" = "" := by
  rfl

theorem removeDigits_noDigits (s : String) :
    (∀ c ∈ s.toList, ¬ c.isDigit) → removeDigits s = s := by
  intro h
  unfold removeDigits
  have : filterNonDigits s.toList = s.toList := by
    induction s.toList with
    | nil =>
        rfl
    | cons c cs ih =>
        simp [filterNonDigits] at *
        have hc : ¬ c.isDigit := by
          apply h
          simp
        have hcs : ∀ c' ∈ cs, ¬ c'.isDigit := by
          intro c' hc'
          apply h
          simp [List.mem_cons, hc'] at *
        simpa [hc, ih (by
          intro c' hc'
          apply hcs
          exact hc')] 
  simpa [this]

theorem removeDigits_allDigits (s : String) :
    (∀ c ∈ s.toList, c.isDigit) → removeDigits s = "" := by
  intro h
  unfold removeDigits
  have : filterNonDigits s.toList = [] := by
    induction s.toList with
    | nil =>
        rfl
    | cons c cs ih =>
        simp [filterNonDigits] at *
        have hc : c.isDigit := by
          apply h
          simp
        have hcs : ∀ c' ∈ cs, c'.isDigit := by
          intro c' hc'
          apply h
          simp [List.mem_cons, hc'] at *
        simpa
