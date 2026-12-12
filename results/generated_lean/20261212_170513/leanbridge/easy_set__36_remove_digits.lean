/-
  Remove all digit characters from a string.

  This file defines `removeDigits` and proves basic properties about it,
  using only core Lean 4.22.0 functionality.
-/

def removeDigits (s : String) : String :=
  String.mk (List.filter (fun c => !c.isDigit) s.data)

-- Lemma: filtering out digits never increases the length of a list of characters.
theorem length_filter_le (l : List Char) :
    (List.filter (fun c => !c.isDigit) l).length ≤ l.length := by
  induction l with
  | nil =>
      simp
  | cons hd tl ih =>
      by_cases h : !hd.isDigit
      · -- `hd` is kept
        -- goal: Nat.succ ((List.filter … tl).length) ≤ Nat.succ tl.length
        simpa [List.filter, h] using Nat.succ_le_succ ih
      · -- `hd` is dropped
        have h₁ : (List.filter (fun c => !c.isDigit) tl).length ≤ tl.length := ih
        have h₂ : (List.filter (fun c => !c.isDigit) tl).length ≤ Nat.succ tl.length :=
          Nat.le_trans h₁ (Nat.le_succ _)
        simpa [List.filter, h] using h₂

-- The length of the result of `removeDigits` is never larger than the original length.
theorem length_removeDigits_le (s : String) :
    (removeDigits s).length ≤ s.length := by
  unfold removeDigits
  simpa [String.length] using length_filter_le s.data

-- Concrete examples, proved by computation.
example test1 : removeDigits "abc123def" = "abcdef" := by decide
example test2 : removeDigits "" = "" := by decide
