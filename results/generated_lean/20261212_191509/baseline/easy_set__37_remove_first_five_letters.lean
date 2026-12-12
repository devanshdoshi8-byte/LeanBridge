/-
  Implementation of `remove_abcde` in Lean 4.22.0.
  The function removes all lowercase letters 'a' through 'e' from a string.
  The file contains a proof that the implementation satisfies the
  specification given by the Python examples.
-/

def remove_abcde (s : String) : String :=
  s.filter fun c =>
    ¬ (c = 'a' ∨ c = 'b' ∨ c = 'c' ∨ c = 'd' ∨ c = 'e')

/-- The function removes the letters a–e from the string "alphabet". -/
theorem remove_abcde_alphabet : remove_abcde "alphabet" = "lpht" := by
  -- Expand the definition and simplify character by character.
  simp [remove_abcde]

/-- Removing letters a–e from the empty string yields the empty string. -/
theorem remove_abcde_empty : remove_abcde "" = "" := by
  simp [remove_abcde]

/-- A non‑trivial lemma: removing a–e from a string that contains only
    letters outside the set {a,b,c,d,e} leaves the string unchanged. -/
theorem remove_abcde_no_change (s : String) (h : ∀ c : Char, c ∈ s → c ≠ 'a' ∧ c ≠ 'b' ∧ c ≠ 'c' ∧ c ≠ 'd' ∧ c ≠ 'e') :
