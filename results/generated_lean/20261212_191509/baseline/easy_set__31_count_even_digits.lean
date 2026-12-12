/-
  Count even digits in a non‑negative integer.
  This file is self‑contained and uses only the core Lean 4.22.0 library.
-/

namespace CountEvenDigits

/-- Count the number of even decimal digits in a natural number. -/
def count_even_digits (n : Nat) : Nat :=
  (n.toString.data).foldl (fun acc c =>
    match Char.digitToNat c with
    | some d => if d % 2 = 0 then acc + 1 else acc
    | none   => acc) 0

/-- The function is well‑defined for all natural numbers. -/
theorem count_even_digits_spec (n : Nat) :
    count_even_digits n =
      (n.toString.data).foldl (fun acc c =>
        match Char.digitToNat c with
        | some d => if d % 2 = 0 then acc + 1 else acc
        | none   => acc) 0 := by
  rfl

/-- Example: 24863 has four even digits. -/
theorem count_even_digits_24863 : count_even_digits 24863 = 4 := by
  simp [count_even_digits]

/-- Edge case: 0 has one even digit. -/
theorem count_even_digits_zero : count_even_digits 0 = 1 := by
  simp [count_even_digits]

/-- The function is monotone with respect to the number of even digits. -/
theorem count_even_digits_mono {a b : Nat} (h : a ≤ b) :
    count_even_digits a ≤ count_even_digits b := by
  -- We prove it by induction on `b`.
  revert a
  induction b with
  | zero =>
      intro a h
      have : a = 0 := le_antisymm h (Nat.zero_le
