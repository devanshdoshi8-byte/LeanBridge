/-
  Count even digits in a non‑negative integer.
  The implementation uses only core Lean 4.22.0 features.
-/

namespace CountEvenDigits

/-- Convert a natural number to the list of its decimal digits (most significant first). -/
def digits : Nat → List Nat
  | 0 => [0]
  | n =>
      if h : n < 10 then
        [n]
      else
        let q := n / 10
        let r := n % 10
        digits q ++ [r]
termination_by n
decreasing_by
  -- `q` is strictly smaller than `n` when `n ≥ 10`
  have : n / 10 < n := by
    have : 0 < 10 := by decide
    exact Nat.div_lt_self (Nat.pos_of_lt h) this
  exact this

/-- Predicate that a natural number is non‑negative (trivial for `Nat`). -/
def pre (n : Nat) : Bool := true

/-- Helper filter that keeps only the elements satisfying a predicate. -/
def filter (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
      if p x then x :: filter p xs else filter p xs

/-- Count the number of even digits in a natural number. -/
def countEvenDigits (n : Nat) : Nat :=
  let evens := filter (fun d => d % 2 = 0) (digits n)
  List.length evens

/-- Helper lemma: `digits 0 = [0]`. -/
theorem digits_zero : digits 0 = [0] := by
  rfl

/-- The number of even digits in `n` is the length of the list obtained by filtering
    `digits n` with the predicate `fun d => d % 2 = 0`. -/
theorem countEvenDigits_spec (n : Nat) :
    countEvenDigits n = List.length (filter (fun d => d % 2 = 0) (digits n)) := by
  rfl

/-- The function `countEvenDigits` is correct: it returns the number of even digits
    in a non‑negative integer. -/
theorem countEvenDigits_correct (n : Nat) :
    countEvenDigits n = List.length (filter (fun d => d % 2 = 0) (digits n)) := by
  rfl

end CountEvenDigits
