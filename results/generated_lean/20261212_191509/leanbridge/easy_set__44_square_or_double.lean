/-
  Core Lean 4.22.0 implementation of the `square_or_double` function
  and its basic properties.
-/

-- The precondition is trivial in Lean because all inputs are of type `Int`.
def pre (n : Int) : Bool := True

-- The main function: square if `n` is even, otherwise double.
def square_or_double (n : Int) : Int :=
  if n % 2 = 0 then n * n else 2 * n

/-
  Theorems about the implementation.
-/

theorem pre_true (n : Int) : pre n = true := rfl

theorem square_or_double_spec (n : Int) :
    square_or_double n = if n % 2 = 0 then n * n else 2 * n := rfl

theorem square_if_even (n : Int) (h : n % 2 = 0) :
    square_or_double n = n * n := by
  simp [square_or_double, h]

theorem double_if_odd (n : Int) (h : n % 2 ≠ 0) :
    square_or_double n = 2 * n := by
  simp [square_or_double, h]

theorem square_or_double_zero : square_or_double 0 = 0 := by
  simp [square_or_double]
