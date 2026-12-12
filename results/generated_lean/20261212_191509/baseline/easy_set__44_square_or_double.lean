/-
  Implementation of the `square_or_double` function and a few
  correctness lemmas.  The function is defined for all integers
  and follows the same behaviour as the Python version:
  * if `n` is even, return `n * n`;
  * otherwise return `2 * n`.

  The file uses only the core Lean 4.22.0 standard library.
-/

namespace SquareOrDouble

open Int

/-- Return `n * n` if `n` is even, otherwise `2 * n`. -/
def square_or_double (n : Int) : Int :=
  if n % 2 = 0 then n * n else 2 * n

/-- If `n` is even, `square_or_double n` equals `n * n`. -/
theorem square_or_double_even (n : Int) (h : n % 2 = 0) :
    square_or_double n = n * n := by
  unfold square_or_double
  simp [h]

/-- If `n` is odd, `square_or_double n` equals `2 * n`. -/
theorem square_or_double_odd (n : Int) (h : n % 2 ≠ 0) :
    square_or_double n = 2 * n := by
  unfold square_or_double
  simp [h]

/-- A non‑trivial theorem that checks the behaviour for a few concrete
    values.  It is a direct consequence of the two lemmas above. -/
theorem square_or_double_examples :
    square_or_double 4 = 16 ∧
    square_or_double 0 = 0 ∧
    square_or_double 5 = 10 := by
  constructor
  · -- 4 is even
    have h : (4 : Int) % 2 = 0 := by norm_num
    simpa using square_or_double_even 4 h
  · -- 0 is even
    have h : (0 : Int) % 2 = 0 := by norm_num
    simpa using square_or_double_even 0 h
  · -- 5 is odd
    have h : (5 : Int) % 2 ≠ 0 := by norm_num
    simpa using square_or_double_odd 5 h

end SquareOrDouble
