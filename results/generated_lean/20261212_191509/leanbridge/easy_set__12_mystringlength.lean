/-
  Core Lean 4.22.0 implementation of the Python program
  `easy_set__12_mystringlength`.

  The program simply returns the length of a string.  In Lean we work
  statically with the type `String`, so the pre‑condition is
  automatically satisfied.  The implementation therefore consists
  of a single function `prog` that returns the length of its
  argument.  The accompanying theorems state the behaviour of
  `prog` on the empty string, on a concrete example, and the
  general non‑negativity of string length.
-/

/-- The main function: return the length of a string. -/
def prog (s : String) : Nat :=
  s.length

/-
  The following theorems capture the behaviour of `prog` and
  some basic properties of string length.
-/

/-- The length of the empty string is 0. -/
theorem test_empty_length : prog "" = 0 := by
  rfl

/-- The length of the string `"hello"` is 5. -/
theorem test_hello_length : prog "hello" = 5 := by
  rfl

/-- Length of any string is non‑negative.  (Trivial in Lean, but
    stated for completeness.) -/
theorem test_nonneg_length (s : String) : 0 ≤ prog s := by
  exact Nat.zero_le _

/-- Length of a string equals the length of its character list. -/
theorem test_length_eq_list_length (s : String) :
    prog s = s.toList.length := by
  rfl

/-- Length of a concatenation is the sum of the lengths. -/
theorem test_concat_length (s t : String) :
    prog (s ++ t) = prog s + prog t := by
  exact String.length_append _ _

/-- The length of a string is preserved under `String.mk`. -/
theorem test_mk_length (l : List Char) :
    prog (String.mk l) = List.length l := by
  rfl
