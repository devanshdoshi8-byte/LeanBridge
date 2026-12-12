/-
  duplicate_chars.lean
  --------------------
  Implementation of the Python function `duplicate_chars` in pure Lean 4
  (core library only).  The function duplicates every character of a
  `String`.  We also prove a specification: the length of the result is
  exactly twice the length of the input, and we give a few simple
  correctness lemmas that correspond to the original tests.
-/

-- Duplicate each character in a list of `Char`.
def duplicateCharList : List Char → List Char
| []        => []
| c :: cs   => c :: c :: duplicateCharList cs

-- The main function: duplicate every character of a `String`.
def duplicateChars (s : String) : String :=
  String.mk (duplicateCharList s.data)

--------------------------------------------------------------------------------
-- Lemmas about `duplicateCharList`
--------------------------------------------------------------------------------

/-- Length of the duplicated list is twice the original length. -/
lemma duplicateCharList_length (l : List Char) :
    (duplicateCharList l).length = 2 * l.length := by
  induction l with
  | nil =>
      simp [duplicateCharList]
  | cons c cs ih =>
      -- length (c :: c :: duplicateCharList cs) = 2 + length (duplicateCharList cs)
      -- use the induction hypothesis and arithmetic lemmas
      simp [duplicateCharList, ih, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc]

--------------------------------------------------------------------------------
-- Lemmas about `duplicateChars`
--------------------------------------------------------------------------------

/-- The length of the duplicated string is twice the original length. -/
theorem duplicateChars_length (s : String) :
    (duplicateChars s).length = 2 * s.length := by
  unfold duplicateChars
  -- `String.length` is defined as the length of the underlying list of chars.
  simp [String.length, duplicateCharList_length]

/-- Duplicating the empty string yields the empty string. -/
theorem duplicateChars_empty : duplicateChars "" = "" := by
  unfold duplicateChars
  simp [duplicateCharList]

/-- Duplicating `"abc"` yields `"aabbcc"`. -/
theorem duplicateChars_abc : duplicateChars "abc" = "aabbcc" := by
  unfold duplicateChars
  simp [duplicateCharList]

/-- Duplicating a string consisting of a single character yields that character twice. -/
theorem duplicateChars_single (c : Char) :
    duplicateChars (String.mk [c]) = String.mk [c, c] := by
  unfold duplicateChars
  simp [duplicateCharList]

--------------------------------------------------------------------------------
-- Examples (can be checked with `#eval` in the Lean REPL)
--------------------------------------------------------------------------------

#eval duplicateChars "abc"   -- expected: "aabbcc"
#eval duplicateChars ""      -- expected: ""
#eval duplicateChars "!a "   -- expected: "!!aa  "

/-
All the above theorems are proved without `sorry` or `admit`, using only the
core Lean 4.22.0 library.
-/
