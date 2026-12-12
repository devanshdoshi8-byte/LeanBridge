namespace DuplicateChars

/-- Helper that duplicates each character in a list of characters. -/
def duplicateList : List Char → List Char
  | []        => []
  | c :: cs   => c :: c :: duplicateList cs

/-- Duplicate each character in a string. -/
def duplicate_chars (s : String) : String :=
  String.mk (duplicateList (String.data s))

/-! ### Theorems about `duplicate_chars` -/

/-- The empty string is unchanged. -/
theorem duplicate_chars_empty : duplicate_chars "" = "" := by
  rfl

/-- Duplicating `"abc"` yields `"aabbcc"`. -/
theorem duplicate_chars_abc : duplicate_chars "abc" = "aabbcc" := by
  rfl

/-- Duplicating `"!a "` yields `"!!aa  "`. -/
theorem duplicate_chars_exclam : duplicate_chars "!a " = "!!aa  " := by
  rfl

/-- Length of the duplicated list. -/
theorem duplicateList_length : ∀ l : List Char, (duplicateList l).length = 2 * l.length
  | [] => by
      simp [duplicateList]
  | c :: cs => by
      simp [duplicateList, duplicateList_length cs, Nat.mul_succ,
            Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- The length of the result is twice the length of the input. -/
theorem duplicate_chars_length (s : String) :
    (duplicate_chars s).length = 2 * s.length := by
  unfold duplicate_chars
  simpa [String.length] using duplicateList_length (String.data s)

end DuplicateChars
