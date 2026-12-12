/-
  Duplicate each character in a string.
  The implementation follows the behaviour of the Python function
  `duplicate_chars` from the task description.
-/

namespace DuplicateChars

/-- Duplicate each character of a string. -/
def duplicate_chars (s : String) : String :=
  s.toList.foldl (fun acc c => acc ++ String.replicate 2 c) ""

#eval duplicate_chars "abc"   -- "aabbcc"
#eval duplicate_chars ""      -- ""

-- ------------------------------------------------------------------
--  Theorems
-- ------------------------------------------------------------------

/-- The duplicate of `"abc"` is `"aabbcc"`. -/
theorem duplicate_chars_abc : duplicate_chars "abc" = "aabbcc" := by
  simp [duplicate_chars]

/-- The duplicate of the empty string is the empty string. -/
theorem duplicate_chars_empty : duplicate_chars "" = "" := by
  simp [duplicate_chars]

/-- The length of the duplicated string is twice the length of the input. -/
theorem duplicate_chars_length (s : String) :
    duplicate_chars s).length = 2 * s.length := by
  -- unfold the definition
  unfold duplicate_chars
  -- use the fact that `String.length` is the length of the list of characters
  have : (s.toList.foldl (fun acc c => acc ++ String.replicate 2 c) "").length
      = (s.toList.foldl (fun acc c => acc ++ String.replicate 2 c) "").toList.length := by
    rfl
  -- rewrite using `String.length_eq_toList_length`
  have hlen : (s.toList.foldl (fun acc c => acc ++ String.replicate 2 c) "").length
      = (s.toList.foldl (fun acc c => acc ++ String.replicate 2 c) "").toList.length := by
    rfl
  -- compute the length by induction on the list
  induction s.toList with
  |
