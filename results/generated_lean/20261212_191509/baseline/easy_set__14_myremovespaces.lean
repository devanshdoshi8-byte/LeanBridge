/-
  Lean 4 implementation of the Python function `prog` that removes all
  space characters from a string.
  The implementation uses only the core Lean 4.22.0 standard library.
-/

namespace MyRemoveSpaces

/-- Remove all space characters from a string. -/
def myRemoveSpaces (s : String) : String :=
  s.filter (fun c => c ≠ ' ')

/-! ### Basic properties and tests -/

/-- Removing spaces from the empty string yields the empty string. -/
theorem removeSpaces_empty : myRemoveSpaces "" = "" := by
  simp [myRemoveSpaces]

/-- Removing spaces from `"hello world"` yields `"helloworld"`. -/
theorem removeSpaces_hello_world : myRemoveSpaces "hello world" = "helloworld" := by
  simp [myRemoveSpaces]

/-- Removing spaces from a string that contains no spaces leaves it unchanged. -/
theorem removeSpaces_no_spaces (s : String) (h : ¬ s.contains ' ') :
    myRemoveSpaces s = s := by
  -- `String.filter` keeps a character iff the predicate holds.
  -- Since no character is a space, the filter keeps all of them.
  have : s.filter (fun c => c ≠ ' ') = s := by
