/-
  Core Lean 4.22.0 implementation of the `prog` function
  that converts all lowercase letters in a string to uppercase.
  The implementation uses a recursive helper on `List Char`
  so that properties can be proved by induction.
-/

namespace MyUpperCase

/-- Recursive helper that maps a list of characters to a list of
    characters where all lowercase letters are converted to
    uppercase. -/
def mapUpper : List Char → List Char
  | []      => []
  | c :: cs =>
      if Char.isLower c then
        Char.toUpper c :: mapUpper cs
      else
        c :: mapUpper cs

/-- The main function: given a string `s`, return a string where
    all lowercase letters are converted to uppercase. -/
def prog (s : String) : String :=
  String.mk (mapUpper s.toList)

/- ------------------------------------------------------------------
   Theorems about `mapUpper` and `prog`
   ------------------------------------------------------------------ -/

/-- `mapUpper` preserves the length of the input list. -/
theorem mapUpper_length (l : List Char) : (mapUpper l).length = l.length := by
  induction l with
  | nil =>
      simp [mapUpper]
  | cons c cs ih =>
      by_cases h : Char.isLower c
      · simp [mapUpper, h, ih]
      · simp [mapUpper, h, ih]

/-- `prog` preserves the length of the input string. -/
theorem prog_length (s : String) : (prog s).length = s.length := by
  unfold prog
  simp [String.length, mapUpper_length]

end MyUpperCase
