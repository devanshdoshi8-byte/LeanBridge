namespace MyRemoveSpaces

/-- Helper that removes all space characters from a list of characters. -/
def removeSpaces : List Char → List Char
  | []        => []
  | c :: cs =>
    if c = ' ' then
      removeSpaces cs
    else
      c :: removeSpaces cs

/-- The main function: given a string `s`, return a new string with
    all space characters removed. -/
def prog (s : String) : String :=
  String.mk (removeSpaces s.toList)

/- ------------------------------------------------------------------
   Theorems about `removeSpaces`
   ------------------------------------------------------------------ -/

/-- `removeSpaces` is idempotent: applying it twice is the same as
    applying it once. -/
theorem removeSpaces_idempotent (l : List Char) :
    removeSpaces (removeSpaces l) = removeSpaces l := by
  induction l with
  | nil =>
      simp [removeSpaces]
  | cons c cs ih =>
      by_cases h : c = ' '
      · simp [removeSpaces, h, ih]
      · simp [removeSpaces, h, ih]
