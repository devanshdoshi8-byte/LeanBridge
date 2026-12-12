/-
  Core Lean 4.22.0 implementation of `replace_spaces` and associated theorems.
  The implementation follows the behaviour of the original Python function:
  it replaces every space character `' '` in a string with an underscore `'_'`.
  The type system guarantees that the input is a `String`; therefore no
  runtime type check is required.
-/

/-- Recursively replace every space character `' '` in a list of characters
    with an underscore `'_'`. -/
def replaceSpacesAux : List Char → List Char
  | []      => []
  | c :: cs => if c = ' ' then '_' :: replaceSpacesAux cs else c :: replaceSpacesAux cs

/-- Convert a `String` to a list of characters, apply `replaceSpacesAux`,
    and convert the result back to a `String`. -/
def replaceSpaces (s : String) : String :=
  String.mk (replaceSpacesAux s.toList)

/-- The length of the list returned by `replaceSpacesAux` is the same as the
    length of the input list. -/
theorem replaceSpacesAux_length (l : List Char) :
    (replaceSpacesAux l).length = l.length := by
  induction l with
  | nil => simp [replaceSpacesAux]
  | cons c cs ih =>
      by_cases h : c = ' '
      · simp [replaceSpacesAux, h, ih]
      · simp [replaceSpacesAux, h, ih]

/-- The head of the list returned by `replaceSpacesAux` is an underscore
    if the head of the input list is a space, otherwise it is the same
    character. -/
theorem replaceSpacesAux_head (c : Char) (cs : List Char) :
    (replaceSpacesAux (c :: cs)).head? =
      if c = ' ' then some '_' else some c := by
  by_cases h : c = ' '
  · simp [replaceSpacesAux, h]
  · simp [replaceSpacesAux, h]
