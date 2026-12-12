/-!
# Replace spaces with underscores

This file provides a Lean implementation of the Python function
`replace_spaces`, together with a collection of lemmas that serve as
tests and a non‑trivial theorem stating that the transformation preserves
the length of the string.

The implementation follows the specification:

* every occurrence of the character `' '` (space) is replaced by `'_'`
  (underscore);
* the empty string maps to the empty string;
* the function works on any `String`, which is the only possible input
  type in Lean, so no run‑time error handling is required.
-/

--------------------------------------------------------------------
-- Implementation
--------------------------------------------------------------------

/--
`replaceSpaces s` returns the string obtained from `s` by replacing each
space character `' '` with an underscore `'_'`.  The implementation uses
`String.map`, which applies a function to every character of the string.
-/
def replaceSpaces (s : String) : String :=
  s.map (fun c => if c = ' ' then '_' else c)

--------------------------------------------------------------------
-- Lemmas corresponding to the Python tests
--------------------------------------------------------------------

@[simp] theorem replaceSpaces_empty : replaceSpaces "" = "" := by
  simp [replaceSpaces]

@[simp] theorem replaceSpaces_hello_world :
    replaceSpaces "hello world" = "hello_world" := by
  simp [replaceSpaces]

@[simp] theorem replaceSpaces_a_b_c :
    replaceSpaces "a b c" = "a_b_c" := by
  simp [replaceSpaces]

@[simp] theorem replaceSpaces_no_spaces :
    replaceSpaces "no-spaces" = "no-spaces" := by
  simp [replaceSpaces]

--------------------------------------------------------------------
-- Non‑trivial theorem: length preservation
--------------------------------------------------------------------

/--
`replaceSpaces` does not change the length of a string.
The proof proceeds by induction on the structure of the string using
`String.induction_on`, which gives a base case for the empty string and
a step case for a character consed onto a tail.
-/
theorem replaceSpaces_length (s : String) :
    (replaceSpaces s).length = s.length := by
  induction s using String.induction_on with
  | empty =>
      simp [replaceSpaces]
  | @cons c s ih =>
      simp [replaceSpaces, ih]

--------------------------------------------------------------------
-- End of file
--------------------------------------------------------------------
