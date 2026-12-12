/-
  Lean 4.22.0 translation of the Python function `replace_spaces`.

  The implementation works on the underlying `List Char` representation of a `String`
  and replaces every space character `' '` with an underscore `'_'`.

  Edge‑case handling mirrors the Python version:
  * The empty string maps to the empty string.
  * The function is total on `String`; a separate predicate `pre` is provided
    (always `true`) to emulate the runtime type‑check in Python.
-/

-- ----------------------------------------------------------------------
-- Helper: replace spaces in a list of characters
-- ----------------------------------------------------------------------
def replaceSpacesAux : List Char → List Char
| []        => []
| c :: cs  =>
    let c' := if c = ' ' then '_' else c
    c' :: replaceSpacesAux cs

-- ----------------------------------------------------------------------
-- Predicate that mimics the Python `pre` type‑check.
-- In Lean every argument is already a `String`, so we return `true`.
-- ----------------------------------------------------------------------
def pre (s : String) : Bool :=
  true

-- ----------------------------------------------------------------------
-- Main function: replace spaces in a `String`.
-- ----------------------------------------------------------------------
def replaceSpaces (s : String) : String :=
  String.mk (replaceSpacesAux s.data)

-- ----------------------------------------------------------------------
-- Theorem statements describing the intended behaviour.
-- ----------------------------------------------------------------------
theorem replaceSpaces_empty : replaceSpaces "" = "" := by
  rfl

theorem replaceSpaces_hello_world :
    replaceSpaces "hello world" = "hello_world" := by
  rfl

theorem replaceSpaces_a_b_c :
    replaceSpaces "a b c" = "a_b_c" := by
  rfl

theorem replaceSpaces_no_spaces :
    replaceSpaces "no-spaces" = "no-spaces" := by
  rfl

-- Length is preserved because we only substitute characters.
theorem length_replaceSpaces (s : String) :
    (replaceSpaces s).length = s.length := by
  unfold replaceSpaces
  change List.length (replaceSpacesAux s.data) = List.length s.data
  induction s.data with
  | nil => rfl
  | cons c cs ih =>
      simp [replaceSpacesAux, ih]

-- Replacing spaces twice is the same as once (idempotence).
theorem replaceSpaces_idempotent (s : String) :
    replaceSpaces (replaceSpaces s) = replaceSpaces s := by
  unfold replaceSpaces
  change
    String.mk (replaceSpacesAux (replaceSpacesAux s.data)) =
      String.mk (replaceSpacesAux s.data)
  apply congrArg String.mk
  induction s.data with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c = ' '
      · simp [replaceSpacesAux, h, ih]
      · simp [replaceSpacesAux, h, ih]

-- The predicate `pre` always holds.
theorem pre_true (s : String) : pre s = true := by
  rfl
