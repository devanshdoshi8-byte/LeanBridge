/-
  replace_spaces : replace every space character in a string with an underscore.
  Edge cases:
    * The empty string maps to the empty string.
    * A string without spaces is unchanged.
    * The pre‑condition `pre` is trivially true because the argument type already
      guarantees a string.
-/

set_option linter.unusedVariables false

-- pre‑condition predicate (always true for `String` arguments)
def pre (s : String) : Bool :=
  true

-- helper that works on the underlying list of characters
def replaceSpacesAux : List Char → List Char
| []        => []
| c :: cs   =>
    let c' := if c = ' ' then '_' else c
    c' :: replaceSpacesAux cs

-- main implementation
def replace_spaces (s : String) : String :=
  String.mk (replaceSpacesAux s.data)

--------------------------------------------------------------------
-- Theorems describing the behaviour
--------------------------------------------------------------------

-- pre holds for every string
theorem pre_true (s : String) : pre s = true := by
  rfl

-- empty string stays empty
theorem replace_spaces_empty : replace_spaces "" = "" := by
  rfl

-- example 1
theorem replace_spaces_hello_world :
    replace_spaces "hello world" = "hello_world" := by
  rfl

-- example 2
theorem replace_spaces_a_b_c :
    replace_spaces "a b c" = "a_b_c" := by
  rfl

-- a string without spaces is unchanged
theorem replace_spaces_no_spaces (s : String)
    (h : ∀ c ∈ s.data, c ≠ ' ') :
    replace_spaces s = s := by
  cases s with
  | mk data =>
    -- prove the underlying list is unchanged
    have hlist : replaceSpacesAux data = data := by
      induction data with
      | nil =>
        rfl
      | cons c cs ih =>
        -- c is not a space
        have hc : c ≠ ' ' := by
          apply h
          simp
        -- hypothesis for the tail
        have hcs : ∀ d, d ∈ cs → d ≠ ' ' := by
          intro d hd
          apply h d
          exact List.mem_cons_of_mem _ hd
        -- apply induction hypothesis
        have ih' := ih hcs
        -- simplify using the facts above
        simpa [replaceSpacesAux, hc, ih'] 
    -- lift the list equality to string equality
    simpa [replace_spaces] using congrArg String.mk hlist
