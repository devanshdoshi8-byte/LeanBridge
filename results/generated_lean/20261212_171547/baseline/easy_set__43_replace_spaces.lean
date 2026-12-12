/-
  replace_spaces.lean
  -------------------

  Implementation of a function that replaces every space character `' '` in a
  `String` with an underscore `'_'`.  The implementation is written using only
  the Lean 4 core library (no `Mathlib` imports).

  The file also contains three lemmas that correspond to the Python tests:
  * basic replacement,
  * empty‑string edge case,
  * string without spaces (no change).

  All proofs are given without `sorry`.
-/

-- The core Lean library already provides `String`, `Char`, `List`, etc.
-- No additional imports are required.

namespace ReplaceSpaces

/-- Replace each space character `' '` in `s` with `'_'`.

    This definition works by converting the string to a list of characters,
    mapping each character to either `'_'` (if it is a space) or itself,
    and rebuilding a string from the resulting list. -/
def replaceSpaces (s : String) : String :=
  String.mk (s.data.map fun c => if c = ' ' then '_' else c)

-- ----------------------------------------------------------------------
-- Lemmas corresponding to the Python test suite
-- ----------------------------------------------------------------------

/-- Basic test: `"hello world"` becomes `"hello_world"`. -/
theorem replaceSpaces_hello_world : replaceSpaces "hello world" = "hello_world" := by
  simp [replaceSpaces]

/-- Edge case: the empty string stays empty. -/
theorem replaceSpaces_empty : replaceSpaces "" = "" := by
  simp [replaceSpaces]

/-- No‑space case: a string without spaces is unchanged. -/
theorem replaceSpaces_no_spaces (s : String) (h : s.data.all (fun c => c ≠ ' ')) :
    replaceSpaces s = s := by
  -- unfold the definition and simplify using the hypothesis `h`
  unfold replaceSpaces
  apply String.mk_eq_of_data_eq
  -- show that the mapped list is equal to the original data list
  apply List.map_eq_iff_eq_of_all
  intro c hc
  have : c ≠ ' ' := by
    have : c ∈ s.data := List.mem_of_mem_all hc
    exact h _ this
  simp [this] at *
  rfl

/-
  Helper lemma: two strings are equal iff their `data` lists are equal.
  This lemma is already available in the core as `String.mk_eq_of_data_eq`,
  but we restate it here for clarity.
-/
theorem String.mk_eq_of_data_eq {l₁ l₂ : List Char}
    (h : l₁ = l₂) : String.mk l₁ = String.mk l₂ := by
  cases h
  rfl

/-
  Helper lemma: mapping a function over a list that is pointwise equal to the
  identity yields the original list.  This is used in `replaceSpaces_no_spaces`.
-/
theorem List.map_eq_iff_eq_of_all {α : Type} {l : List α}
    (f : α → α) (h : ∀ a ∈ l, f a = a) : List.map f l = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : f hd = hd := h _ (List.mem_cons_self _ _)
    have htl : ∀ a ∈ tl, f a = a := fun a ha => h _ (List.mem_cons_of_mem _ ha)
    simp [List.map, hhd, ih htl]

end ReplaceSpaces
