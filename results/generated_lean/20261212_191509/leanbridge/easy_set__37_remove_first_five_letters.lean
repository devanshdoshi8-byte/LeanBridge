/-
  Core Lean 4.22.0 implementation of the `remove_abcde` function
  and a set of theorems that capture its behaviour and edge cases.
-/

-- Decide whether a character should be removed
def isRemovedChar (c : Char) : Bool :=
  match c with
  | 'a' | 'b' | 'c' | 'd' | 'e' => true
  | _                           => false

-- Recursive filter that removes the characters a–e from a list of characters
def filterABCDE (l : List Char) : List Char :=
  match l with
  | []      => []
  | c :: cs =>
      if isRemovedChar c then
        filterABCDE cs
      else
        c :: filterABCDE cs

-- Main function: remove all lowercase a–e from a string
def remove_abcde (s : String) : String :=
  String.mk (filterABCDE s.toList)

-- ------------------------------------------------------------------
--  Theorems about `filterABCDE`
-- ------------------------------------------------------------------

theorem filterABCDE_nil : filterABCDE ([] : List Char) = [] := by
  rfl

theorem filterABCDE_cons (c : Char) (cs : List Char) :
    filterABCDE (c :: cs) =
      if isRemovedChar c then filterABCDE cs else c :: filterABCDE cs := by
  rfl

theorem filterABCDE_no_removed (c : Char) (cs : List Char)
    (hc : ¬ isRemovedChar c) :
    filterABCDE (c :: cs) = c :: filterABCDE cs := by
  simp [filterABCDE, hc]

theorem filterABCDE_all_removed (cs : List Char)
    (h : ∀ c ∈ cs, isRemovedChar c) :
    filterABCDE cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc : isRemovedChar c := h c (by simp)
      have hcs : ∀ c' ∈ cs, isRemovedChar c' := fun c' hc' => h c' (by simp [hc'])
      simp [filterABCDE, hc, ih hcs]

theorem filterABCDE_no_removed_all (cs : List Char)
    (h : ∀ c ∈ cs, ¬ isRemovedChar c) :
    filterABCDE cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc : ¬ isRemovedChar c := h c (by simp)
      have hcs : ∀ c' ∈ cs, ¬ isRemovedChar c' := fun c' hc' => h c' (by simp [hc'])
      simp [filterABCDE, hc, ih hcs]

-- ------------------------------------------------------------------
--  Theorems about `remove_abcde`
-- ------------------------------------------------------------------

theorem remove_abcde_nil : remove_abcde "" = "" := by
  rfl

theorem remove_abcde_alphabet : remove_abcde "alphabet" = "lpht" := by
  simp [remove_abcde, filterABCDE, isRemovedChar]

theorem remove_abcde_ABCDEabcde : remove_abcde "ABCDEabcde" = "ABCDE" := by
  simp [remove_abcde, filterABCDE, isRemovedChar]

theorem remove_abcde_xyz : remove_abcde "xyz" = "xyz" := by
  simp [remove_abcde, filterABCDE, isRemovedChar]
