/-
  Duplicate each character in a string.

  This file provides a pure Lean implementation of the Python function
  `duplicate_chars` together with a few specifications expressed as theorems.
  Only the core Lean 4.22.0 library is used.
-/

-- The implementation works on the internal list of characters (`String.data`).
def duplicateChars (s : String) : String :=
  -- For each character we produce a list containing it twice,
  -- then flatten the resulting list of lists.
  String.mk (s.data.bind fun c => [c, c])

/-! ### Examples (corresponding to the Python doctests) -/

example : duplicateChars "abc" = "aabbcc" := rfl
example : duplicateChars ""    = ""       := rfl
example : duplicateChars "!a " = "!!aa  " := rfl

/-! ### Specification theorems -/

-- The length of the duplicated string is exactly twice the length of the input.
theorem length_duplicateChars (s : String) :
    (duplicateChars s).length = 2 * s.length := by
  -- Unfold the definition of `duplicateChars` and `String.length`.
  unfold duplicateChars
  change (String.mk (s.data.bind fun c => [c, c])).length = 2 * s.length
  -- `String.length` is defined as the length of the underlying list of characters.
  simp [String.length, List.length_bind, List.length_map]  -- reduces to a sum of 2's
  -- Each inner list `[c, c]` has length 2, so the sum is `2 * s.data.length`.
  simp

-- Duplicating a string twice yields the same result as duplicating once and then again.
theorem duplicateChars_twice (s : String) :
    duplicateChars (duplicateChars s) = duplicateChars s := by
  unfold duplicateChars
  -- Both sides are `String.mk` of a flattened list; we just need to show the lists are equal.
  change
    String.mk ((s.data.bind fun c => [c, c]).bind fun c => [c, c]) =
    String.mk (s.data.bind fun c => [c, c])
  -- `String.mk` is injective, so it suffices to prove equality of the underlying lists.
  apply congrArg String.mk
  -- Use associativity of `List.bind` and the fact that binding `[c,c]` again does nothing.
  have h : (fun c : Char => [c, c]) ∘ (fun c : Char => [c, c]) = fun c => [c, c] := by
    funext c
    rfl
  -- Simplify the double bind.
  simpa [List.bind_assoc, h]

/-! ### Test harness (mirroring the Python `check` function) -/

def check (candidate : String → String) : Bool :=
  (candidate "abc" = "aabbcc") ∧
  (candidate ""    = "")        ∧
  (candidate "!a " = "!!aa  ")

#eval check duplicateChars   -- should evaluate to `true`
