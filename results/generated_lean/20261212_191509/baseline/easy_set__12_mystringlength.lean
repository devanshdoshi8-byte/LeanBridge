/-
  Implementation of a string length function with tests translated
  from the original Python specification.
  This file uses only the core Lean 4.22.0 standard library.
-/

-- The core function: returns the length of a string.
def myStringLength (s : String) : Nat :=
  s.length

-- Basic lemma: the length of "hello" is 5.
theorem length_hello : myStringLength "hello" = 5 := by
  simp [myStringLength]

-- Edge case lemma: the length of the empty string is 0.
theorem length_empty : myStringLength "" = 0 := by
  simp [myStringLength]

-- General lemma: `myStringLength` is just `String.length`.
theorem length_eq (s : String) : myStringLength s = s.length := rfl

-- A non‑trivial theorem that combines the above facts:
-- For any string `s`, the length of `s ++ "!"` is one more than the length of `s`.
theorem length_append_exclamation (s : String) :
    myStringLength (s ++ "!") = myStringLength s + 1 := by
  -- Use the definition of `myStringLength` and the standard lemma
  -- `String.length_append`.
  simp [myStringLength, String.length_append]

-- The following theorem demonstrates that the function is total
-- and respects the precondition (which is trivially satisfied in Lean).
theorem totality (s : String) : ∃ n : Nat, myStringLength s = n := by
  refine ⟨myStringLength s, rfl⟩

-- All theorems above are proved without any `sorry` or `admit`.
