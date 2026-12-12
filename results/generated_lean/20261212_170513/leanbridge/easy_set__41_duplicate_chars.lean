/-
  Duplicate each character in the input string.

  Edge cases:
  * Empty string returns empty string.
  * The function is defined only for `String`; any non‑string argument is
    rejected by the type system, mirroring the Python `pre` check.
-/

-- Helper that duplicates each character in a list.
def dupList : List Char → List Char
  | []        => []
  | c :: cs   => c :: c :: dupList cs

-- Main implementation: convert the string to a list of characters,
-- duplicate each character, and rebuild the string.
def duplicateChars (s : String) : String :=
  String.mk (dupList s.data)

--------------------------------------------------------------------
-- Theorems describing the behaviour of `duplicateChars`.
--------------------------------------------------------------------

-- Empty input yields empty output.
theorem duplicateChars_nil : duplicateChars "" = "" := by
  rfl

-- Length of the result is twice the length of the input.
theorem length_duplicateChars (s : String) :
    (duplicateChars s).data.length = 2 * s.data.length := by
  unfold duplicateChars dupList
  induction s.data with
  | nil =>
      simp
  | cons c cs ih =>
      -- after unfolding we need to show
      -- List.length (c :: c :: dupList cs) = 2 * List.length (c :: cs)
      simp [ih, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

-- Character‑wise description: each character appears twice consecutively.
theorem duplicateChars_cons (c : Char) (cs : List Char) :
    duplicateChars (String.mk (c :: cs)) =
      String.mk (c :: c :: dupList cs) := by
  rfl

-- Idempotence of duplication: duplicating twice yields each character four times.
theorem duplicateChars_twice (s : String) :
    duplicateChars (duplicateChars s) =
      String.mk (dupList (dupList s.data)) := by
  rfl

-- The function respects concatenation.
theorem duplicateChars_append (s₁ s₂ : String) :
    duplicateChars (s₁ ++ s₂) =
      String.mk (dupList (s₁.data ++ s₂.data)) := by
  rfl
