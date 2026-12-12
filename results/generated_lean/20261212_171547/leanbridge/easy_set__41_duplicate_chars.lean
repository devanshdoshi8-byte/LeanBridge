def duplicateChars (s : String) : String :=
  String.mk (s.data.flatMap (fun c => [c, c]))

lemma length_flatMap_two (l : List Char) :
    (l.flatMap (fun c => [c, c])).length = 2 * l.length := by
  induction l with
  | nil =>
      rfl
  | cons c cs ih =>
      simp [List.flatMap, ih, List.length_append, Nat.mul_succ,
            Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem length_duplicate (s : String) :
    (duplicateChars s).length = 2 * s.length := by
  unfold duplicateChars
  change (s.data.flatMap (fun c => [c, c])).length = 2 * s.data.length
  simpa using length_flatMap_two s.data

theorem duplicate_empty : duplicateChars "" = "" := by
  unfold duplicateChars
  simp
