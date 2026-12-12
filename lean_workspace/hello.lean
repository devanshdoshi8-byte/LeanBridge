def double (n : Nat) : Nat :=
  n + n

theorem double_is_twice (n : Nat) : double n = 2 * n := by
  unfold double
  omega
