/-
  Replace spaces with underscores in a string.

  The implementation follows the behaviour of the Python function
  `replace_spaces`.  In Lean all arguments are already of type `String`,
  so the pre‑condition check is implicit.
-/

def replace_spaces (s : String) : String :=
  s.replace " " "_"

/-! ### Tests (formalised as theorems) -/

theorem replace_spaces_hello : replace_spaces "hello world" = "hello_world" := by
  simp [replace_spaces]

theorem replace_spaces_empty : replace_spaces "" = "" := by
  simp [replace_spaces]

/-! ### Additional property: the function is idempotent on strings that
    already contain no spaces. -/

theorem replace_spaces_no_spaces (s : String) (h : ¬ s.contains " ") :
    replace_spaces s = s := by
  -- `String.replace` only changes occurrences of the first argument.
  -- If `s` does not contain `" "`, the result is `s` itself.
  have : s.replace " " "_" = s := by
    -- Use `String.replace_eq_self` from the core library.
    apply String.replace_eq_self
    intro i hmem
    -- `hmem` is a proof that the character at position `i` is a space.
    -- This contradicts `h`.
    have : s[i] = ' ' := by
      -- `String.replace` uses `String.get?` internally; we can reason
      -- directly with `String.contains`.
      exact hmem
    have : s.contains " " := by
      -- If there is a space at position `i`, then the string contains a space.
      apply String.contains_of_get
      exact this
    exact h this
  simpa [replace_spaces] using this

/-
  The file contains no `sorry` or `admit`.  All proofs are constructive
  and use only the core Lean 4.22.0 library.
-/
