/-
  Reverse each word in a string while preserving the word order.
  The implementation uses only the Lean 4 core library.
-/

namespace ReverseWords

/-- Reverse each word in the input string, keeping the word order unchanged. -/
def reverseWords (s : String) : String :=
  s.splitOn " " |>.map String.reverse |>.join " "

/-- The function preserves the empty string. -/
theorem reverseWords_empty : reverseWords "" = "" := by
  simp [reverseWords]

/-- The function correctly reverses the words in "hello world". -/
theorem reverseWords_hello_world : reverseWords "hello world" = "olleh dlrow" := by
  simp [reverseWords]

/-- The function correctly reverses the words in "lean is great". -/
theorem reverseWords_lean_is_great :
    reverseWords "lean is great" = "nael si taerg" := by
  simp [reverseWords]

end ReverseWords
