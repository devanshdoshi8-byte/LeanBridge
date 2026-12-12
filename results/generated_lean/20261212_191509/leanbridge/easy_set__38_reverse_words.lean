namespace ReverseWords

/-- Convert a `String` to a list of its characters. -/
def toList (s : String) : List Char :=
  s.data

/-- Reverse a list of characters. -/
def rev (l : List Char) : List Char :=
  List.foldl (fun acc c => c :: acc) [] l

/-- Split a list of characters on the space character `' '` into a list of
    words (each word is a list of characters).  Consecutive spaces are
    treated as a single separator, and leading/trailing spaces are ignored. -/
def splitOnSpace : List Char → List (List Char)
  | [] => []
  | cs =>
    let rec aux (rest : List Char) (current : List Char) (acc : List (List Char)) : List (List Char) :=
      match rest with
      | [] =>
          if current.isEmpty then acc else acc ++ [current]
      | c :: cs' =>
          if c = ' ' then
            if current.isEmpty then
              aux cs' [] acc
            else
              aux cs' [] (acc ++ [current])
          else
            aux cs' (current ++ [c]) acc
    aux cs [] []

/-- Join a list of words (each a list of characters) with a single space
    between them. -/
def joinWithSpace : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: ws =>
      w ++ [' '] ++ joinWithSpace ws

/-- The main function: reverse each word in the input string, keeping
    the word order unchanged. -/
def reverseWords (s : String) : String :=
  let words := splitOnSpace (toList s)
  let revWords := words.map rev
  String.mk (joinWithSpace revWords)

/-  Theorems about the behaviour of `reverseWords`.  -/

/-- Reversing an empty string yields an empty string. -/
theorem reverseWords_empty : reverseWords "" = "" := by
  simp [reverseWords, splitOnSpace, joinWithSpace, rev, toList, String.mk]

/-- Reversing the words in `"hello world"` yields `"olleh dlrow"`. -/
theorem reverseWords_example : reverseWords "hello world" = "olleh dlrow" := by
  simp [reverseWords, splitOnSpace, joinWithSpace, rev, toList, String.mk]

end ReverseWords
