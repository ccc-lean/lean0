def a : String := r"a\nb"

def b : String := r#"say "hi""#

def «hello world» : Nat := 42

def main : Nat :=
  (if a == "a\\nb" then 1 else 0)
  + (if b == "say \"hi\"" then 10 else 0)
  + «hello world»
