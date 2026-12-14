-- v2.10 abbrev：型別別名與簡短定義；(f x) y 括號套用
abbrev Name := String
abbrev Scores := List Nat

abbrev double (n : Nat) : Nat := 2 * n

def total (xs : Scores) : Nat := xs.foldl (· + ·) 0

def greet (n : Name) : String := "hi " ++ n

def add3 (a b c : Nat) : Nat := a + b + c

def main : IO Unit := do
  IO.println (greet "lean")
  IO.println (toString (total [1, 2, 3, 4]))
  IO.println (toString (double 21))
  IO.println (toString ((add3 1) 2 3))
  IO.println (toString ((add3 1 2) 10))
  IO.println (toString ((fun x => x * x) 7))
