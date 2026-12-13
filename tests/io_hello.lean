def greet (name : String) : IO Unit := do
  IO.println ("hello " ++ name)

def square (n : Nat) : Nat := n * n

def main : IO Unit := do
  greet "world"
  let s := square 4
  IO.println (toString s)
  let t ← pure (s + 1)
  IO.println (toString t)
