def greet (n : Nat) : Nat := n * 2

def main : IO Unit := do
  IO.println s!"hello, {greet 21}!"
