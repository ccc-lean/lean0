def x : Nat := 7

def main : IO Unit := do
  IO.println s!"x = {x}, x+1 = {x + 1}!"
