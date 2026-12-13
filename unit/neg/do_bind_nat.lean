def bad (x : Nat) : Option Nat := do
  let y ← x;
  return y
def main : Nat := 0
