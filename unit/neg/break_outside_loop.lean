def f (n : Nat) : Nat := Id.run do
  let mut s := n
  break
  return s
def main : IO Unit := IO.println (toString (f 1))
