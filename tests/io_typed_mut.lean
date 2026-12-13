def main : IO Unit := do
  let mut s : Nat := 0
  s := s + 4
  IO.println (toString s)
