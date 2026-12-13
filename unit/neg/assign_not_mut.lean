def main : IO Unit := do
  let x := 1
  x := 2
  IO.println (toString x)
