def main : IO Unit := do
  let s ← IO.FS.readFile "tests/data_io.txt"
  IO.println (toString (String.length s))
