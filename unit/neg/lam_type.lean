def main : IO Unit := do
  IO.println s!"{[1, 2].map (fun (x : String) => x.length)}"
