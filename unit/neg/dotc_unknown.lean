inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree
def main : IO Unit := do
  let t : Tree := .branch
  IO.println "x"
