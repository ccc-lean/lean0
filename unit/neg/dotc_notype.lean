inductive Tree where
  | leaf : Tree
def main : IO Unit := do
  let t := .leaf
  IO.println "x"
