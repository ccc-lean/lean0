structure P where
  name : String
  n : Nat

def anyName (xs : List String) (p : P) : Bool := xs.any (fun k => k == p.name)

def bump (xs : List Nat) (p : P) : List Nat := xs.map (fun x => x + p.n)

def main : IO Unit := do
  IO.println (toString (anyName ["a", "b"] (P.mk "b" 1)))
  IO.println (toString (anyName ["a", "c"] (P.mk "b" 1)))
  IO.println (toString (bump [1, 2, 3] (P.mk "z" 10)))
