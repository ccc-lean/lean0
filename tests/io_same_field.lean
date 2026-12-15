structure A where
  q : Nat
  nv : Nat
structure B where
  nv : String
  a : A
def g (b : B) : Nat := b.a.nv
def k (b : B) : String := b.nv
def main : IO Unit := do
  let b := B.mk "hi" (A.mk 1 2)
  IO.println (g b)
  IO.println (k b)
  IO.println b.a.nv
  IO.println ([b].map (·.nv))
  IO.println ([b].map (fun x => x.a.q))
