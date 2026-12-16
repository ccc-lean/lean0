structure B2 where
  f : Nat → Nat
  g : Unit → Nat
  h : (n : Nat) → Fin (n+1)
structure Box where
  mk ::
  fn : Unit → Nat
