inductive Decl where
  | foo
  | bar

structure DR where
  d : Decl
  n : Nat

def pick (dr : DR) : Nat :=
  match dr with
  | DR.mk Decl.foo _ => 1
  | other => other.n

def mix (dr : DR) : Nat :=
  match dr with
  | DR.mk Decl.foo _ => 10
  | DR.mk _ m => m + 100

def main : IO Unit := do
  IO.println (toString (pick (DR.mk Decl.foo 7)))
  IO.println (toString (pick (DR.mk Decl.bar 7)))
  IO.println (toString (pick (DR.mk Decl.bar 42)))
  IO.println (toString (mix (DR.mk Decl.foo 7)))
  IO.println (toString (mix (DR.mk Decl.bar 7)))
