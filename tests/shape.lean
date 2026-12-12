inductive Shape where
  | circle (r : Nat)
  | rect (w : Nat) (h : Nat)
  deriving Inhabited

def area (s : Shape) : Nat :=
  match s with
  | Shape.circle r => 3 * r * r
  | Shape.rect w h => w * h

def main : Nat := area (Shape.rect 4 5) + area (Shape.circle 2)
