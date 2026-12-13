class Area (a : Type) where
  area : a → Nat

structure Rect where
  w : Nat
  h : Nat

open Area

instance : Area Nat where
  area n := n * n

instance : Area Rect where
  area r := r.w * r.h

def double [Area a] (x : a) : Nat := area x + area x

def total : Nat := double 3 + double (Rect.mk 2 5)

def main : IO Unit := do
  IO.println (toString total)
