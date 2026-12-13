class Area (a : Type) where
  area : a → Nat

open Area

structure Rect where
  w : Nat
  h : Nat

instance : Area Nat where
  area n := n * n

instance : Area Rect where
  area r := r.w * r.h

def total : Nat := area 3 + area (Rect.mk 2 5)

def main : Nat := total + area 4
