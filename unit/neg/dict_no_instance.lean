class Area (a : Type) where
  area : a → Nat

open Area

instance : Area Nat where
  area n := n * n

def double [Area a] (x : a) : Nat := area x + area x

def main : Nat := double true
