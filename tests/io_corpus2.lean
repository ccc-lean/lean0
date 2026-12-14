-- 結構、實例、namespace、deriving
structure Point where
  x : Int
  y : Int
deriving Repr, BEq

namespace Point
def add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
def norm1 (p : Point) : Nat := p.x.natAbs + p.y.natAbs
end Point

instance : ToString Point where
  toString p := s!"({p.x}, {p.y})"

instance : Add Point := ⟨Point.add⟩

def main : IO Unit := do
  let p : Point := { x := 1, y := -2 }
  let q := Point.mk 3 4
  IO.println (p + q)
  IO.println (p.add q).norm1
  IO.println (p == q)
  IO.println (p == { x := 1, y := -2 })
