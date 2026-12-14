structure Point where
  x : Nat
  y : Nat

structure Cfg where
  name : String
  size : Nat
  ratio : Float

def origin : Point := { x := 0, y := 0 }
def shift (p : Point) (d : Nat) : Point := { p with x := p.x + d }
def mkCfg (n : String) : Cfg := { name := n, size := 3, ratio := 0.5 }
def showP (p : Point) : String := s!"({p.x}, {p.y})"
def sumPts (ps : List Point) : Nat := ps.foldl (fun acc p => acc + p.x + p.y) 0

def main : IO Unit := do
  IO.println (showP origin)
  IO.println (showP (shift { x := 1, y := 2 } 10))
  let c := mkCfg "demo"
  let c2 := { c with size := c.size * 2, name := "big" }
  IO.println s!"{c2.name} {c2.size} {c2.ratio}"
  IO.println (toString (sumPts [{ x := 1, y := 2 }, { y := 5, x := 4 }]))
  let p : Point := { x := 7
                     y := 8 }
  IO.println (showP p)
