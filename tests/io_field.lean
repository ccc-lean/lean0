-- v2.3：欄位記法（x.f args）、(e).f、toString 依型別分派、do 區塊結尾的 match
structure Point where
  x : Nat
  y : Nat

def Point.norm1 (p : Point) : Nat := p.x + p.y

def Point.shift (d : Nat) (p : Point) : Point := Point.mk (p.x + d) (p.y + d)

def total (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0

def describe (o : Option Nat) : IO Unit := do
  IO.println "describe:"
  match o with
  | some v => IO.println s!"some {v}"
  | none => IO.println "none"

def collect (n : Nat) : Array String := Id.run do
  let mut out := #[]
  for i in [0:n] do
    if i % 2 == 0 then
      out := out.push s!"e{i}"
  return out

def main : IO Unit := do
  let p : Point := Point.mk 3 4
  IO.println s!"{p.x} {p.norm1} {(p.shift 10).norm1}"
  let xs := [1, 2, 3, 4]
  IO.println s!"{xs.length} {total xs} {(xs.map (fun x => x * 10)).length}"
  let s := "hello"
  IO.println s!"{s.length} {s} {true} {1 == 2}"
  IO.println (toString (xs.length == 4))
  let c := collect 7
  IO.println s!"{c.size} {c[0]!} {c[3]!}"
  let mut acc := #[]
  for w in c do
    acc := acc.push w.length
  IO.println s!"{acc.size} {acc.foldl (fun a b => a + b) 0}"
  describe (some 5)
  describe none
