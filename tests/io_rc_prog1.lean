structure Point where
  x : Int
  y : Int
deriving Repr

def Point.add (p q : Point) : Point := { x := p.x + q.x, y := p.y + q.y }

instance : ToString Point where
  toString p := s!"({p.x}, {p.y})"

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

def Shape.area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h

def classify (n : Int) : String :=
  if n < 0 then "neg" else if n == 0 then "zero" else "pos"

def sumList (xs : List Nat) : Nat := xs.foldl (· + ·) 0

def wordFreq (s : String) : List (String × Nat) :=
  let ws := s.splitOn " "
  ws.foldl (fun acc w =>
    match acc.find? (fun p => p.1 == w) with
    | some _ => acc.map (fun p => if p.1 == w then (p.1, p.2 + 1) else p)
    | none => acc ++ [(w, 1)]) []

def main : IO Unit := do
  let p := Point.add ⟨1, 2⟩ ⟨3, -5⟩
  IO.println p
  IO.println (toString ([Shape.circle 2, .rect 3 4].map Shape.area))
  IO.println (classify (-3) ++ " " ++ classify 0 ++ " " ++ classify 7)
  IO.println (sumList (List.range 101))
  for (w, n) in wordFreq "a b a c b a" do
    IO.println s!"{w}: {n}"
  let arr := #[5, 3, 8, 1]
  IO.println (arr.qsort (· < ·))
  let mut total := 0
  for i in [0:10] do
    if i % 3 == 0 then continue
    total := total + i
  IO.println total
  let opt : Option Nat := [1,2,3].find? (· > 1)
  match opt with
  | some v => IO.println s!"found {v}"
  | none => IO.println "none"
  IO.println (String.join ["x", "y", "z"])
  IO.println ("hello".toUpper)
  IO.println ((List.range 5).reverse)
  IO.println (s!"{(1.5 : Float) * 2}")
