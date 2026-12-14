-- v2.3：Array（持久向量）
def sumArr (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

def build (n : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [0:n] do
    a := a.push (i * i)
  return a

def showL (xs : List Nat) : String :=
  match xs with
  | [] => ""
  | x :: rest => (match rest with
    | [] => toString x
    | _ => toString x ++ "," ++ showL rest)

def showA (xs : Array Nat) : String := "#[" ++ showL xs.toList ++ "]"

def showB (b : Bool) : String := if b then "T" else "F"

def main : IO Unit := do
  let a := #[1, 2, 3]
  let b := Array.push a 4
  IO.println s!"{Array.size a} {Array.size b}"
  IO.println s!"{a[0]!} {b[3]!} {b[1]!}"
  let big := build 1000
  IO.println s!"{Array.size big} {big[999]!} {big[500]!} {sumArr big}"
  let c := Array.set! big 500 7
  IO.println s!"{c[500]!} {big[500]!}"
  let d := Array.pop (Array.pop big)
  IO.println s!"{Array.size d} {Array.back! d}"
  IO.println s!"{Array.foldl (fun acc x => acc + x) 0 (Array.map (fun x => x + 1) a)}"
  IO.println s!"{showA ((Array.range 10).filter (fun x => x % 2 == 0))}"
  IO.println s!"{showA a.reverse} {showA (a.append b)}"
  IO.println s!"{Array.getD a 10 42} {showB (Array.isEmpty (Array.mkEmpty 4 : Array Nat))} {showB a.isEmpty}"
  match a[1]? with
  | some v => IO.println s!"some {v}"
  | none => IO.println "none"
  match a[7]? with
  | some v => IO.println s!"some {v}"
  | none => IO.println "none"
  let names := #["x", "yy", "zzz"]
  for n in names do
    IO.println n
  IO.println s!"{showB (a.any (fun x => x == 2))} {showB (a.all (fun x => x < 3))}"
  let l := List.toArray [5, 6, 7]
  IO.println s!"{Array.size l} {l[2]!}"
  IO.println s!"{showA (big.take 3)} {showA (b.drop 2)} {showA (big.extract 2 5)}"
  IO.println s!"{showA (a.mapIdx (fun i x => i * x))}"
  IO.println s!"{showA (Array.replicate 3 9)}"
  IO.println s!"{Array.foldr (fun x acc => x + 10 * acc) 0 a}"
  match Array.find? (fun x => x > 1) a with
  | some v => IO.println s!"found {v}"
  | none => IO.println "nf"
