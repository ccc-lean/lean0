class Shape (α : Type) where
  area : α → Float
  name : α → String

structure Circle where
  r : Float

structure Square where
  s : Float

instance : Shape Circle where
  area c := 3.0 * c.r * c.r
  name _ := "circle"

instance : Shape Square where
  area q := q.s * q.s
  name _ := "square"

def describe [Shape α] (x : α) : String := s!"{Shape.name x}: {Shape.area x}"

structure Config where
  width : Nat := 80
  verbose : Bool := false
  name : String := "app"

def parseKV (s : String) : Except String (String × String) :=
  match s.splitOn "=" with
  | [k, v] => .ok (k.trimAscii.toString, v.trimAscii.toString)
  | _ => .error s!"bad line: {s}"

def parseAll (ls : List String) : Except String (List (String × String)) := do
  let mut out := []
  for l in ls do
    let kv ← parseKV l
    out := out ++ [kv]
  return out

def safeDiv (a b : Nat) : Option Nat := if b == 0 then none else some (a / b)

def chain (a b c : Nat) : Option Nat := do
  let x ← safeDiv a b
  let y ← safeDiv x c
  pure (x + y)

def histogram (xs : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut h := Array.replicate n 0
  for x in xs do
    if x < n then
      h := h.set! x (h[x]! + 1)
  return h

def main : IO Unit := do
  IO.println (describe (Circle.mk 1.0))
  IO.println (describe (Square.mk 2.0))
  let c : Config := { width := 100 }
  IO.println s!"{c.width} {c.verbose} {c.name}"
  let c2 := { c with verbose := true }
  IO.println s!"{c2.width} {c2.verbose}"
  match parseAll ["a = 1", "b=2"] with
  | .ok kvs => IO.println kvs
  | .error e => IO.println e
  match parseAll ["a = 1", "oops"] with
  | .ok kvs => IO.println kvs
  | .error e => IO.println e
  IO.println [chain 100 5 2, chain 1 0 2, chain 10 2 0]
  IO.println (histogram #[1, 2, 2, 3, 3, 3, 9] 5)
  let words := "the quick brown fox".splitOn " "
  IO.println (words.map String.length)
  IO.println (words.filter (·.startsWith "b"))
  IO.println ("Hello World".toLower.replace "o" "0")
  IO.println ((List.range 10).foldr (fun x acc => if x % 2 == 0 then x :: acc else acc) [])
  IO.println (String.intercalate ", " (words.reverse))
  IO.println ("abc".toList.reverse |> String.ofList)
  let a := #[1, 2, 3].push 4
  IO.println s!"{a.size} {a.toList} {a.map (· * 10)}"
  IO.println (a.foldl (· + ·) 0)
