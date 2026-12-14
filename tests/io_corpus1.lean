-- 單字統計：for 迴圈、let mut、splitOn、Option
def countWords (s : String) : Nat := Id.run do
  let mut n := 0
  for w in s.splitOn " " do
    if w != "" then
      n := n + 1
  return n

def parseNums (s : String) : List Nat :=
  (s.splitOn ",").filterMap (fun t => (t.replace " " "").toNat?)

def main : IO Unit := do
  IO.println (countWords "the quick  brown fox")
  let xs := parseNums "1, 2, x, 30"
  IO.println xs
  IO.println (xs.foldl (· + ·) 0)
  match xs.head? with
  | some h => IO.println s!"head = {h}"
  | none => IO.println "empty"
  if let some m := xs.getLast? then
    IO.println s!"last = {m}"
