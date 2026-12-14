import Gen
partial def total (xs : List String) (acc : Nat) : Nat :=
  match xs with
  | List.nil => acc
  | List.cons h t => total t (acc + String.length h)
def main : IO Unit := do
  let keep := names 300
  let mut s := 0
  let mut i := 0
  while i < 3000 do
    s := s + total (names 100) 0
    i := i + 1
  IO.println (toString s)
  IO.println (toString (total keep 0))
