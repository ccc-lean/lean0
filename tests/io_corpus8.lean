-- mutual 遞迴、Nat.fold、zip
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

def fibs (n : Nat) : List Nat := Id.run do
  let mut a := 0
  let mut b := 1
  let mut out := []
  for _ in [0:n] do
    out := a :: out
    (a, b) := (b, a + b)
  return out.reverse

def main : IO Unit := do
  IO.println (isEven 10, isOdd 7)
  IO.println (fibs 10)
  IO.println ((fibs 5).zip ["a", "b", "c"])
  IO.println ((List.range 5).map (· * 2) |>.sum)
