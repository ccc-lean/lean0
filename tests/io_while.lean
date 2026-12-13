def fibPair (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    let t := a + b
    a := b
    b := t + 0 * i
  return a

def collatzSteps (start : Nat) : Nat := Id.run do
  let mut n := start
  let mut steps := 0
  while n > 1 do
    n := if n % 2 == 0 then n / 2 else 3 * n + 1
    steps := steps + 1
  return steps

def main : IO Unit := do
  IO.println (toString (fibPair 10))
  IO.println (toString (collatzSteps 6))
  let mut k := 3
  while k > 0 do
    IO.println (toString k)
    k := k - 1
