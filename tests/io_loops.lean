def sumTo (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0:n] do
    acc := acc + i
  return acc

def main : IO Unit := do
  IO.println (toString (sumTo 10))
  let mut total := 1
  for k in [1:4] do
    total := total * k
  IO.println (toString total)
