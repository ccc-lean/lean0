def sum (xs : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return acc

def main : Nat := sum [1, 2, 3, 4] + sum []
