def f (n : Nat) : Nat := Id.run do
  let s := 0
  if n > 1 then
    s := 5
  return s
def main : Nat := f 3
