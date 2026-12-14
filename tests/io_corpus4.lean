-- Array 與 while、範圍迴圈
def sieve (n : Nat) : Array Bool := Id.run do
  let mut a := Array.replicate (n + 1) true
  a := a.set! 0 false
  a := a.set! 1 false
  for i in [2:n+1] do
    if a[i]! then
      let mut j := i * i
      while j ≤ n do
        a := a.set! j false
        j := j + i
  return a

def main : IO Unit := do
  let a := sieve 50
  let ps := (List.range 51).filter (fun i => a[i]!)
  IO.println ps
  IO.println ps.length
