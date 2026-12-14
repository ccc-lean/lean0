-- v2.6：Nat 與 Int 混合運算時自動把 Nat 轉成 Int（真 Lean 會插入 ↑n）
def addI (i : Int) (n : Nat) : Int := i + n
def lessI (i : Int) (n : Nat) : Bool := n < i
def scale (k : Nat) (xs : List Int) : List Int := xs.map (fun (x : Int) => x * k)

def main : IO Unit := do
  let i : Int := -5
  let n : Nat := 3
  IO.println s!"{addI i n} {i * n} {n - i} {lessI i n} {i == n} {(n : Int) - 10}"
  IO.println s!"{scale 3 [1, -2, 4]} {n * i + 1} {i / n} {i % n} {decide (i <= n)}"
  let big : Nat := 12345678901234567890
  IO.println s!"{i + big} {big - (100 : Int)} {big == (12345678901234567890 : Int)}"
