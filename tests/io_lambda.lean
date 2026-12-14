-- v2.6：(· op ·) 簡寫、lambda 參數型別標註、樣式 lambda
def apply2 (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

def main : IO Unit := do
  let xs := [3, 1, 2]
  IO.println s!"{xs.map (· * 10)} {xs.filter (· > 1)} {apply2 (· + ·) 4 5} {apply2 (· - ·) 9 2}"
  IO.println s!"{xs.map (fun (x : Nat) => x + 1)} {[1.5, 2].map (fun (x : Float) => x * 2)}"
  let ps := [(1, "a"), (2, "b"), (3, "c")]
  IO.println s!"{ps.map (fun (n, s) => s ++ toString n)} {ps.foldl (fun acc (n, _) => acc + n) 0}"
  let is : List Int := [-1, 2, -3]
  IO.println s!"{is.map (fun (i : Int) => i * i)} {is.foldl (fun (a : Int) (b : Int) => a + b) 0}"
  IO.println s!"{["ab", "c"].map (·.length)}"
