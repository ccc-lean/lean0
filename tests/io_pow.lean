-- v2.8：^ 運算子（右結合，優先於 *），依底數型別派送 Nat／Int／Float
def main : IO Unit := do
  IO.println (2 ^ 10)
  IO.println (2 ^ 3 ^ 2)
  IO.println (3 * 2 ^ 4 + 1)
  IO.println (2 ^ 100)
  let n : Nat := 7
  IO.println (n ^ 0)
  let i : Int := -3
  IO.println (i ^ 3)
  IO.println (i ^ 4)
  let x : Float := 2.0
  IO.println (x ^ 0.5)
  IO.println ((List.range 6).map (· ^ 2))
