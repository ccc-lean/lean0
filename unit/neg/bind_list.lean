-- ← 只支援 Option、Except：List 上的 ← 要報錯
def f (xs : List Nat) : Option Nat := do
  let x ← xs
  pure x
def main : IO Unit := IO.println (f [1])
