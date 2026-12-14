-- v2.8：小整數乘法溢位要轉成大整數（之前 2^40 * 2^40 會得到 0）
def pow2 (k : Nat) : Nat := 2 ^ k

def main : IO Unit := do
  let a := 1099511627776
  IO.println (a * a)
  IO.println (pow2 31 * pow2 31)
  IO.println (pow2 32 * pow2 31)
  IO.println (pow2 61 * 2)
  IO.println (pow2 62 * 1)
  IO.println (4611686018427387903 * 4611686018427387903)
  IO.println (3037000500 * 3037000500 * 7)
  IO.println ((List.range 25).foldl (fun acc i => acc * (i + 1)) 1)
  IO.println (12345678901 * 98765432109 % 1000000007)
