-- v3.2：唯一引用的 Array／String 就地更新（IR 後端在 ruolean 上若退回複製會變成 O(n²) 而逾時）；
-- 共用的值不可被改到
partial def fill (a : Array Nat) (i : Nat) (n : Nat) : Array Nat :=
  if i < n then fill (a.set! i (i * 2)) (i + 1) n else a

partial def sumA (a : Array Nat) (i : Nat) (acc : Nat) : Nat :=
  if i < a.size then sumA a (i + 1) (acc + a[i]!) else acc

partial def build (a : Array Nat) (i : Nat) (n : Nat) : Array Nat :=
  if i < n then build (a.push i) (i + 1) n else a

partial def rep (s : String) (i : Nat) : String :=
  if i == 0 then s else rep (s ++ "ab") (i - 1)

def main : IO Unit := do
  let a := build #[] 0 200000
  let b := fill a 0 200000
  IO.println (toString (sumA b 0 0))
  -- a 與 b 是不同的陣列：fill 不能改到 a
  IO.println (toString (a[7]!) ++ " " ++ toString (b[7]!))
  let c := #[1, 2, 3]
  let d := c.set! 0 99
  IO.println (toString c ++ " " ++ toString d)
  let s := rep "" 100000
  IO.println (toString s.length)
  let t := "xy"
  let u := t ++ "z"
  IO.println (t ++ " " ++ u)
