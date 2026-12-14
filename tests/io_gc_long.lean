-- v2.2：長跑配置測試。每一輪建立並丟棄一串 List 與字串，
-- 總配置量遠大於存活量；開 GC 時記憶體峰值應有界（bootstrap 檢查 peak）。
partial def build (n : Nat) (acc : List Nat) : List Nat :=
  if n == 0 then acc else build (n - 1) (List.cons n acc)

partial def sumL (xs : List Nat) (acc : Nat) : Nat :=
  match xs with
  | List.nil => acc
  | List.cons h t => sumL t (acc + h)

def label (i : Nat) : String := "round-" ++ toString i

def churn (rounds : Nat) : Nat := Id.run do
  let mut total := 0
  let mut i := 0
  while i < rounds do
    let xs := build 200 List.nil
    let s := label i
    total := total + sumL xs 0 + String.length s
    i := i + 1
  return total

def main : IO Unit := do
  IO.println (toString (churn 100000))
  let mut keep := build 1000 List.nil
  let mut k := 0
  while k < 50 do
    keep := List.map (fun x => x + 1) keep
    k := k + 1
  IO.println (toString (sumL keep 0))
