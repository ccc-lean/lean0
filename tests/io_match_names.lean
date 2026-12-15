-- v3.6 回歸測試：list 樣式在不同列重複使用（甚至交換）變數名稱時，綁定不能互相覆寫
def f (xs : List Nat) : String :=
  match xs with
  | [x] => "one " ++ toString x
  | [x, y] => "two " ++ toString x ++ toString y
  | [a, x, y] => "three " ++ toString a ++ toString x ++ toString y
  | _ => "other"

def g (xs : List Nat) : Nat :=
  match xs with
  | [x, y] => x * 10 + y
  | [y, x, a] => y * 100 + x * 10 + a
  | _ => 0

def main : IO Unit := IO.println (f [1] ++ ", " ++ f [1, 2] ++ ", " ++ f [1, 2, 3] ++ ", " ++ f [] ++ ", " ++ toString (g [4, 5]) ++ ", " ++ toString (g [1, 2, 3]))
