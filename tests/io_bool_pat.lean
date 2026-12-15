-- true/false 在樣式中是建構子，不是變數（頂層、tuple、建構子參數）
inductive X where
  | a (n : String) (b : Bool)
  | c
def f (x : X) : String :=
  match x with
  | X.a n false => n
  | _ => "other"
def g (b : Bool) : String :=
  match b with
  | true => "T"
  | false => "F"
def h (p : Bool × Nat) : Nat :=
  match p with
  | (false, n) => n
  | (true, n) => n + 100
def main : IO Unit :=
  IO.println (g true ++ g false ++ " " ++ toString (h (true, 1)) ++ " " ++ toString (h (false, 2))
    ++ " " ++ f (X.a "yes" true) ++ " " ++ f (X.a "no" false) ++ " " ++ f X.c)
