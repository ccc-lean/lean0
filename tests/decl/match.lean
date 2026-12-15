-- v3.10：match 與等式風格的 def，編成跟真 Lean 一樣的 matcher（f.match_N + casesOn／dite）
def pred : Nat → Nat
  | 0 => 0
  | n+1 => n
def isZ (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ => false
def hd (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: _ => x
def swap : Nat × Nat → Nat × Nat
  | (a, b) => (b, a)
def both : Nat → Nat → Nat
  | 0, m => m
  | n+1, 0 => n
  | n+1, m+1 => n + m
def lst : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: _ => x + y
def opt (o : Option (Nat × Nat)) : Nat :=
  match o with
  | none => 0
  | some (a, b) => a + b
def len {α : Type u} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: _ => 1
theorem zz (n : Nat) : n + 0 = n :=
  match n with
  | 0 => rfl
  | _+1 => rfl
def fstOr (p : Option (Nat × Nat)) (d : Nat) : Nat :=
  match p, d with
  | some (a, _), _ => a
  | none, e => e
def two : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 3
def len2 (α : Type) (xs : List α) (ys : List α) : Nat :=
  (match xs with
   | [] => 0
   | _ :: _ => 1) + (match ys with
   | [] => 0
   | _ :: _ => 1)
def tw (n : Nat) : Bool := match n with
  | 0 => true
  | _ => false
def isSome' (o : Option Nat) : Bool :=
  match o with
  | some _ => true
  | none => false
def bnot : Bool → Bool
  | true => false
  | false => true
#check pred
#check both
#check lst
#check len
#check zz
#check fstOr
#check two
#check bnot
#check pred.match_1
#check both.match_1
#check len.match_1
#check zz.match_1_1
#check fstOr.match_1
#check two.match_1
#check bnot.match_1
#check pred 5
#check fun (n : Nat) => match n with
  | 0 => 1
  | k+1 => k
