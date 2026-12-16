-- v3.13：syntax／macro_rules／macro（樣板形式：右手邊是 `(…)，$x 換成引數）
macro "twice" x:term:max : term => `($x + $x)
syntax "dbl" term:max : term
macro_rules
  | `(dbl $x) => `($x * 2)
syntax:65 term:65 " ⊞ " term:66 : term
macro_rules
  | `($a ⊞ $b) => `($a + $b + 1)
macro:70 "sq" "(" x:term ")" : term => `($x * $x)
notation "⟪" a "⟫" => twice a
def u1 : Nat := twice 3
def u2 : Nat := dbl 5
def u3 : Nat := 1 ⊞ 2 ⊞ 3
def u4 : Nat := sq (2 + 1)
def u5 (n : Nat) : Nat := sq (dbl n) + ⟪n⟫
#check twice 3
#check dbl (1 + 2)
#check 1 ⊞ 2 ⊞ 3
#check fun (n : Nat) => sq (dbl n) + ⟪n⟫
syntax (name := tripleStx) "triple" term:max : term
macro_rules
  | `(triple $x) => `($x * 3)
def u6 : Nat := triple 4
#check triple 4
