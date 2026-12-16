def h (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => h k n + 1
def g : Nat → Nat → Nat
  | a, 0 => a
  | a, b + 1 => g a b + 1
def ln : List Nat → Nat
  | [] => 0
  | _ :: xs => ln xs + 1
def w : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => w n + w (n + 1)
def isZ : Nat → Bool
  | 0 => true
  | _ + 1 => false
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def app : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: app xs ys
def sum2 : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: r => x + y + sum2 r
def neg : Bool → Bool
  | true => false
  | false => true
def dbl (n : Nat) : Nat := n + n
#check @h.eq_1
#check @h.eq_2
#check @g.eq_1
#check @g.eq_2
#check @ln.eq_1
#check @ln.eq_2
#check @w.eq_1
#check @w.eq_2
#check @w.eq_3
#check @isZ.eq_1
#check @isZ.eq_2
#check @fact.eq_1
#check @fact.eq_2
#check @app.eq_1
#check @app.eq_2
#check @sum2.eq_1
#check @sum2.eq_2
#check @sum2.eq_3
#check @neg.eq_1
#check @neg.eq_2
#check @dbl.eq_1
