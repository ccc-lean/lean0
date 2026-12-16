def f1 (x : Nat) (y : Nat := 3) : Nat := x + y
def f2 (x : Nat) (b := true) : Nat := if b then x else 0
def h1 (x : Nat) {y : Nat} (_b := true) : Nat := x + y
#check @f1
#check @f2
#check @h1
#check f2 5
#check f1 2 4
theorem t1 : f1 2 = 5 := rfl
theorem t2 : f2 7 false = 0 := rfl
def g (n : Nat) (useFirst := true) (k : Nat := n + 1) : Nat := if useFirst then n else k
theorem t3 : g 4 false = 5 := rfl
#check @g
