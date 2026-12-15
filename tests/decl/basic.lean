def double (n : Nat) : Nat := n + n
#check double
#check double 3
theorem double_eq (n : Nat) : double n = n + n := rfl
#check double_eq
def compose {α β γ : Type} (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)
#check @compose
#check compose double double
abbrev MyNat := Nat
def five : MyNat := 5
#check five
#check five + 1
def idf {α : Sort _} (a : α) : α := a
#check @idf
def addAll (xs : List Nat) : Nat := xs.foldl (· + ·) 0
#check addAll
example : double 2 = 4 := rfl
theorem two_le (n : Nat) : n ≤ double n + 2 :=
  Nat.le_add_right_of_le (Nat.le_add_left n n)
#check two_le
def sumSq {α : Type} [Add α] [Mul α] (a b : α) : α := a * a + b * b
#check @sumSq
#check sumSq 2 3
def pairUp (x : Nat) := (x, x + 1)
#check pairUp
#check (pairUp 3).1
