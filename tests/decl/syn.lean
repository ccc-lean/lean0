universe u v
def f1 {α : Type u} (x : α) : α := x
def g1 := @f1.{0} Nat 3
def g2 := f1 (α := Nat) 3
theorem t1.{w} {α : Sort w} (a : α) : a = a := rfl
def g3 (x : Nat) := (x + 1).succ
def g4 : List Nat := [1,2].map (· + 1)
def g5 (l : List Nat) := l |>.map (fun x => x) |>.length
def g6 (l : List Nat) := l |>.map Nat.succ |>.length
def g7 := Nat.succ <| Nat.succ <| 3
def g8 := 3 |> Nat.succ |> Nat.succ
def g9 (n : Nat) := Nat.add n <| 1
def h1.{w} (α : Sort w) (a : α) : α := a
def h2 (a b : Nat) : Nat := a - b
def h3 := h2 (b := 1) (a := 5)
def g10 (n : Nat) := Nat.add n 1
def g12 := Nat.sub 5 1
#check @t1
#check @h1
#check g3
