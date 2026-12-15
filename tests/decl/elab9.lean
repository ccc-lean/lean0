def s1 (n : Nat) : { x : Nat // x = n } := ⟨n, rfl⟩
def s2 (v : { x : Nat // x > 0 }) : Nat := v.val + 1
def s3 : { x // x = 3 } := ⟨3, rfl⟩
def l1 (h : Nat × Nat) : Nat := let ⟨x, y⟩ := h; x + y
def l2 : Nat × Nat → Nat := fun ⟨a, b⟩ => a * b
def w1 : Nat × Nat where
  fst := 1
  snd := 2
noncomputable def g3 (p : Nat → Prop) (q : p 1) : {x // p x} := Classical.choice ⟨⟨1, q⟩⟩
noncomputable def f2 {α : Sort u} (p : α → Prop) (x : α) (h : p x) : {x // p x} := Classical.choice ⟨⟨x, h⟩⟩
def g4 (n : Nat) (_h : n > 0) : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
def g5 (n : Nat) : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
#check @s3
#check fun (v : { x : Nat // x > 0 }) => v.property
#check @g4
