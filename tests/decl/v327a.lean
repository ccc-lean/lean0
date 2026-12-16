-- v3.27：fun | 分支、舊式 `.` 佔位符號、specialize、clear、erw、tactic 的 if、haveI
def fb : Bool → Nat := fun | true => 1 | false => 0
def fb2 : Nat → Bool → Nat := fun | 0, _ => 0 | n + 1, b => if b then n else n + 2
def imp2 : Bool → Bool → Prop := (. → .)
def add2 : Nat → Nat → Nat := (. + .)
theorem sp1 (p q : Prop) (hp : p) (h : p → q) : q := by
  specialize h hp
  exact h
theorem cl1 (a b : Nat) (h : a = 0) (_h2 : b = 0) : a = 0 := by
  clear _h2
  exact h
theorem er1 (a b : Nat) (h : a = b) : a + 0 = b := by
  erw [h]
  rfl
theorem if1 (n : Nat) : n = n := by
  if h : n = 0 then
    rfl
  else
    exact rfl
theorem hi1 : (default : Nat) = 0 := by
  haveI : Inhabited Nat := ⟨0⟩
  rfl
-- 結構 eta、Nat.zero 與字面 0、具名引數的相依、variable 不誤納入 ∀ 綁定名
def pmap (f : α → γ) (g : β → δ) (x : α × β) : γ × δ := (f x.1, g x.2)
theorem pm1 (f : α → γ) (g : β → δ) (x : α × β) : (pmap f g x).1 = f x.1 := rfl
theorem pe1 (x : Nat × Nat) : x = (x.1, x.2) := rfl
theorem z1 : Nat.zero = 0 := rfl
theorem z2 : (instOfNatNat 0).ofNat = 0 := rfl
section
variable {a b : Prop}
theorem vi1 : ∀ (a : Nat), a = a := fun _ => rfl
end
-- simp 引理前處理只用 reducible 展開（≤ 不會被拆成蘊涵）
namespace B327
def le (a b : Bool) : Prop := a = true → b = true
instance : LE Bool := ⟨le⟩
theorem false_le (x : Bool) : false ≤ x := fun h => nomatch h
theorem true_eq (b : Bool) : (true = b) = (b = true) := by cases b <;> simp
end B327
theorem si1 (x : Bool) (h : x = true) : (false ≤ x) ∧ (true = x) := by
  simp only [B327.false_le, B327.true_eq, true_and]
  exact h
#check @fb
#check fb2
#check imp2
#check sp1
#check if1
