-- v3.24：rw [定義名] 用 f.eq_1、unfold／rw 只在 import all 才看得到本體的定義（讀 .olean.private）、投影函式的欄位記號
theorem r1 (n : Nat) (h : n.isPowerOfTwo) : n.isPowerOfTwo := by
  unfold Nat.isPowerOfTwo
  exact h
theorem r2 (n : Nat) (h : n.isPowerOfTwo) : n.isPowerOfTwo := by
  rw [Nat.isPowerOfTwo]
  exact h
def Cop (m n : Nat) : Prop := m + n = n + m
theorem r3 (n : Nat) : Cop n 1 := by
  rw [Cop, Nat.add_comm]
def dbl (n : Nat) : Nat := n + n
theorem r4 (n : Nat) : dbl n = n + n := by
  rw [dbl]
theorem r5 (n : Nat) (h : dbl n = 4) : n + n = 4 := by
  rw [dbl] at h
  exact h
#check fun (v : { x : Nat // x > 0 }) => v.property
#check fun (v : Nat) => Nat.le_refl v
