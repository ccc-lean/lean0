-- v3.15：simp（全域 simp 定理、simp only、引數、Nat simproc、if、交換律、simp at）
theorem t2 (a b : Nat) (h : a = b) : b + 0 = a := by simp [h]
theorem t3 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by simp [hp, hq]
theorem t4 (n : Nat) : 0 + n = n := by simp
theorem t5 (n : Nat) : n * 1 = n := by simp
theorem t6 (p : Prop) : (p ∨ False) = p := by simp
theorem t7 (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by simp
theorem t8 (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]
theorem t9 (a b : Nat) (h : a = b) : a + 0 = b := by simp only [h, Nat.add_zero]
theorem t10 (p : Prop) (hp : p) : p := by simp [hp]
theorem t11 (n : Nat) (h : n = 3) : n + 1 = 4 := by simp [h]
theorem x1 (n : Nat) : (if n = n then 1 else 2) = 1 := by simp
theorem x2 (p : Prop) [Decidable p] (h : p) (a b : Nat) : (if p then a else b) = a := by simp [h]
theorem x3 (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by simp [Nat.add_comm]
theorem x4 (a : Nat) (h : a + 0 = 5) : a = 5 := by simp at h; exact h
theorem x5 (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by simp [h]
theorem x6 (xs : List Nat) : xs.reverse.reverse = xs := by simp
theorem x7 (a b : Bool) : (a || b) = (b || a) := by simp [Bool.or_comm]
theorem x8 (n : Nat) : n * 0 + 0 * n = 0 := by simp
theorem x9 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by simp [hp, hq]
theorem x10 (a : Nat) : (fun x => x + 0) a = a := by simp
theorem x11 (o : Option Nat) : o.map id = o := by simp
theorem u1 : 2 < 3 := by simp
theorem u2 : 2 + 2 = 4 := by simp
theorem u3 (a : Nat) : a * 1 = a := by simp
theorem u4 (a : Nat) : 0 + a = a := by simp
theorem u5 (p : Prop) (hp : p) : p ∧ True := by simp [hp]
theorem u6 (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem u7 : (5 : Nat) ≤ 7 := by simp
theorem u8 (xs : List Nat) : List.length (List.map (fun x => x + 1) xs) = List.length xs := by simp
theorem u9 (a : Nat) : a + 0 + 0 = a := by simp only [Nat.add_zero]
theorem u10 (p q : Prop) (hq : q) : p ∨ q := by simp [hq]
theorem u11 : ¬ (3 = 4) := by simp
theorem u12 (b : Bool) : (b && true) = b := by simp
theorem u13 (a : Nat) (h : 0 < a) : a ≠ 0 := by simp; exact Nat.pos_iff_ne_zero.mp h
theorem u14 (n : Nat) : n - n = 0 := by simp
theorem u15 (a b : Nat) : a + b = b + a := by simp [Nat.add_comm]
theorem u16 (a b c : Nat) : a + b + c = c + b + a := by simp [Nat.add_comm, Nat.add_left_comm]
theorem u17 (a b : Nat) : a * b = b * a := by simp [Nat.mul_comm]
theorem w1 (a b c : Nat) : (a + b) + c = c + (a + b) := by simp only [Nat.add_comm]
theorem w2 (a b c : Nat) : c + (a + b) = a + (c + b) := by simp only [Nat.add_left_comm]
theorem w3 (a b c : Nat) : (a + b) + c = a + (b + c) := by simp only [Nat.add_comm, Nat.add_left_comm]
theorem w4 (a b c : Nat) : c + b + a = a + (b + c) := by simp only [Nat.add_comm]
theorem y1 (a : Nat) (h : a + 0 = 5) : a = 5 := by simp at h; exact h
theorem y2 (a b : Nat) (h : a = b) (h2 : b + 0 = 3) : a = 3 := by simp at h2; rw [h]; exact h2
theorem y3 (p : Prop) (h : p ∧ True) : p := by simp at h; exact h
theorem y4 (h : 2 + 2 = 5) : False := by simp at h
theorem y5 (a : Nat) (h : a * 1 = 2) (h2 : 0 + a = 2) : a = 2 ∧ a = 2 := by simp at h h2; exact ⟨h, h2⟩
theorem y6 (a : Nat) (h : a + 0 = 2) : a * 1 = 2 := by simp at h ⊢; exact h
theorem y7 (a : Nat) (h : 0 + a = 7) : 1 * a = 7 := by simp at *; exact h
theorem y8 (n : Nat) (h : n > 0) : 0 < n := by simp at h; exact h

#check @t2
#check u16
#check y5
