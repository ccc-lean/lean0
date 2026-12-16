-- v3.24：simp_all（照 Lean.Meta.SimpAll）、simp 進入 → 與 ∀（simpArrow／simpForall，contextual）、假設的前處理
theorem a1 (a b : Nat) (h : a = b) (h2 : b = 3) : a = 3 := by simp_all
theorem a2 (p q : Prop) (hp : p) (hq : p → q) : q := by simp_all
theorem a3 (a : Nat) (h : a + 0 = 5) : a = 5 := by simp_all
theorem a4 (p q : Prop) (h : p ∧ q) : q := by simp_all
theorem a5 (xs : List Nat) (h : xs = []) : xs.length = 0 := by simp_all
theorem a6 (a b : Nat) (h : a ≠ b) (h2 : a = b) : False := by simp_all
theorem a7 (a b c : Nat) (h1 : a = b) (h2 : b = c) (h3 : c = 0) : a + b = 0 := by simp_all
theorem a8 (n : Nat) (h : n = 0) : n * 5 = 0 := by simp_all only [Nat.zero_mul]
theorem a9 (p q : Prop) (hq : q) : p → q := by simp_all
theorem a10 (f : Nat → Nat) (h : ∀ x, f x = x) : f (f 2) = 2 := by simp_all
theorem a11 (p : Nat → Prop) (h : ∀ x, p x) : ∀ y, p y ∧ True := by simp_all
theorem a12 (a : Nat) (p : Prop) (h : a = 0 → p) (h2 : a = 0) : p := by simp_all
theorem b10 (f : Nat → Nat) (h : ∀ x, f x = x) : f (f 2) = 2 := by simp [h]
theorem b11 (p : Nat → Prop) (h : ∀ x, p x) : ∀ y, p y ∧ True := by simp [h]
theorem b12 (p : Nat → Prop) (h : ∀ x, p x) : ∀ y, p y := by simp [h]

#check @a2
#check @a12
#check @b11
