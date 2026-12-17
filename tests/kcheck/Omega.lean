-- v3.29：omega 測試。lean0 寫出 .olean，tools/kcheck.lean 用真 Lean 的 kernel 逐一檢查證明。
theorem o1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem o2 (x y : Int) (h1 : x ≤ y) (h2 : y < x) : False := by omega
theorem o3 (a : Nat) (h : a ≠ 0) : 0 < a := by omega
theorem o4 (x : Int) (h : 2 * x = 3) : False := by omega
theorem o5 (x : Int) (h : x / 3 = 5) (h2 : x < 15) : False := by omega
theorem p1 (a b c : Nat) (h1 : a + b = 10) (h2 : b ≤ 3) (h3 : c = a - 7) : c ≥ 0 ∧ a ≥ 7 := by omega
theorem p2 (x y : Int) (h : 3 * x + 6 * y = 7) : False := by omega
theorem p3 (n : Nat) (h : n % 2 = 1) : n ≠ 0 := by omega
theorem p4 (a b : Nat) : a - b ≤ a := by omega
theorem p5 (x : Nat) (h : x < 5) (h2 : x > 3) : x = 4 := by omega
theorem p6 (a b : Int) (h : a ≤ b ∨ b ≤ a) : min a b ≤ max a b := by omega
theorem p7 (i : Nat) (h : i < 10) : i / 2 < 5 := by omega
theorem p9 (n m : Nat) (h : n = 2 * m + 1) : n % 2 = 1 := by omega
theorem p10 (f : Fin 5) : f.val < 5 := by omega
theorem p11 (a : Nat) (h : ¬ (a ≤ 3)) : 4 ≤ a := by omega
theorem p12 (a b : Nat) (h : a ≤ b) : ∃ k, b = a + k := ⟨b - a, by omega⟩
