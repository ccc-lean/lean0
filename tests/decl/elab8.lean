-- v3.18：.1／.2 對一般結構、依值的推斷結果型別、延後的 fun 引數、▸、隱式參數的樣式比對
theorem t1 (h : p ↔ q) (hp : p) : q := h.1 hp
theorem t2 (h : p ↔ q) (hq : q) : p := h.2 hq
theorem t3 (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
def t4 (x : Nat × Nat) : Nat := x.2
theorem b1 {w} (a b : Fin (2 ^ w)) : (a ||| b).val = (a ||| b).val := rfl
def b2 (xs : List (Fin 3)) : List Nat := xs.map (·.val)
def b3 (xs : Option (Fin 3)) : Option Nat := xs.map (·.val)
def d1 {w : Nat} (a : Fin (2 ^ w)) := a
def d2 {w} (a : Fin w) := a
def d3 (w : Nat) (a : Fin (w + 1)) := a
theorem h4 (a b : Nat) (h : a = b) (p : a > 0) : b > 0 := h ▸ p
theorem h6 (a b : Nat) (h : a = b) (p : b > 0) : a > 0 := h ▸ p
theorem h5 {n : Nat} {k : Fin (n + 1)} (h : k = 0) : k ≤ 0 := h ▸ Nat.le_refl _
theorem h3 {n : Nat} {k : Fin (n + 1)} : k ≤ 0 ↔ k = 0 :=
  ⟨fun h => Fin.eq_of_val_eq <| Nat.eq_zero_of_le_zero h, (· ▸ Nat.le_refl _)⟩
#check @d3
#check fun (xs : List (Fin 3)) => xs.map (·.val)
#check @h4
