-- v3.31：variable 裡自動綁定的名稱、where 欄位的樣式分支、等式一邊需要期望型別。
section erase
variable [BEq α]
theorem e1 (a : α) (l : List α) : (a :: l).erase a = (a :: l).erase a := rfl
def same (a : α) : Bool := a == a
end erase
section fn
variable {f : α → β}
theorem fn1 (a : α) : f a = f a := rfl
end fn
def p1 : (Nat → Nat) × Nat where
  fst
    | 0 => 1
    | _ + 1 => 2
  snd := 3
theorem a1 : p1.fst 0 = 1 := rfl
theorem a2 : p1.fst 5 = 2 := rfl
theorem rs [Monad m] (s s' : σ) : (set s' : StateT σ m PUnit).run s = pure (⟨⟩, s') := rfl
theorem rm [Monad m] (f : σ → σ) (s : σ) : (modify f : StateT σ m PUnit).run s = pure (⟨⟩, f s) := rfl

-- v3.31：(· < · : T)，型別標註套在 · 展開後的 fun 上
def lt1 : Nat → Nat → Prop := (· < · : Nat → Nat → Prop)
theorem lt1_def (a b : Nat) : lt1 a b = (a < b) := rfl
