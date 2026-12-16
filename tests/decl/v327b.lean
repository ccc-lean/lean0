-- v3.27：induction／cases x using E、match h : e with、def … where 的建構子名稱
theorem qi1 {α : Sort u} {s₁ : Setoid α} {motive : Quotient s₁ → Prop}
    (h : (a : α) → motive (Quotient.mk s₁ a)) (q : Quotient s₁) : motive q := by
  induction q using Quotient.ind
  apply h
theorem qi2 {α β : Sort u} {s₁ : Setoid α} {s₂ : Setoid β}
    {motive : Quotient s₁ → Quotient s₂ → Prop}
    (h : (a : α) → (b : β) → motive (Quotient.mk s₁ a) (Quotient.mk s₂ b))
    (q₁ : Quotient s₁) (q₂ : Quotient s₂) : motive q₁ q₂ := by
  induction q₁ using Quotient.ind
  induction q₂ using Quotient.ind
  apply h
theorem qi3 {r : α → α → Prop} {p : Quot r → Prop} (h : ∀ a, p (Quot.mk r a)) (q : Quot r) : p q := by
  induction q using Quot.ind with
  | mk a => exact h a
def dd [dp : Decidable p] (h : p ↔ q) : Decidable q where
  decide := decide p
  reflects_decide :=
    match dp with
    | isTrue hp => Iff.mp h hp
    | isFalse hp => fun hq => absurd (Iff.mpr h hq) hp
#check @qi1
#check @qi3
#check @dd
