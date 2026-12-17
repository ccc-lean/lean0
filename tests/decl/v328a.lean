-- v3.28：bif、fun (a, b)、↦、↑、where 欄位間的註解、巢狀 fun |、fun {..}
universe u v

def cb (c : Bool) (t e : Prop) : Prop := bif c then t else e

instance cbDec {c : Bool} {t e : Prop} [dT : Decidable t] [dE : Decidable e] : Decidable (bif c then t else e) :=
  match c with
  | true  => dT
  | false => dE

def pairSum : Nat × Nat → Nat := fun (a, b) => a + b

def pairSum2 : Nat × Nat → Nat → Nat := fun (a, b) c ↦ a + b + c

def finToNat (n : Nat) (x : Fin n) : Nat := ↑x + 1

structure Pt where
  x : Nat
  y : Nat

instance ptInh : Inhabited Pt where
  -- 欄位之間的註解
  default := ⟨0, 0⟩
  /- 區塊註解 -/

theorem decSub (p : Prop) : ∀ (a b : Decidable p), a = b := fun
    | isTrue t₁ => fun
      | isTrue _   => rfl
      | isFalse f₂ => absurd t₁ f₂
    | isFalse f₁ => fun
      | isTrue t₂  => absurd t₂ f₁
      | isFalse _  => rfl

def ptSum : Pt → Nat := fun {..} => 0

#check @cbDec
#check pairSum
#check pairSum2
#check finToNat
#check @decSub
