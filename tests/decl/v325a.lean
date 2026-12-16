-- v3.25：帶綁定子的 let、intros、證明無關、函式型別的 instance、scoped instance、rw ∀ 樣式、elimMVarDeps、Decidable 的自訂消去子
theorem e1 (p : Prop) : True :=
  let U (x : Prop) : Prop := x = True ∨ p
  have _h : U True := Or.inl rfl
  trivial

def e2 : Nat :=
  let f (x : Nat) := x + 1
  f 2

theorem i1 (p q : Prop) (hq : q) : ∀ (_ : p) (_ : Nat), p → q := by intros; exact hq

theorem pi1 (p : Nat → Prop) : ∀ (a b : ∃ x, p x), Classical.choose a = Classical.choose b := by intros; rfl

def D (n : Nat) : Prop := n = 0
instance (priority := low) instDecD : DecidablePred D := fun n => Nat.decEq n 0
theorem nf3 [∀ x : Nat, Decidable (D x)] : True := trivial
example : True := nf3

open Classical in
theorem nf2 {α : Sort u} {p : α → Prop} : (¬∀ x, p x) ↔ ∃ x, ¬p x := Decidable.not_forall

theorem fe (P : α → Prop) : (∃ a, P a) ∨ ∀ a, ¬ P a := by
  rw [← not_exists]; exact Classical.em _

theorem ac {α : Sort u} {β : α → Sort v} {r : ∀ x, β x → Prop} (h : ∀ x, ∃ y, r x y) :
    ∃ (f : ∀ x, β x), ∀ x, r x (f x) :=
  ⟨_, fun x => Classical.choose_spec (h x)⟩

theorem dc (p : Prop) [h : Decidable p] : p ∨ ¬p := by
  cases h with
  | isFalse g => exact Or.inr g
  | isTrue g => exact Or.inl g
