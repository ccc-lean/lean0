-- v3.14：tactic（rfl／exact／intro／apply／constructor／·／rw／induction／cases／have／show／exfalso／trivial／assumption／<;>）
namespace Tac
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih]
theorem succ_add (n m : Nat) : Nat.succ n + m = Nat.succ (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, ih, Nat.add_succ]
theorem add_comm (n m : Nat) : n + m = m + n := by
  induction n with
  | zero => rw [zero_add]; rfl
  | succ n ih => rw [succ_add, ih, Nat.add_succ]
theorem add_assoc (n m k : Nat) : n + m + k = n + (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]
theorem mul_zero' (n : Nat) : n * 0 = 0 := rfl
theorem zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, ih]
theorem length_append (as bs : List α) : (as ++ bs).length = as.length + bs.length := by
  induction as with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons a as ih => rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.succ_add]
theorem and_swap (p q : Prop) : p ∧ q ↔ q ∧ p := by
  constructor
  · intro h
    cases h with
    | intro hp hq => exact ⟨hq, hp⟩
  · intro h
    cases h with
    | intro hq hp => exact ⟨hp, hq⟩
theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h
theorem not_not_intro (p : Prop) (hp : p) : ¬¬p := by
  intro hn
  exact hn hp
theorem le_refl' (n : Nat) : n ≤ n := by
  exact Nat.le_refl n
theorem bool_not_not (b : Bool) : (!!b) = b := by
  cases b <;> rfl
theorem t_b1 (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]
theorem t_b2 (a b : Nat) (h : a = b) : a + 0 = b := by
  rw [Nat.add_zero]
  exact h
theorem t_b3 (a b : Nat) (h : b = a) : a = b := by
  rw [← h]
theorem t_b4 (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  apply hpq
  exact hp
theorem t_b5 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
theorem t_b6 (n : Nat) (h : n = 1) : n + 1 = 2 := by
  rw [h]
theorem t_b7x (a b : Nat) (h : a = b) (h2 : a = 3) : b = 3 := by
  rw [h] at h2
  exact h2
theorem t_b7 (a b : Nat) (h : a = b) (h2 : a = 3) : b = 3 := by
  rw [h] at h2
  exact h2
theorem t_b8 (a b : Nat) (h : a = b) (h2 : a = 3) : b = 3 := by
  rw [← h]
  exact h2
theorem t_f1 (b : Bool) : b = true ∨ b = false := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl
theorem t_f2 (n : Nat) : n * 0 = 0 := by
  induction n
  · rfl
  · rfl
theorem t_f3 (n m : Nat) : n + m = m + n := by
  induction n with
  | zero => rw [Nat.zero_add, Nat.add_zero]
  | succ k ih => rw [Nat.succ_add, ih, Nat.add_succ]
theorem t_f4 (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x t ih => rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.add_right_comm]
theorem t_f5 (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq =>
    constructor
    · exact hq
    · exact hp
theorem t_f6 (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  · apply Or.inr
    assumption
  · apply Or.inl
    assumption
theorem t_f7 (o : Option Nat) (h : o = none) : o.isNone = true := by
  rw [h]
  rfl
theorem t_f8 (n : Nat) : n = 0 ∨ n ≠ 0 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr (Nat.succ_ne_zero k)
theorem t_g1 (p q : Prop) (hp : p) (hpq : p → q) : q := by
  have hq : q := hpq hp
  exact hq
theorem t_g2 (n : Nat) : n + 0 = n := by
  show n + 0 = n
  rfl
theorem t_g3 (p : Prop) (h : False) : p := by
  exfalso
  exact h
theorem t_g4 : True := by
  trivial
theorem t_g5 (p q : Prop) (hp : p) (hpq : p → q) : q := by
  have := hpq hp
  exact this
theorem t_g6 (a b : Nat) (h : a = b) : b = a := by
  exact h.symm
theorem t_g7 (n : Nat) : n = n := by
  cases n <;> rfl
theorem t_h1 (p q : Prop) (hp : p) (hpq : p → q) : q :=
  have hq : q := hpq hp
  hq
theorem t_e1 (n : Nat) : n + 0 = n := by
  cases n with
  | zero => rfl
  | succ k => rfl
theorem t_e2 (xs : List Nat) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x t ih => rw [List.cons_append, ih]
theorem t_e3 (p q : Prop) (h : p ∧ q) : q ∧ p := by
  cases h with
  | intro hp hq => exact ⟨hq, hp⟩
theorem t_e4 (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
theorem t_e5 (o : Option Nat) : o = o := by
  cases o with
  | none => rfl
  | some v => rfl
theorem t_e6 (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]
end Tac
#check @Tac.add_comm
#check Tac.length_append
#check Tac.t_f3
#check Tac.and_swap
