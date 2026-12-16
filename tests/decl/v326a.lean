theorem t1 (n : Nat) (h : n + 0 = n) : n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rfl

theorem t2 (b : Bool) (h : b = true) : b = b := by
  cases b with
  | false => rfl
  | true => rfl

theorem t3 (p : Nat × Nat) (h : p.1 = 0) : p.1 = 0 := by
  rcases p with ⟨a, b⟩
  exact h

theorem t4 (n : Nat) (h : n = n) (h2 : h = h) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => rfl

theorem t5 (o : Option Nat) (h : o.isSome = true) : o.isSome = true := by
  cases o with
  | none => exact h
  | some v => rfl

theorem t6 (xs : List Nat) (h : xs.length = 0) (h2 : xs.length + 1 = 1) : xs = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rfl

theorem t7 (p : Nat ⊕ Nat) (h : p = p) : True := by
  rcases p with a | b
  · trivial
  · trivial

theorem t8 (a b : Nat) (h : a = b) (h2 : a + 1 = b + 1) (h3 : b = b) : a = b := by
  subst h
  rfl

theorem t9 (p q : Prop) (hp : p ∧ q) (h : hp = hp) : p := by
  cases hp with
  | intro x y => exact x

theorem t10 (n : Nat) (f : Fin n) (h : f.val < n) : True := by
  cases n with
  | zero => trivial
  | succ m => trivial
