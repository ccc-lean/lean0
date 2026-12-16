theorem r1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine ⟨?_, hq⟩
  exact hp
theorem r2 : ∃ n : Nat, n = 3 := by
  exists 3
theorem r3 (p q : Prop) (hp : p) (h : p → q) : q := by
  suffices hh : p by exact h hh
  exact hp
theorem r4 (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x
theorem r5 (a b : Nat) (h : a = b) (h2 : b = 3) : a = 3 := by
  rwa [h]
theorem r6 (a : Nat) : a + 0 = a := by
  change a = a
  rfl
theorem r7 (p : Prop) (hp : p) : p ∧ p := by
  constructor
  all_goals exact hp
theorem r8 (p : Prop) (hp : p) : p := by
  first | rfl | exact hp
theorem r9 (p : Prop) (hp : p) : p ∧ p := by
  constructor
  next => exact hp
  try rfl
  exact hp
theorem s1 (a b : Nat) (h : a + 0 = b) : a = b := by
  simpa using h
theorem s2 (p : Prop) (h : p ∧ True) : p := by
  simpa using h
theorem s3 (a : Nat) (h : a = 2) : a + 0 = 2 := by
  simpa
theorem s4 (xs : List Nat) (h : xs.length = 0) : xs = [] := by
  simpa [List.length_eq_zero_iff] using h
theorem t1 (xs ys : List Nat) (n : Nat) (h : xs.length = 0) (h2 : ¬ n ≤ 3) (h3 : ys.length = 0) : xs = [] ∧ 3 < n ∧ ys = [] := by
  simp [List.length_eq_zero_iff, Nat.not_le] at h h2
  simp [List.length_eq_zero_iff] at h3
  exact ⟨h, h2, h3⟩
theorem t2 (xs : List Nat) (h : xs.length = 0) : xs = [] := by
  simpa [List.length_eq_zero_iff] using h
theorem t3 (p : Prop) (q : Prop) (hp : p) (h : p → q) : q := by
  simpa using h hp
theorem c1 (p q : Prop) (h : p ∧ q) : q := by
  cases h with
  | intro a b => exact b
theorem c2 (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨a, b⟩ := h
  exact b
theorem c3 (P : Nat → Prop) (h : ∃ n, P n ∧ n = 1) : ∃ m, P m := by
  rcases h with ⟨n, hp, _⟩
  exact ⟨n, hp⟩
theorem c4 (p q : Prop) (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
theorem c5 (p q : Prop) : p ∧ q → q := by
  rintro ⟨_, hq⟩
  exact hq
theorem c6 (a b : Nat) (h : a = b) (h2 : b = 2) : a = 2 := by
  obtain rfl := h
  exact h2
theorem c7 (p : Prop) [Decidable p] (q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
  by_cases hp : p
  · exact h1 hp
  · exact h2 hp
theorem d1 (p q r : Prop) (h : p ∧ (q ∨ r)) : (p ∧ q) ∨ (p ∧ r) := by
  obtain ⟨hp, hq | hr⟩ := h
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hr⟩
theorem d2 (p q : Prop) : p ∨ q → q ∨ p := by
  rintro (hp | hq)
  · exact Or.inr hp
  · exact Or.inl hq
theorem d3 (f : Nat → Nat) (h : ∃ x, f x = 3 ∧ x = 2) : f 2 = 3 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hx
theorem d4 (p q : Prop) (h : p ↔ q) (hp : p) : q := by
  obtain ⟨hpq, _⟩ := h
  exact hpq hp
theorem d5 (p q : Prop) (hp : p) (f : p → p ∧ q) : q := by
  obtain ⟨_, hq⟩ := f hp
  exact hq
theorem d6 (p q : Prop) (hq : q) : (p → q) ∧ (¬p → q) := by
  by_cases h : p
  · exact ⟨fun _ => hq, fun _ => hq⟩
  · exact ⟨fun _ => hq, fun _ => hq⟩
theorem d7 (n : Nat) (h : n = 0 ∨ n = 1) : n < 2 := by
  rcases h with rfl | rfl
  · decide
  · decide
theorem d8 (p q : Prop) (hq : q) : p ∨ ¬p → q := by
  rintro (_ | _) <;> exact hq
theorem l1 (n : Nat) (h : n = 1) : n = 1 := by
  let m := n + 1
  exact h
theorem f2 (a : Nat) (h : a = 1) : a + 0 = 1 := by
  replace h : a + 0 = 1 := by simp [h]
  exact h
theorem f4 (p : Prop) (hp : p) : p := by
  have : p := hp
  exact this
#check @r1
#check @s4
#check @t2
#check @c3
#check @d3
#check @l1
#check @f2
