class G (c : Type) (i : Type) (v : c → i → Prop) where
  g : (xs : c) → (j : i) → v xs j → Nat
def gg (xs : Array α) (i : Nat) (_h : i < xs.size) : Nat := i
instance : G (Array Nat) Nat fun xs i => i < xs.size where
  g xs i h := gg xs i h
protected def Nat.add2 (m n : @& Nat) : Nat := m + n
def f3 (m : @& Nat) (k : Nat) : Nat := m + k
def pm (xs : List Nat) (_H : ∀ x ∈ xs, x > 0) : Nat := xs.length
theorem bp1 : ∃ x < 3, x = 1 := ⟨1, by decide, rfl⟩
theorem bp2 (n : Nat) : ∀ m ≤ n, m ≤ n + 1 := fun _ h => Nat.le_succ_of_le h
def nm (xs : List Nat) : Prop := ∀ x ∉ xs, x ≠ 0
theorem el1 (xs : List Nat) (i : Nat) (v : Nat) : (xs.set i v).length = xs.length := List.length_set ..
#check @pm
#check bp1
#check @Nat.add2
