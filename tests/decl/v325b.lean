-- v3.25：逐分支等式定理 f.eq_i（rw [f]、simp [f]、simp only [f] 都用它們；rfl 定理讓 simp 直接化簡）
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
theorem f1 (n : Nat) : fact (n + 1) = (n + 1) * fact n := by rw [fact]
theorem f0 : fact 0 = 1 := by rw [fact]
theorem f2 (n : Nat) : fact (n + 1) = (n + 1) * fact n := by simp [fact]
theorem f3 (n : Nat) : fact (n + 1) = (n + 1) * fact n := by simp only [fact]
def isZ : Nat → Bool
  | 0 => true
  | _ + 1 => false
theorem z1 : isZ 0 = true := by rw [isZ]
theorem z2 (n : Nat) : isZ (n + 1) = false := by simp [isZ]
def oz : Option Nat → Nat
  | none => 0
  | some n => n + 1
def pr : Nat × Nat → Nat
  | (a, b) => a + b
def mid (b : Bool) (n : Nat) (c : Nat) : Nat :=
  match n with
  | 0 => c
  | k + 1 => if b then k else c
def len2 {α : Type} : List α → Nat
  | [] => 0
  | _ :: t => len2 t + 1
def ev : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => ev n
def app : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: app xs ys
theorem t1 : oz (some 3) = 4 := by rw [oz]
theorem t2 (n : Nat) : len2 [n, n] = 2 := by simp [len2]
theorem t3 (n : Nat) : ev (n + 2) = ev n := by rw [ev]
theorem t5 (a b : Nat) : pr (a, b) = a + b := by rw [pr]
theorem t6 (x : Nat) (xs ys : List Nat) : app (x :: xs) ys = x :: app xs ys := by rw [app]
theorem t7 (ys : List Nat) : app [] ys = ys := by simp [app]
