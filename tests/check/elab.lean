#check 1 + 2
#check (1 : Int)
#check (1 : Int) + 2
#check 2 + (3 : Int)
#check fun (x : Int) => x + 1
#check fun (x : Nat) => x * 2 + 1
#check (2 : Nat) * 3 = 6
#check "a" ++ "b"
#check [1, 2] ++ [3]
#check toString 5
#check toString (5 : Int)
#check (inferInstance : Add Nat)
#check (inferInstance : Inhabited Nat)
#check (default : Nat)
#check (default : List Nat)
#check 1 < 2
#check (1 : Int) ≤ 2
#check 3 ≥ 2
#check 1 = 1 ∧ 2 = 2
#check 1 = 1 ∨ ¬ 2 = 2
#check (1 : Nat) ≠ 2
#check 1 == 2
#check 1 != 2
#check true && false || true
#check !true
#check -1
#check -(1 : Int)
#check (5 : Int) - 3 * 2
#check 10 / 3 % 2
#check 2 ^ 10
#check (2 : Int) ^ 3
#check 1 :: [2, 3]
#check fun (n : Nat) => n + n = 2 * n
#check fun (a b : Nat) => a < b → a ≤ b
#check fun (x : Nat) => decide (x = 3)
#check decide (1 = 2)
#check (1, "a")
#check (1 : Float) + 2.0
#check fun (s : String) => s.length + 1
#check fun (xs : List Nat) => xs.length * 2
#check [1, 2].map (· + 1)
#check [1, 2].map (· * 2 + 1)
#check List.foldl (· + ·) 0 [1, 2, 3]
#check (fun x => x + 1) 2
#check Nat.succ 1 + 1
#check (0 : Fin 3)
#check (3 : UInt8) + 4
#check max 1 2
#check min (1 : Int) 2
#check compare 1 2
#check hash 5
#check (· + 1) 2
#check Function.comp (· + 1) (· * 2)
#check ((· + 1) ∘ (· * 2))
#check fun (p q : Prop) => p ∧ q ↔ q ∧ p
#check ∀ n : Nat, n + 0 = n
#check ∀ (a b : Int), a + b = b + a
#check fun (a : Nat) (h : a > 0) => h
#check Nat.add_comm 1 2
#check (Nat.lt_irrefl 0 : ¬ 0 < 0)
#check instAddNat
#check @HAdd.hAdd Nat Nat Nat _ 1 2
#check [(1 : Int), 2, 3]
#check (fun x => x) (1 : Int)
#check some 1
#check (none : Option Nat)
#check [some 1, none]
#check 1 + 2 * 3 - 4
#check 1 - (2 - 3)
#check (1 + 2) * 3
#check fun (n : Nat) (i : Int) => n + i
#check fun (n : Nat) (i : Int) => i + n
#check fun (n : Nat) (i : Int) => n = i
#check fun (n : Nat) => (n : Int)
#check #[1, 2]
#check #[(1 : Int)]
#check if 1 < 2 then "a" else "b"
#check fun (x : Nat) => if x = 0 then 1 else x
#check fun (b : Bool) => if b then 1 else 2
#check let x := 1; x + 1
#check (⟨1, 2⟩ : Nat × Nat)
#check ((1, 2) : Nat × Nat).1
#check (1, 2).fst
#check show Nat from 1
#check fun (xs : List Nat) => xs.foldl (· + ·) 0
#check fun (o : Option Nat) => o.getD 0
#check fun (xs : Array Nat) => xs.size
#check fun (xs : Array Nat) (i : Nat) (h : i < xs.size) => xs[i]
#check fun (xs : List Nat) => xs[0]!
#check fun (xs : List Nat) => xs[0]?
#check fun (s : String) => s!"x{s}"
#check (fun x => x) 1
#check id 1
#check @id Nat 1
#check Nat.add 1 2
#check fun (f : Nat → Nat) => f ∘ f
#check fun (a b : Nat) => a ≤ b ∨ b < a
#check fun (a : Int) => -a + 1
#check fun (a : Int) => a.natAbs
#check fun (n : Nat) => n.succ.succ
#check (3 : Nat).succ
#check 'a'
#check "abc".length
#check fun (c : Char) => c.toNat
#check [1, 2, 3].length
#check [1, 2, 3].reverse.head!
#check fun (p : Nat × String) => p.2
#check (Nat.zero, true)
#check fun (x : Option Nat) => x.isSome && true
#check fun (α : Type) [Inhabited α] => (default : α)
#check fun (α : Type) [ToString α] (a : α) => toString a ++ "!"
#check List.sum [1, 2, 3]
#check [1, 2, 3].foldr (· + ·) 0
#check (1 : Int) * -2
#check 2 ∣ 4
#check 1 ∈ [1, 2]
#check (fun (x : Nat) => x) <$> some 1
#check fun (n : Nat) => n - 1 < n
#check (10 : UInt64) <<< 2
#check 0xff
#check 1e3
#check (1.5 : Float) * 2
#check Float.sqrt 2.0
#check (2 : Int) ^ (3 : Nat)
#check 2 ^ (3 : Nat)
#check fun (x : Int) => x ^ 2
#check fun (n : Nat) (i : Int) => i * n - 1
#check fun (n : Nat) => (n : Int) + 1
#check fun (x : Nat) (y : Nat) => (x - y : Int)
#check fun (b : Bool) (p : Prop) [Decidable p] => b && decide p
#check fun (p : Prop) [Decidable p] => if p then 1 else 0
#check (fun (x : Fin 5) => (x : Nat))
#check fun (x : Fin 5) => x.val + 1
#check fun (xs : List Nat) => xs.map (· * 2)
#check fun (xs : List Nat) => xs.filter (fun x => x > 2)
#check fun (xs : List Nat) => xs.foldr (· + ·) 0
#check fun (o : Option Nat) => o.map (· + 1)
#check fun (o : Option Nat) => o.bind (fun x => some (x + 1))
#check (some 1 : Option Int)
#check [1, 2, 3].map toString
#check "a" ++ "b"
#check "a".append "b"
#check ("a", 1).fst
#check (1, "a", true)
#check fun (p : Nat × Nat × Nat) => p.2.1
#check fun (f : Nat → Nat → Nat) => f 1
#check fun (s : String) => s.length + 1
#check fun (c : Char) => c.isDigit
#check fun (n : Nat) => n.toFloat
#check fun (x : Float) => x * 2.5
#check (2 : Float) + 1
#check fun (x : Float) => x.toUInt64
#check (5 : UInt8)
#check fun (a : UInt32) => a + 1
#check fun (a : Int) => a / 2 % 3
#check fun (a : Int) => a.toNat
#check (-3 : Int)
#check -3
#check fun (n : Nat) => -(n : Int)
#check fun (xs : Array Nat) => xs.push 1
#check (#[] : Array Nat)
#check fun (xs : Array Nat) => xs.foldl (· + ·) 0
#check fun (xs : List (Nat × Nat)) => xs.map Prod.fst
#check let f := fun (x : Nat) => x + 1; f 2
#check have h : 1 = 1 := rfl; h
#check (rfl : 1 + 1 = 2)
#check fun (a b : Nat) => a == b || a < b
#check fun (a b : Nat) => decide (a = b)
#check fun (a b : Nat) => a ≠ b
#check fun (a b : Nat) => max a b + min a b
#check fun (xs : List Nat) => xs.length > 0 ∧ xs.head? = some 1
#check ∀ (n : Nat), n + 0 = n
#check ∃ n : Nat, n > 3
#check fun (f : Nat → Option Nat) (x : Nat) => (f x).getD 0
#check fun (x : Nat) => (x, x)
#check fun (α : Type) (x : α) (xs : List α) => x :: xs
#check fun (α : Type) [BEq α] (x y : α) => x == y
#check fun (α : Type) [Add α] (x y : α) => x + y
#check fun (α : Type) [Add α] [OfNat α 0] (x : α) => x + 0
#check fun (α : Type) [ToString α] (xs : List α) => xs.map toString
#check fun (n : Nat) => n.repr
#check fun (n : Nat) => toString n ++ "!"
#check (1 : Int) == 1
#check fun (i : Int) (n : Nat) => i == n
#check fun (i : Int) (n : Nat) => i < n
#check fun (n : Nat) (i : Int) => n ≤ i
section
-- 建構子的綁定子遮蔽同名的 variable
variable {a b c d : Prop}
inductive Rl327.TG {α : Sort u} (r : α → α → Prop) : α → α → Prop
  | single {a b : α} : r a b → TG r a b
  | tail {a b c : α} : TG r a b → r b c → TG r a c
inductive TGv327 {α : Sort u} (r : α → α → Prop) : α → α → Prop
  | single {a b : α} : r a b → TGv327 r a b
  | tail {a b c : α} : TGv327 r a b → r b c → TGv327 r a c
end
#check @Rl327.TG.tail
-- v3.27：有 index 的歸納型別的 induction
inductive Ev : Nat → Prop
  | zero : Ev 0
  | ss {n : Nat} : Ev n → Ev (n + 2)
theorem ev_ss {m : Nat} (h : Ev m) : Ev (m + 2 + 2) := by
  induction h with
  | zero => exact Ev.ss (Ev.ss Ev.zero)
  | ss h2 ih => exact Ev.ss ih
theorem ev2 {m : Nat} (h : Ev m) (k : Nat) (hk : k = m) : Ev (k + 2) := by
  induction h with
  | zero => rw [hk]; exact Ev.ss Ev.zero
  | ss h2 ih => rw [hk]; exact Ev.ss (Ev.ss h2)
#check @ev_ss
#check @ev2
-- v3.27：class 的 outParam 參數當區域 instance
namespace X
class FI (m : Type u₁ → Type u₂) (ρ : Type u) (α : outParam (Type v)) (d : outParam (Membership α ρ)) where
  /--
  Monadically iterates over the contents of a collection `xs`, with a local state `b` and the
  possibility of early termination. At each iteration, the body of the loop is provided with a proof
  that the current element is in the collection.

  Because a `do` block supports local mutable bindings along with `return`, and `break`, the monadic
  action passed to `FI.forIn'` takes a starting state in addition to the current element of the
  collection with its membership proof. The action returns an updated state together with an
  indication of whether iteration should continue or terminate. If the action returns
  `ForInStep.done`, then `FI.forIn'` should stop iteration and return the updated state. If the
  action returns `ForInStep.yield`, then `FI.forIn'` should continue iterating if there are
  further elements, passing the updated state to the action.

  More information about the translation of `for` loops into `FI.forIn'` is available in [the
  Lean reference manual](lean-manual://section/monad-iteration-syntax).
  -/
  forIn' {β} (x : ρ) (b : β) (f : (a : α) → a ∈ x → β → m (ForInStep β)) : m β
end X
#check @X.FI.forIn'
#check fun (xs : List Nat) (k : Fin xs.length) => xs[k.val]
#check fun (b : Bool) => bif b then 1 else 2
