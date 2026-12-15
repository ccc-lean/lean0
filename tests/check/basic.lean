#check @List.map
#check @id
#check Nat.add
#check @Nat.add
#check fun (x : Nat) => x
#check fun (α : Type) (x : α) => x
#check @List.cons Nat
#check List.nil
#check (List.nil : List Nat)
#check @Eq.refl
#check Nat.succ Nat.zero
#check List.length
#check (Nat → Nat) → Prop
#check Type
#check Sort 2
#check ∀ (n : Nat), n = n
#check @Prod.mk
#check List.map Nat.succ
#check @Nat.rec
#check (a b : Nat) → Nat
#check ∀ (a b : Nat), a = b
#check ∀ (a : Nat), a = a → True
#check ∀ {α : Type} (a : α), a = a
#check (α : Type) → (a b : α) → α
#check Prod.mk
#check Eq.refl
#check @Prod.mk Nat
#check Nat.lt_irrefl
#check List.cons 1 []
#check [1, 2]
#check List.length [1]
#check Nat.succ 1
#check Nat.succ (Nat.succ Nat.zero)
#check (fun x => x : Nat → Nat)
#check @List.map Nat Nat Nat.succ
#check Type 1 → Type
#check Sort 0
#check Option.some
#check Option.some 3
#check id
#check @Eq Nat
#check Eq
#check List
#check List.append
#check Nat × Nat
#check (1, 2)
#check "abc"
#check String.length "abc"
#check [1].length
#check "abc".length
#check [1, 2, 3]
#check ([] : List Nat)
#check (1, 2, 3)
#check fun (n : Nat) => n.succ
#check fun (xs : List Nat) => xs.length
#check fun (xs : List Nat) => xs.map Nat.succ
#check (Nat.zero.succ, "a")
#check Nat.add_comm
#check @Nat.add_comm
#check List.map
#check Nat.le_refl
#check Option.map
#check fun (α : Type) (x : α) => x
#check Nat.succ_le_succ
#check Nat.add
#check Nat.add_zero
#check Nat.zero_add
#check Nat.succ_ne_zero
#check List.length_cons
#check List.reverse
#check List.foldl
#check Option.getD
#check Function.comp
#check absurd
#check Eq.symm
#check Eq.trans
#check congrArg
#check And.intro
#check Or.inl
#check Iff.intro
#check Exists.intro
#check Nat.lt_trans
#check Bool.true
#check true
#check List.append_nil
#check Nat.rec
#check Prod.fst
#check Subtype.val
#check Decidable
#check ite
#check dite
#check HAdd.hAdd
#check Nat.le
#check Nat.pred_le
#check List.mem_cons
#check Array.push
#check String.append
#check Char.toNat
#check Fin.val
#check Sigma.mk
#check PSigma
#check Quot.mk
#check propext
#check funext
#check Classical.em
#check Nat.mul_comm
#check List.nil
#check @List.nil
#check @List.nil Nat
#check (List.nil : List Nat)
#check Eq.mp
#check cast
#check HEq
#check Nat.below
