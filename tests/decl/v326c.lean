open List in
theorem pp (l : List Nat) : l ~ l := List.Perm.refl l
theorem cc (x : UInt8) : ~~~x = ~~~x := rfl
#check fun (x : UInt8) => ~~~x + 1
theorem ss (_a : Nat ⊕ Bool) (_b : Nat ⊕' Bool) (_c : Nat ×' Bool) : True := trivial
#check Nat ⊕ Bool ⊕ Nat
#check Nat ×' Nat
