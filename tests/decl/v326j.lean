-- v3.26：⟨.pure x⟩ 的點記號、instance where 的欄位帶參數、⟨(·.elim)⟩
structure Th2 (α : Type u) where
  fn : Unit → α
protected def Th2.pure (a : α) : Th2 α := ⟨fun _ => a⟩
instance [Inhabited α] : Inhabited (Th2 α) := ⟨.pure default⟩
instance thCoe : CoeTail α (Th2 α) where
  coe a := ⟨fun _ => a⟩
instance : Subsingleton Empty := ⟨(·.elim)⟩
#check (inferInstance : Inhabited (Th2 Nat))
