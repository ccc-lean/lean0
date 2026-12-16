-- v3.26：.rec 的點記號用期待型別的結果型別、Eq.rec 的 K 化簡、被參數遮蔽的 variable
theorem my_symm {a b : Prop} : a ∨ b → b ∨ a := .rec .inr .inl
#check @my_symm
section
variable {α β φ : Sort u} {a a' : α} {b b' : β} {c : φ}
theorem my_cast_eq {α : Sort u} (h : α = α) (a : α) : cast h a = a := rfl
theorem my_subst {p : (T : Sort u) → T → Prop} (h₁ : HEq a b) (h₂ : p α a) : p β b :=
  HEq.ndrecOn h₁ h₂
end
#check @my_cast_eq
#check @my_subst
