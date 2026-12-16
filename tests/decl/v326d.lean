-- v3.26：axiom、被參數遮蔽的 variable、binrel% 的 macro_rules、{ } 記法
axiom myExt {a b : Prop} : (a ↔ b) → a = b
axiom myChoice {α : Sort u} : Nonempty α → α

theorem useExt {p q : Prop} (h₁ : p → q) (h₂ : q → p) : p = q :=
  myExt (Iff.intro h₁ h₂)

noncomputable def pick (α : Type) [h : Nonempty α] : α := myChoice h

#check @myExt
#check @myChoice
#check @useExt

section
variable {a b : Prop}

theorem myRefl (a : Prop) : a ↔ a := Iff.intro (fun h => h) (fun h => h)
theorem myRfl {a : Prop} : a ↔ a := myRefl a
theorem useAB (h : a) (_g : b) : a := h
end

#check @myRefl
#check @myRfl
#check @useAB

def MyNe {α : Sort u} (a b : α) : Prop := ¬(a = b)
infix:50 " ≠≠ " => MyNe
macro_rules | `($x ≠≠ $y) => `(binrel% MyNe $x $y)
theorem myNe_symm {α : Sort u} {a b : α} (h : a ≠≠ b) : b ≠≠ a := fun e => h e.symm

class MyEmpty (α : Type u) where
  myEmpty : α
notation "{" "}" => MyEmpty.myEmpty
instance : MyEmpty (List Nat) := ⟨[]⟩
def emp {α : Type} (_x : α) : List Nat := MyEmpty.myEmpty
theorem emp_eq {α : Type} (x : α) : emp x = [] := rfl

#check @myNe_symm
#check @emp_eq
