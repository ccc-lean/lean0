-- v3.20：依值 match：判別式 b 的型別裡沒有別的判別式，Eq 的 index 由 rfl 決定（不可存取的 pattern）
theorem eqSymm {a b : Nat} (h : a = b) : b = a := match b, h with | _, rfl => rfl
def castTo {α β : Type} (h : α = β) (x : α) : β := match β, h with | _, rfl => x

-- class 的 instance-implicit 欄位沒給值時用 instance 補上
class K (α : Type) where
  [inh : Inhabited α]
  f : α → α

instance : K Nat where
  f x := x + 1

-- ‹t› 與 class 投影的點記法
class Z (α : Type) where
  zero : α

def f2 {α} [Z α] : α := ‹Z α›.1
def f3 {α} [Z α] : α := (inferInstance : Z α).zero

#check @castTo.match_1
#check @castTo
#check (inferInstance : K Nat).inh
#check @f2
