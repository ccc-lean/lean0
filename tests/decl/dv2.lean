inductive T (α : Type) where
  | a (x : α) | b
namespace T
deriving instance BEq for T
end T
