universe u v

-- 依值欄位、universe 多型的 structure
structure Sig (α : Type u) (β : α → Type v) where
  fst : α
  snd : β fst

-- 兩個 universe 參數的遞迴 inductive
inductive T2 (α : Type u) (β : Type v) where
  | a : α → T2 α β
  | b : β → T2 α β → T2 α β

-- 兩個遞迴欄位
inductive Bt (α : Type u) where
  | l : Bt α
  | n : Bt α → α → Bt α → Bt α

-- 欄位型別是 String.Slice（舊的產生器不認得）
structure Pos2 where
  s : String.Slice
  k : Nat

-- 依值欄位的 inductive
inductive Dp where
  | mk (n : Nat) (v : Fin n) : Dp

#check @Sig.mk
#check @Sig.snd
#check @Sig.rec
#check @T2.casesOn
#check @Bt.brecOn
#check @Dp.mk.injEq
