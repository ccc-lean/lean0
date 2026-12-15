import io_inductive
-- 真 Lean 使用 lean0 寫出的型別：match、結構遞迴、結構實例、投影、with 更新
def cname : Color → String
  | .red => "red"
  | .green => "green"
  | .blue => "blue"
#eval cname .green
#eval colNum Color.red
def size : T → Nat
  | .leaf => 0
  | .node l _ r => size l + 1 + size r
#eval size (T.node (T.node T.leaf 1 T.leaf) 2 (T.node T.leaf 3 T.leaf))
#eval tsum (T.node (T.node T.leaf 1 T.leaf) 2 (T.node T.leaf 3 T.leaf))
def depth {a b : Type} : Tr2 a b → Nat
  | .leaf => 0
  | .node l _ _ r => max (depth l) (depth r) + 1
#eval depth (Tr2.node (Tr2.node .leaf 1 'a' .leaf) 2 'b' (Tr2.leaf : Tr2 Nat Char))
def cnt {a : Type} : A a → Nat
  | .z => 1
  | .one x _ => cnt x + 1
  | .three p _ r s => cnt p + cnt r + cnt s
#eval cnt (A.three (A.one A.z "x") 5 A.z (A.one (A.one A.z "y") "z"))
def p : P := { x := 3, s := "hi" }
#eval (p.s, p.x + 1)
#eval ({ p with x := 10 } : P).x
#eval match p with | ⟨a, b⟩ => b ++ toString a
def s1 : S Nat where
  c := 'q'
  b := true
  u8 := 7
  u64 := 1000
  col := .blue
  w := ⟨5⟩
  e := .ok 9
  f := fun n => n * 2
  un := ()
  xs := [1, 2]
  bx := ⟨'z'⟩
#eval (s1.c, s1.b, s1.u8, s1.u64, cname s1.col, s1.w.n, s1.f 21, s1.xs, s1.bx.v)
#eval match s1.e with | .ok n => n | .error _ => 0
theorem size_leaf : size .leaf = 0 := rfl
#check @T.rec
#check @tsum
#eval evN (Ev.s (Od.s (Ev.s (Od.s Ev.z))))
#eval odN (Od.s Ev.z)
#eval (List.range 3).map (fun n => colNum (if n == 0 then .red else .blue))
#eval pDesc (mkP 21)
#eval (mkP 5).x + (mkP 5).s.length
#eval cname (nextC .green)
#eval size (mkTree 10)
#eval ts [mkTree 3, T.node .leaf 100 .leaf]
#eval pDesc { x := 1, s := "own" }
mutual
def evLen : Ev → Nat
  | .z => 0
  | .s o => odLen o + 1
def odLen : Od → Nat
  | .s e => evLen e + 2
end
#eval evLen (Ev.s (Od.s (Ev.s (Od.s Ev.z))))
theorem evLen_z : evLen .z = 0 := rfl
#check @Ev.brecOn
#check @Ev.rec
