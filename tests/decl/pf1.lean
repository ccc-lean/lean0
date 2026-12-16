structure SP where
  h : 1 = 1
class CP (n : Nat) where
  h : n = n
structure SQ : Prop where
  h : 1 = 1
structure SU where
  h : 1 = 1
  x : Nat
structure SV where
  v : Nat
  h : v = v
  w : Nat
structure SW : Type where
  h : 1 = 1
structure SX where
  h : 1 = 1
  a : Nat
  h2 : a = a
#check @SV.mk.injEq
#check @SW.mk.noConfusion
