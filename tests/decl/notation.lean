-- v3.13：使用者記法（infixl／infixr／infix／prefix／postfix／notation）
def app (a b : Nat) : Nat := a + b
def neg1 (a : Nat) : Nat := a
infixl:65 " +++ " => app
infixr:67 " ::: " => app
infix:50 " =~ " => app
prefix:max "√" => neg1
postfix:max "!" => neg1
notation:65 a:65 " +-+ " b:66 => app b a
notation "ε" => (0 : Nat)
notation:70 "⟪" a "⟫" => neg1 a
namespace N
infixl:65 " *** " => app
end N
def t1 : Nat := 1 +++ 2 +++ 3
def t2 : Nat := 1 ::: 2 ::: 3
def t3 : Nat := √ 4 +-+ ε
def t4 : Nat := ⟪ 3 ⟫ + (4 !)
def t5 : Nat := 1 *** 2
def t6 (x : Nat) : Nat := x +++ x * 2 =~ ε
#check 1 +++ 2 +++ 3
#check 1 +++ (2 +++ 3)
#check 1 ::: 2 ::: 3
#check √ 4 +-+ 5
#check ⟪ 3 ⟫ + (4 !)
#check fun (x : Nat) => x +++ x * 2
#check (1 +++ 2) * 3
