-- v3.12 結構遞迴：f._f、brecOn、_unsafe_rec、_sunfold、recExt、eqnInfoExt
def f : Nat → Nat
  | 0 => 0
  | n+1 => f n + 2

def lenN : List Nat → Nat
  | [] => 0
  | _ :: xs => lenN xs + 1
def sum (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: r => x + sum r
def g (n : Nat) (acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k+1 => g k (acc + k)

def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1
def app {α : Type} (ys : List α) : List α → List α
  | [] => ys
  | x :: xs => x :: app ys xs
def h (k : Nat) (n : Nat) (acc : Nat) : Nat :=
  match n with
  | 0 => acc + k
  | m+1 => h k m (acc + 1)

inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

def Tree.size : Tree → Nat
  | Tree.leaf => 0
  | Tree.node l _ r => l.size + 1 + r.size

def Tree.sum (t : Tree) : Nat :=
  match t with
  | .leaf => 0
  | .node l x r => sum l + x + sum r

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n+2 => half n + 1

def addTo (acc : Nat) : Nat → Nat
  | 0 => acc
  | n+1 => addTo (acc + 1) n

def rep (x : Nat) (k : Nat) : List Nat :=
  match k with
  | 0 => []
  | k+1 => x :: rep x k

def map2 {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map2 f xs

universe u
def len2 {α : Type u} : List α → Nat
  | [] => 0
  | _ :: xs => len2 xs + 1

def len3 : List α → Nat
  | [] => 0
  | _ :: xs => len3 xs + 1

namespace Foo
def cnt : Nat → Nat
  | 0 => 0
  | n+1 => cnt n + 1
end Foo

def evenB : Nat → Bool
  | 0 => true
  | n+1 => if evenB n then false else true

theorem fib5 : fib 5 = 5 := rfl

def pairs : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: r => pairs r + x + y

def zip2 : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a, b) :: zip2 as bs

def dbl : Nat → Nat
  | 0 => 0
  | n+1 => let r := dbl n; r + 2

def foo (acc : Nat) (n : Nat) : Nat :=
  match n with
  | 0 => acc
  | k+1 => foo (acc + 1) k

def addN : Nat → Nat → Nat
  | 0 => fun m => m
  | n+1 => fun m => addN n m + 1

def lim : Nat → Nat
  | 0 => 0
  | n+1 => if n > 5 then lim n else n

def Tree.count (p : Nat → Bool) : Tree → Nat
  | .leaf => 0
  | .node l x r => (if p x then 1 else 0) + count p l + count p r

def sumOpt : List (Option Nat) → Nat
  | [] => 0
  | none :: r => sumOpt r
  | some x :: r => x + sumOpt r

def t2 : List α → List β → List (α × β) := fun _ _ => []
def t3 : List α → List β → List (α × β)
  | _, _ => []
def t5 : List α → Nat
  | _ => 0
def a1 : Nat := let r := 1; r + 2
def a2 (n : Nat) : Nat := let r := n; r + 2

#check @f
#check @len
#check @app
#check @zip2
#check @Tree.count
#check @fib
#check @map2
#check @len3
#check @dbl
#check @t3
