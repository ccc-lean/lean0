namespace Geometry
def area (r : Nat) : Nat := r * r
def volume (r : Nat) : Nat := area r * r
end Geometry

open Geometry

def v : Nat := 100

namespace Inner
def v : Nat := 1
def use (v : Nat) : Nat := v + 1
def call : Nat := use v
end Inner

namespace A
namespace B
def deep : Nat := 5
end B
def callDeep : Nat := B.deep + 1
end A

def main : Nat := area 3 + volume 2 + Inner.call * 10 + v + A.callDeep
