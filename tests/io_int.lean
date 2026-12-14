def main : IO Unit := do
  let a : Int := -7
  let b : Int := 2
  IO.println s!"{a / b} {a % b} {a.tdiv b} {a.tmod b} {(7:Int) / -2} {(7:Int) % -2} {a / 0} {a % 0}"
  IO.println s!"{a.toNat} {a.natAbs} {(5:Int).toNat} {Int.negSucc 3} {Int.ofNat 4} {-a} {a - b * 3}"
  IO.println s!"{decide (a < b)} {a == -7} {decide (a ≤ b)} {a != b}"
  let n : Nat := 5
  let c : Int := n
  IO.println s!"{c + a} {(n : Int) - 10} {Int.toNat (c - 10)} {(123456789012345678901234567890 : Int) * -3}"
  IO.println (toString (-3 : Int))
  IO.println s!"{[a, b]} {(some a)}"
  let x := -5
  IO.println s!"{x}"
  let big : Int := 4611686018427387903
  IO.println s!"{big + 1} {-big - 2} {(big + 1) - 1} {(big * big) / big} {(-(big * 3)) % 7} {(-(big * 3)) / 7}"
  IO.println s!"{(Int.ofNat n).sign} {(-3 : Int).sign} {(0:Int).sign} {Float.ofInt (-3)} {(-7 : Int).tdiv 2} {Int.toNat (-1)}"
