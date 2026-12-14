structure Box (α : Type) where
  val : α
def main : IO Unit := do
  let b : Box Nat := { val := "s" }
  IO.println s!"{b.val}"
