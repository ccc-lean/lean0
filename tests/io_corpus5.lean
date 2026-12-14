-- 型別類別與多型
class Shape (α : Type) where
  area : α → Float
  name : String

structure Sq where
  side : Float

structure Circle where
  r : Float

instance : Shape Sq where
  area s := s.side * s.side
  name := "square"

instance : Shape Circle where
  area c := 3.0 * c.r * c.r
  name := "circle"

def describe {α : Type} [Shape α] (x : α) : String :=
  s!"{Shape.name α}: {Shape.area x}"

def main : IO Unit := do
  IO.println (describe (Sq.mk 2.0))
  IO.println (describe (Circle.mk 1.0))
