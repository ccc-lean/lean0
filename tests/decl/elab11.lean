def c1 {m : Type u → Type v} {ε : Type u} [Monad m] {α : Type u} (r0 : m α) : m (Except ε α) := do
    let r ← r0
    pure (.ok r)
def c2 {m : Type u → Type v} {ε : Type u} [Monad m] {α : Type u} (r0 : m α) : m (Except ε α) := do
    let r ← r0
    match r with
    | a => pure (.ok a)
def c3 {m : Type u → Type v} {ε : Type u} [Monad m] {α : Type u} (r0 : α) : m (Except ε α) := do
    match r0 with
    | a => pure (.ok a)
def b1 {m : Type u → Type v} {ε : Type u} [Monad m] {α β : Type u} (r0 : m (Except ε α × Except ε β)) : m (Except ε (α × β)) := do
    let r ← r0
    match r with
    | (.ok a,    .ok b)    => pure (.ok (a, b))
    | (_, .error e) => pure (.error e)
    | (.error e, _) => pure (.error e)
def b2 {m : Type u → Type v} {ε : Type u} [Monad m] {α β : Type u} (r0 : m (Except ε α × Except ε β)) : m (Except ε (α × β)) := do
    let r ← r0
    match r with
    | (Except.ok a,    Except.ok b)    => pure (.ok (a, b))
    | (_, Except.error e) => pure (.error e)
    | (Except.error e, _) => pure (.error e)
def b3 {m : Type u → Type v} {ε : Type u} [Monad m] {α β : Type u} (r0 : m (Except ε α × Except ε β)) : m (Except ε (α × β)) :=
    r0 >>= fun r => match r with
    | (.ok a,    .ok b)    => pure (.ok (a, b))
    | (_, .error e) => pure (.error e)
    | (.error e, _) => pure (.error e)

def s1 : Nat × Nat := show _ × Nat from ⟨1, 2⟩
def s2 : Option (Nat × Nat) := show Option _ from some ⟨1, 2⟩
def s3 {ε : Type} : ExceptT ε Id (Nat × Nat) := show Id (Except ε _) from .ok ⟨1, 2⟩

def c4 (r0 : Nat) : Nat := match r0 with
  | a => a + 1
def c5 {m : Type → Type} [Monad m] (r0 : Nat) : m Nat := do
  match r0 with
  | a => pure (a + 1)
def c6 (r0 : Nat) : Nat := let a := r0; a + 1

def k (x : Option Nat) : Option Nat := id do
  let a ← x
  pure (a + 1)
#check @k
def u1 (xs : List Nat) : IO Unit := do
  for x in xs.map id do
    IO.println x
  unless xs.isEmpty do
    IO.println "nonempty"
#check @c1
#check @b3
#check @s3
#check @c4
#check @u1
