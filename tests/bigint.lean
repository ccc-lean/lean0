def normLE (l : List Nat) : List Nat :=
  match l with
  | List.nil => List.nil
  | List.cons x xs =>
    (let r := (normLE xs)
     if x == 0 && List.isEmpty r then List.nil else List.cons x r)

def addL (a : List Nat) (b : List Nat) (carry : Nat) : List Nat :=
  match a, b with
  | List.nil, List.nil => if carry == 0 then List.nil else List.cons carry List.nil
  | List.cons x xs, List.cons y ys =>
    (let t := (x + y + carry)
     List.cons (t % 10) (addL xs ys (t / 10)))
  | _, _ => List.nil

def padTo (l : List Nat) (k : Nat) : List Nat :=
  if List.length l < k then padTo (List.append l (List.cons 0 List.nil)) k else l

def lAdd (a : List Nat) (b : List Nat) : List Nat :=
  (let k := (Nat.max (List.length a) (List.length b))
   normLE (addL (padTo a k) (padTo b k) 0))

def mulD (a : List Nat) (d : Nat) (carry : Nat) : List Nat :=
  match a with
  | List.nil => if carry == 0 then List.nil else List.cons carry List.nil
  | List.cons x xs =>
    (let t := (x * d + carry)
     List.cons (t % 10) (mulD xs d (t / 10)))

def mulZ (l : List Nat) (k : Nat) : List Nat :=
  if 0 < k then mulZ (List.cons 0 l) (k - 1) else l

def mulR (a : List Nat) (brev : List Nat) (k : Nat) (i : Nat) (acc : List Nat) : List Nat :=
  match brev with
  | List.nil => (if List.isEmpty acc then List.cons 0 List.nil else normLE acc)
  | List.cons d rest =>
    (let t := (lAdd acc (mulZ (mulD a d 0) (k - 1 - i)))
     mulR a rest k (i + 1) t)

def lMul (a : List Nat) (b : List Nat) : List Nat :=
  (let b2 := normLE b;
   let brev := (List.reverse b2);
   mulR (normLE a) brev (List.length brev) 0 List.nil)

def powL (n : Nat) (a : List Nat) : List Nat :=
  List.foldl (fun acc _ => lMul a acc) (List.cons 1 List.nil) (List.range n)

def ofNat (n : Nat) : List Nat :=
  if n < 10 then List.cons n List.nil else List.cons (n % 10) (ofNat (n / 10))

def fibStep (st : List (List Nat)) : List (List Nat) :=
  List.cons (List.getD st 1 (ofNat 0))
    (List.cons (lAdd (List.getD st 0 (ofNat 0)) (List.getD st 1 (ofNat 0))) List.nil)

def toStr (l : List Nat) : String :=
  match l with
  | List.nil => "0"
  | _ => List.foldl (fun s d => toString d ++ s) "" l

def main : Nat :=
  (if toStr (powL 100 (ofNat 2)) == "1267650600228229401496703205376" then 1 else 0)
  + (if toStr (List.getD (List.foldl (fun st _ => fibStep st) (List.cons (ofNat 0) (List.cons (ofNat 1) List.nil)) (List.range 100)) 0 (ofNat 0)) == "354224848179261915075" then 2 else 0)
  + (if toStr (lMul (ofNat 123456789) (ofNat 987654321)) == "121932631112635269" then 4 else 0)
  + (if toStr (lAdd (ofNat 999) (ofNat 1)) == "1000" then 8 else 0)
  + (if toStr (lMul (ofNat 999) (ofNat 0)) == "0" then 16 else 0)
  + (if toStr (powL 40 (ofNat 3)) == "12157665459056928801" then 32 else 0)
  + (if toStr (powL 63 (ofNat 2)) == "9223372036854775808" then 64 else 0)
