-- lean0.lean — MiniLean 自举编译器（Lean 4 子集）
--
-- 本文件有两个身份：
--   1. 合法的 Lean 4 程序：`lean --run lean0.lean <file>` 解释执行；
--   2. 子集编译器自己要编译的源码（自举）。遇到 `def main (` 即停止，
--      之后的宿主驱动（IO 部分）不属于子集。

-- ============ 0. 内建函数 ============
-- 子集里由 C 运行时实现（见 prelude），编译器不为它们生成代码，只生成 rt_<名字> 调用。

def natEq (a b : Nat) : Bool := a == b
def strEq (a b : String) : Bool := a == b
def strLen (s : String) : Nat := s.utf8ByteSize
def strByte (s : String) (i : Nat) : Nat :=
  if i < s.utf8ByteSize then (s.toUTF8.get! i).toNat else 0
def strSub (s : String) (i j : Nat) : String :=
  String.fromUTF8! (s.toUTF8.extract i (min j s.utf8ByteSize))
def natToStr (n : Nat) : String := toString n
def byteStr (b : Nat) : String := String.singleton (Char.ofNat b)

-- ============ 1. 数据类型 ============

inductive Tok where
  | id (s : String)
  | num (n : Nat)
  | str (s : String)
  | sym (s : String)
  | eof
  deriving Inhabited

inductive TL where
  | nil
  | cons (t : Tok) (r : TL)
  deriving Inhabited

inductive SL where
  | nil
  | cons (h : String) (t : SL)
  deriving Inhabited

-- ============ 0b. 类型 AST（先于声明定义）============
mutual
inductive Ty where
  | con (name : String) (args : TyL)
  | fn (a : Ty) (b : Ty)
  | gen (name : String)
  deriving Inhabited

inductive TyL where
  | nil
  | cons (h : Ty) (t : TyL)
  deriving Inhabited
end

mutual
inductive Expr where
  | nat (n : Nat)
  | str (s : String)
  | var (x : String)
  | call (f : String) (args : EL)
  | bin (op : String) (a : Expr) (b : Expr)
  | bnot (a : Expr)
  | ifE (c : Expr) (t : Expr) (f : Expr)
  | mat (s : Expr) (arms : AL)
  | letE (x : String) (v : Expr) (b : Expr)
  | lam (ps : SL) (body : Expr)
  | clo (name : String) (np : Nat) (caps : EL)
  deriving Inhabited

inductive EL where
  | nil
  | cons (h : Expr) (t : EL)
  deriving Inhabited

inductive AL where
  | nil
  | cons (cname : String) (vars : SL) (body : Expr) (rest : AL)
  deriving Inhabited
end

inductive CL where
  | nil
  | cons (cname : String) (ar : Nat) (tys : TyL) (rest : CL)
  deriving Inhabited

inductive Decl where
  | inductiveD (name : String) (cl : CL)
  | structD (name : String) (fields : SL) (ftys : TyL)
  | funcD (name : String) (ps : SL) (ptys : TyL) (ret : Ty) (body : Expr)
  | skipD
  | stopD
  | errD
  | localD (x : String)
  | lamD (name : String) (caps : SL) (ps : SL) (body : Expr)
  deriving Inhabited

inductive DL where
  | nil
  | cons (d : Decl) (rest : DL)
  deriving Inhabited

structure SP where
  sv : String
  pos : Nat
  deriving Inhabited

structure PE where
  ex : Expr
  rs : TL
  deriving Inhabited

structure AR where
  xs : EL
  rx : TL
  deriving Inhabited

structure SR where
  sl : SL
  rv : TL
  deriving Inhabited

structure DR where
  dd : Decl
  dr : TL
  deriving Inhabited

structure PT where
  pc : String
  pv : SL
  pr : TL
  deriving Inhabited

structure AA where
  al : AL
  ra : TL
  deriving Inhabited

structure CR where
  cn : Nat
  cr : TL
  deriving Inhabited

structure CLR where
  cl : CL
  clr : TL
  deriving Inhabited

-- ============ 2. 小工具 ============

def isLower (b : Nat) : Bool := !(b < 97) && (b < 123)
def isUpper (b : Nat) : Bool := !(b < 65) && (b < 91)
def isDigit (b : Nat) : Bool := !(b < 48) && (b < 58)
def isIdStart (b : Nat) : Bool := isLower b || isUpper b || natEq b 95
def isIdChar (b : Nat) : Bool := isIdStart b || isDigit b || natEq b 39
def isSpace (b : Nat) : Bool := natEq b 32 || natEq b 10 || natEq b 9 || natEq b 13

def isTwoSym (s : String) : Bool :=
  strEq s ":=" || strEq s "=>" || strEq s "++" || strEq s "&&" || strEq s "||" || strEq s "==" || strEq s "!=" || strEq s "<=" || strEq s ">=" || strEq s "::" || strEq s "->"

def isReserved (s : String) : Bool :=
  strEq s "def" || strEq s "partial" || strEq s "inductive" || strEq s "structure" || strEq s "where" || strEq s "deriving" || strEq s "mutual" || strEq s "end" || strEq s "if" || strEq s "then" || strEq s "else" || strEq s "match" || strEq s "with" || strEq s "let" || strEq s "private" || strEq s "protected" || strEq s "namespace" || strEq s "section" || strEq s "open" || strEq s "fun"

def isBuiltin (s : String) : Bool :=
  strEq s "natEq" || strEq s "strEq" || strEq s "strLen" || strEq s "strByte" || strEq s "strSub" || strEq s "natToStr" || strEq s "byteStr"

def tokOf (ts : TL) : Tok :=
  match ts with
  | TL.nil => Tok.eof
  | TL.cons t _ => t

def restOf (ts : TL) : TL :=
  match ts with
  | TL.nil => TL.nil
  | TL.cons _ r => r

def idText (t : Tok) : String :=
  match t with
  | Tok.id s => s
  | _ => ""

def symText (t : Tok) : String :=
  match t with
  | Tok.sym s => s
  | _ => ""

def isIdTok (t : Tok) : Bool :=
  match t with
  | Tok.id _ => true
  | _ => false

def isKw (t : Tok) (s : String) : Bool :=
  match t with
  | Tok.id x => strEq x s
  | _ => false

def isSym (t : Tok) (s : String) : Bool :=
  match t with
  | Tok.sym x => strEq x s
  | _ => false

def isEof (t : Tok) : Bool :=
  match t with
  | Tok.eof => true
  | _ => false

def isTopKw (t : Tok) : Bool :=
  isEof t || isKw t "def" || isKw t "partial" || isKw t "inductive" || isKw t "structure" || isKw t "mutual" || isKw t "end"

def eofTL : TL := TL.cons Tok.eof TL.nil

def binPrec (op : String) : Nat :=
  if strEq op "||" then 1
  else if strEq op "&&" then 2
  else if strEq op "==" || strEq op "!=" || strEq op "<" || strEq op ">" || strEq op "<=" || strEq op ">=" then 3
  else if strEq op "++" || strEq op "+" || strEq op "-" then 4
  else if strEq op "::" then 5
  else if strEq op "*" || strEq op "/" || strEq op "%" then 6
  else 0

def startsAtom (t : Tok) : Bool :=
  match t with
  | Tok.num _ => true
  | Tok.str _ => true
  | Tok.id s => !(isReserved s)
  | Tok.sym s => strEq s "(" || strEq s "!" || strEq s "["
  | Tok.eof => false

def isHeadId (s : String) : Bool :=
  !(isReserved s) && !(strEq s "true") && !(strEq s "false")

def elNil (xs : EL) : Bool :=
  match xs with
  | EL.nil => true
  | _ => false

def slIsNil (l : SL) : Bool :=
  match l with
  | SL.nil => true
  | _ => false

partial def slLen (l : SL) : Nat :=
  match l with
  | SL.nil => 0
  | SL.cons _ r => 1 + slLen r

def consSR (x : String) (r : SR) : SR :=
  match r with
  | SR.mk sl rv => SR.mk (SL.cons x sl) rv

def consAR (e : Expr) (ar : AR) : AR :=
  match ar with
  | AR.mk xs rx => AR.mk (EL.cons e xs) rx

partial def skipN (ts : TL) (k : Nat) : TL :=
  if natEq k 0 then ts else skipN (restOf ts) (k - 1)

partial def skipToTop (ts : TL) : TL :=
  if isTopKw (tokOf ts) then ts else skipToTop (restOf ts)

-- ============ 2b. 类型 AST ============
-- con：具名类型（可带参数，如 List Nat）；fn：函数类型；gen：类型变量（小写名）


structure TR where
  ty : Ty
  rs : TL
  deriving Inhabited

structure TAR where
  targs : TyL
  rs : TL
  deriving Inhabited

structure PBR where
  ps : SL
  ptys : TyL
  rs : TL
  deriving Inhabited

-- ============ 3. 词法分析 ============

partial def scanIdent (src : String) (pos : Nat) : Nat :=
  if isIdChar (strByte src pos) then scanIdent src (pos + 1)
  else if natEq (strByte src pos) 46 && isIdStart (strByte src (pos + 1)) then scanIdent src (pos + 1)
  else pos

partial def scanDigits (src : String) (pos : Nat) : Nat :=
  if isDigit (strByte src pos) then scanDigits src (pos + 1) else pos

partial def numVal (src : String) (pos : Nat) (stop : Nat) (acc : Nat) : Nat :=
  if pos < stop then numVal src (pos + 1) stop (acc * 10 + (strByte src pos - 48)) else acc

partial def skipBlock (src : String) (pos : Nat) : Nat :=
  if pos + 1 < strLen src then (if natEq (strByte src pos) 45 && natEq (strByte src (pos + 1)) 47 then pos + 2 else skipBlock src (pos + 1))
  else strLen src

partial def skipLine (src : String) (pos : Nat) : Nat :=
  if pos < strLen src then (if natEq (strByte src pos) 10 then pos else skipLine src (pos + 1)) else pos

def unesc (b : Nat) : String :=
  if natEq b 110 then "\n" else if natEq b 116 then "\t" else byteStr b

partial def strBody (src : String) (pos : Nat) (acc : String) : SP :=
  if natEq (strByte src pos) 34 then SP.mk acc (pos + 1)
  else if !(pos < strLen src) then SP.mk acc pos
  else if natEq (strByte src pos) 92 then strBody src (pos + 2) (acc ++ unesc (strByte src (pos + 1)))
  else strBody src (pos + 1) (acc ++ byteStr (strByte src pos))

def isTwoAt (src : String) (pos : Nat) : Bool :=
  strByte src (pos + 1) < 128 && isTwoSym (strSub src pos (pos + 2))

partial def revTL (l : TL) (acc : TL) : TL :=
  match l with
  | TL.nil => acc
  | TL.cons t r => revTL r (TL.cons t acc)

structure TP where
  tk : Tok
  np : Nat
  deriving Inhabited

def symTok (src : String) (pos : Nat) : TP :=
  if isTwoAt src pos then TP.mk (Tok.sym (strSub src pos (pos + 2))) (pos + 2)
  else TP.mk (Tok.sym (strSub src pos (pos + 1))) (pos + 1)

def charCode (src : String) (pos : Nat) : Nat :=
  if natEq (strByte src (pos + 1)) 92 then
    (if natEq (strByte src (pos + 2)) 110 then 10 else if natEq (strByte src (pos + 2)) 116 then 9 else strByte src (pos + 2))
  else strByte src (pos + 1)

def charEnd (src : String) (pos : Nat) : Nat :=
  if natEq (strByte src (pos + 1)) 92 then pos + 4 else pos + 3

-- 单个自递归函数：所有分支都是对自身的尾调用，便于解释器与 C 编译器优化
partial def lexAt (src : String) (pos : Nat) (acc : TL) : TL :=
  if !(pos < strLen src) then revTL (TL.cons Tok.eof acc) TL.nil
  else if natEq (strByte src pos) 226 && natEq (strByte src (pos + 1)) 134 && natEq (strByte src (pos + 2)) 146 then lexAt src (pos + 3) (TL.cons (Tok.sym "->") acc)
  else if !(strByte src pos < 128) then lexAt src (pos + 1) (TL.cons (Tok.sym "?") acc)
  else if isSpace (strByte src pos) then lexAt src (pos + 1) acc
  else if natEq (strByte src pos) 45 && natEq (strByte src (pos + 1)) 45 then lexAt src (skipLine src pos) acc
  else if natEq (strByte src pos) 47 && natEq (strByte src (pos + 1)) 45 then lexAt src (skipBlock src (pos + 2)) acc
  else if natEq (strByte src pos) 39 then lexAt src (charEnd src pos) (TL.cons (Tok.num (charCode src pos)) acc)
  else if isIdStart (strByte src pos) then lexAt src (scanIdent src pos) (TL.cons (Tok.id (strSub src pos (scanIdent src pos))) acc)
  else if isDigit (strByte src pos) then lexAt src (scanDigits src pos) (TL.cons (Tok.num (numVal src pos (scanDigits src pos) 0)) acc)
  else if natEq (strByte src pos) 34 then (match strBody src (pos + 1) "" with
    | SP.mk s p => lexAt src p (TL.cons (Tok.str s) acc))
  else (match symTok src pos with
    | TP.mk tk np => lexAt src np (TL.cons tk acc))

def lexFrom (src : String) (pos : Nat) : TL := lexAt src pos TL.nil

-- ============ 3b. 类型语法分析 ============

def isLowerName (s : String) : Bool := isLower (strByte s 0)

def startsTyAtom (t : Tok) : Bool :=
  match t with
  | Tok.id s => !(isReserved s)
  | Tok.sym s => strEq s "("
  | _ => false

mutual
partial def parseTyArrow (ts : TL) : TR :=
  match parseTyApp ts with
  | TR.mk a r => if isSym (tokOf r) "->" then parseTyArrowRhs a (parseTyArrow (restOf r)) else TR.mk a r

partial def parseTyArrowRhs (a : Ty) (p : TR) : TR :=
  match p with
  | TR.mk b r => TR.mk (Ty.fn a b) r

partial def parseTyApp (ts : TL) : TR :=
  match tokOf ts with
  | Tok.id s =>
    if isLowerName s then TR.mk (Ty.gen s) (restOf ts)
    else parseTyAppArgs s (parseTyArgs (restOf ts))
  | Tok.sym s => if strEq s "(" then parseTyParen (parseTyArrow (restOf ts)) else TR.mk (Ty.con "?" TyL.nil) TL.nil
  | _ => TR.mk (Ty.con "?" TyL.nil) TL.nil

partial def parseTyAppArgs (s : String) (p : TAR) : TR :=
  match p with
  | TAR.mk args r => TR.mk (Ty.con s args) r

partial def parseTyParen (p : TR) : TR :=
  match p with
  | TR.mk t r => if isSym (tokOf r) ")" then TR.mk t (restOf r) else TR.mk t TL.nil

partial def startsTyAt (ts : TL) : Bool :=
  startsTyAtom (tokOf ts) && !(isSym (tokOf (restOf ts)) ":")

partial def parseTyArgs (ts : TL) : TAR :=
  if startsTyAt ts then parseTyArgsOne (parseTyAtom ts)
  else TAR.mk TyL.nil ts

partial def parseTyArgsOne (p : TR) : TAR :=
  match p with
  | TR.mk t r => (match parseTyArgs r with | TAR.mk rest r2 => TAR.mk (TyL.cons t rest) r2)

partial def parseTyAtom (ts : TL) : TR :=
  match tokOf ts with
  | Tok.id s => if isLowerName s then TR.mk (Ty.gen s) (restOf ts) else TR.mk (Ty.con s TyL.nil) (restOf ts)
  | Tok.sym s => if strEq s "(" then parseTyParen (parseTyArrow (restOf ts)) else TR.mk (Ty.con "?" TyL.nil) TL.nil
  | _ => TR.mk (Ty.con "?" TyL.nil) TL.nil
end

-- ============ 4. 语法分析：表达式 ============
-- 约定：出错时把剩余 token 置为 TL.nil，错误在上层以 Decl.errD 报告。
-- 子集约束：嵌套的 match 一律加括号，本文件中 if/match 的分支也尽量只用函数调用。

def aliasName (s : String) : String :=
  if strEq s "some" then "Option.some" else if strEq s "none" then "Option.none" else s

def consE (e : Expr) (t : Expr) : Expr := Expr.call "List.cons" (EL.cons e (EL.cons t EL.nil))

def nilE : Expr := Expr.call "List.nil" EL.nil

def rhsPrec (op : String) : Nat := if strEq op "::" then binPrec op else binPrec op + 1

def mkBin (op : String) (a : Expr) (b : Expr) : Expr :=
  if strEq op "::" then consE a b else Expr.bin op a b

partial def parseLamPs (ts : TL) : SR :=
  if isIdTok (tokOf ts) then consSR (idText (tokOf ts)) (parseLamPs (restOf ts))
  else SR.mk SL.nil ts

partial def parsePatVars (ts : TL) : SR :=
  if isIdTok (tokOf ts) then consSR (idText (tokOf ts)) (parsePatVars (restOf ts))
  else SR.mk SL.nil ts

def parsePatAt (c : String) (ts : TL) : PT :=
  match parsePatVars ts with
  | SR.mk sl rv => PT.mk c sl rv

def parsePat (ts : TL) : PT :=
  if isSym (tokOf ts) "[" then PT.mk "List.nil" SL.nil (restOf (restOf ts))
  else if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) "::" then
    PT.mk "List.cons" (SL.cons (idText (tokOf ts)) (SL.cons (idText (tokOf (restOf (restOf ts)))) SL.nil)) (restOf (restOf (restOf ts)))
  else if isIdTok (tokOf ts) && strEq (idText (tokOf ts)) "none" then PT.mk "Option.none" SL.nil (restOf ts)
  else parsePatAt (aliasName (idText (tokOf ts))) (restOf ts)

def consArg (e : Expr) (ar : AR) : AR := consAR e ar

mutual
partial def parseExpr (ts : TL) : PE :=
  if isKw (tokOf ts) "let" then parseLet (restOf ts)
  else if isKw (tokOf ts) "if" then parseIf (restOf ts)
  else if isKw (tokOf ts) "match" then parseMatch (restOf ts)
  else parseExprAtom (parseAtom ts)

partial def parseExprAtom (p : PE) : PE :=
  match p with
  | PE.mk e r => parseBin 1 e r

partial def parseAtom (ts : TL) : PE :=
  match tokOf ts with
  | Tok.id s => if isHeadId s then parseCall s (restOf ts) else parseSimple ts
  | _ => parseSimple ts

partial def parseCall (s : String) (ts : TL) : PE :=
  parseCallDone s (parseArgs ts)

partial def parseCallDone (s : String) (ar : AR) : PE :=
  match ar with
  | AR.mk xs rx => if elNil xs && strEq (aliasName s) s then PE.mk (Expr.var s) rx else PE.mk (Expr.call (aliasName s) xs) rx

partial def parseArgs (ts : TL) : AR :=
  if startsAtom (tokOf ts) then parseArgsOne (parseSimple ts)
  else AR.mk EL.nil ts

partial def parseArgsOne (p : PE) : AR :=
  match p with
  | PE.mk e r => consArg e (parseArgs r)

partial def parseSimple (ts : TL) : PE :=
  match tokOf ts with
  | Tok.num n => PE.mk (Expr.nat n) (restOf ts)
  | Tok.str s => PE.mk (Expr.str s) (restOf ts)
  | Tok.id s =>
    if strEq s "true" then PE.mk (Expr.nat 1) (restOf ts)
    else if strEq s "false" then PE.mk (Expr.nat 0) (restOf ts)
    else if strEq s "fun" then parseLam (restOf ts)
    else if strEq s "none" then PE.mk (Expr.call "Option.none" EL.nil) (restOf ts)
    else if isReserved s then PE.mk (Expr.nat 0) TL.nil
    else PE.mk (Expr.var s) (restOf ts)
  | Tok.sym s =>
    if strEq s "(" then parseParen (restOf ts)
    else if strEq s "!" then parseBang (restOf ts)
    else if strEq s "[" then parseListLit (restOf ts)
    else PE.mk (Expr.nat 0) TL.nil
  | _ => PE.mk (Expr.nat 0) TL.nil

partial def parseParen (ts : TL) : PE :=
  parseParenEnd (parseExpr ts)

partial def parseParenEnd (p : PE) : PE :=
  match p with
  | PE.mk e r => if isSym (tokOf r) ")" then PE.mk e (restOf r) else PE.mk e TL.nil

partial def parseBang (ts : TL) : PE :=
  match parseSimple ts with
  | PE.mk e r => PE.mk (Expr.bnot e) r

partial def parseBin (minp : Nat) (lhs : Expr) (ts : TL) : PE :=
  if minp < binPrec (symText (tokOf ts)) + 1 && 0 < binPrec (symText (tokOf ts)) then
    parseBinStep (symText (tokOf ts)) minp lhs (restOf ts)
  else PE.mk lhs ts

partial def parseBinStep (op : String) (minp : Nat) (lhs : Expr) (ts : TL) : PE :=
  parseBinR op minp lhs (parseAtom ts)

partial def parseBinR (op : String) (minp : Nat) (lhs : Expr) (p : PE) : PE :=
  match p with
  | PE.mk rhs1 r1 => parseBinFin op minp lhs (parseBin (rhsPrec op) rhs1 r1)

partial def parseBinFin (op : String) (minp : Nat) (lhs : Expr) (p : PE) : PE :=
  match p with
  | PE.mk rhs r2 => parseBin minp (mkBin op lhs rhs) r2

partial def parseLet (ts : TL) : PE :=
  if isSym (tokOf (restOf ts)) ":=" then parseLetVal (idText (tokOf ts)) (parseExpr (restOf (restOf ts)))
  else PE.mk (Expr.nat 0) TL.nil

partial def parseLetVal (name : String) (p : PE) : PE :=
  match p with
  | PE.mk v r => parseLetBody name v (if isSym (tokOf r) ";" then restOf r else r)

partial def parseLetBody (name : String) (v : Expr) (ts : TL) : PE :=
  parseLetFin name v (parseExpr ts)

partial def parseLetFin (name : String) (v : Expr) (p : PE) : PE :=
  match p with
  | PE.mk b r => PE.mk (Expr.letE name v b) r

partial def parseListLit (ts : TL) : PE :=
  if isSym (tokOf ts) "]" then PE.mk nilE (restOf ts)
  else parseListElem (parseExpr ts)

partial def parseListElem (p : PE) : PE :=
  match p with
  | PE.mk e r =>
    if isSym (tokOf r) "," then parseListTail e (parseListLit (restOf r))
    else if isSym (tokOf r) "]" then PE.mk (consE e nilE) (restOf r)
    else PE.mk e TL.nil

partial def parseListTail (e : Expr) (p : PE) : PE :=
  match p with
  | PE.mk t r => PE.mk (consE e t) r

partial def parseLam (ts : TL) : PE :=
  match parseLamPs ts with
  | SR.mk ps rv => if isSym (tokOf rv) "=>" then parseLamBody ps (parseExpr (restOf rv)) else PE.mk (Expr.nat 0) TL.nil

partial def parseLamBody (ps : SL) (p : PE) : PE :=
  match p with
  | PE.mk b r => PE.mk (Expr.lam ps b) r

partial def parseIf (ts : TL) : PE :=
  parseIfCond (parseExpr ts)

partial def parseIfCond (p : PE) : PE :=
  match p with
  | PE.mk c r1 => if isKw (tokOf r1) "then" then parseIfThen c (parseExpr (restOf r1)) else PE.mk c TL.nil

partial def parseIfThen (c : Expr) (p : PE) : PE :=
  match p with
  | PE.mk t r2 => if isKw (tokOf r2) "else" then parseIfElse c t (parseExpr (restOf r2)) else PE.mk c TL.nil

partial def parseIfElse (c : Expr) (t : Expr) (p : PE) : PE :=
  match p with
  | PE.mk e r3 => PE.mk (Expr.ifE c t e) r3

partial def parseMatch (ts : TL) : PE :=
  parseMatchWith (parseExpr ts)

partial def parseMatchWith (p : PE) : PE :=
  match p with
  | PE.mk s r1 => if isKw (tokOf r1) "with" then parseMatchArms s (parseArms (restOf r1)) else PE.mk s TL.nil

partial def parseMatchArms (s : Expr) (aa : AA) : PE :=
  match aa with
  | AA.mk arms r2 => PE.mk (Expr.mat s arms) r2

partial def parseArms (ts : TL) : AA :=
  if isSym (tokOf ts) "|" then parseArm (restOf ts) else AA.mk AL.nil ts

partial def parseArm (ts : TL) : AA :=
  parseArmPat (parsePat ts)

partial def parseArmPat (pt : PT) : AA :=
  match pt with
  | PT.mk c vs r1 => if isSym (tokOf r1) "=>" then parseArmBody c vs (parseExpr (restOf r1)) else AA.mk AL.nil TL.nil

partial def parseArmBody (c : String) (vs : SL) (p : PE) : AA :=
  match p with
  | PE.mk body r2 => parseArmRest c vs body (parseArms r2)

partial def parseArmRest (c : String) (vs : SL) (body : Expr) (aa : AA) : AA :=
  match aa with
  | AA.mk rest r3 => AA.mk (AL.cons c vs body rest) r3
end

-- ============ 5. 语法分析：声明 ============

partial def slAppend (a : SL) (b : SL) : SL :=
  match a with
  | SL.nil => b
  | SL.cons h r => SL.cons h (slAppend r b)

partial def collectNames (ts : TL) : SR :=
  if isIdTok (tokOf ts) then consSR (idText (tokOf ts)) (collectNames (restOf ts))
  else SR.mk SL.nil ts

partial def tyRepHead (names : SL) (t : Ty) (rest : TyL) : TyL :=
  match names with
  | SL.nil => rest
  | SL.cons _ r => TyL.cons t (tyRepHead r t rest)

mutual
partial def parseParams (ts : TL) : PBR :=
  if isSym (tokOf ts) "(" then parseBinderNames (restOf ts)
  else PBR.mk SL.nil TyL.nil ts

partial def parseBinderNames (ts : TL) : PBR :=
  match collectNames ts with
  | SR.mk names r => parseBinderTy names r

partial def parseBinderTy (names : SL) (ts : TL) : PBR :=
  if isSym (tokOf ts) ":" then parseBinderTyDone names (parseTyArrow (restOf ts))
  else PBR.mk SL.nil TyL.nil ts

partial def parseBinderTyDone (names : SL) (p : TR) : PBR :=
  match p with
  | TR.mk t r => (match parseParams (if isSym (tokOf r) ")" then restOf r else r) with
    | PBR.mk ps2 ts2 rs2 => PBR.mk (slAppend names ps2) (tyRepHead names t ts2) rs2)
end

def consCL (cname : String) (n : Nat) (tys : TyL) (c : CLR) : CLR :=
  match c with
  | CLR.mk cl clr => CLR.mk (CL.cons cname n tys cl) clr

mutual
partial def parseCtors (ts : TL) : CLR :=
  if isSym (tokOf ts) "|" then parseCtorGroups (idText (tokOf (restOf ts))) (parseParams (skipN ts 2))
  else CLR.mk CL.nil ts

partial def parseCtorGroups (cname : String) (pb : PBR) : CLR :=
  match pb with
  | PBR.mk ps tys r => consCL cname (slLen ps) tys (parseCtors r)
end

mutual
partial def parseFields (ts : TL) : PBR :=
  if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":" then parseFieldsTy (idText (tokOf ts)) (parseTyArrow (skipN ts 2))
  else PBR.mk SL.nil TyL.nil ts

partial def parseFieldsTy (nm : String) (p : TR) : PBR :=
  match p with
  | TR.mk t r => (match parseFields r with | PBR.mk ps2 ts2 rs2 => PBR.mk (SL.cons nm ps2) (TyL.cons t ts2) rs2)
end

partial def skipBinderType (ts : TL) (depth : Nat) : TL :=
  if isEof (tokOf ts) then ts
  else if isSym (tokOf ts) "(" then skipBinderType (restOf ts) (depth + 1)
  else if isSym (tokOf ts) ")" then (if natEq depth 0 then restOf ts else skipBinderType (restOf ts) (depth - 1))
  else skipBinderType (restOf ts) depth


partial def skipToAssign (ts : TL) : TL :=
  if isSym (tokOf ts) ":=" then restOf ts
  else if isTopKw (tokOf ts) then ts
  else skipToAssign (restOf ts)

def parseInductiveDR (name : String) (c : CLR) : DR :=
  match c with
  | CLR.mk cl clr => DR.mk (Decl.inductiveD name cl) (skipToTop clr)

def parseStructDR (name : String) (f : PBR) : DR :=
  match f with
  | PBR.mk sl tys rv => DR.mk (Decl.structD name sl tys) (skipToTop rv)

def parseDefFin (name : String) (ps : SL) (ptys : TyL) (ret : Ty) (p : PE) : DR :=
  match p with
  | PE.mk e r => DR.mk (Decl.funcD name ps ptys ret e) r

def parseDefBody (name : String) (ps : SL) (ptys : TyL) (ret : Ty) (ts : TL) : DR :=
  parseDefFin name ps ptys ret (parseExpr ts)

def parseDefRetTy (name : String) (ps : SL) (ptys : TyL) (p : TR) : DR :=
  match p with
  | TR.mk t r => if isSym (tokOf r) ":=" then parseDefBody name ps ptys t (restOf r) else DR.mk Decl.errD TL.nil

def parseDefRet (name : String) (ps : SL) (ptys : TyL) (ts : TL) : DR :=
  if isSym (tokOf ts) ":=" then parseDefBody name ps ptys (Ty.con "?" TyL.nil) (restOf ts)
  else if isSym (tokOf ts) ":" then parseDefRetTy name ps ptys (parseTyArrow (restOf ts))
  else DR.mk Decl.errD TL.nil

def parseDefType (name : String) (pb : PBR) : DR :=
  match pb with
  | PBR.mk ps ptys ts => parseDefRet name ps ptys ts

def parseInductive (ts : TL) : DR :=
  if isKw (tokOf (restOf ts)) "where" then parseInductiveDR (idText (tokOf ts)) (parseCtors (skipN ts 2))
  else DR.mk Decl.errD TL.nil

def parseStructure (ts : TL) : DR :=
  if isKw (tokOf (restOf ts)) "where" then parseStructDR (idText (tokOf ts)) (parseFields (skipN ts 2))
  else DR.mk Decl.errD TL.nil

def parseDef (ts : TL) : DR :=
  if strEq (idText (tokOf ts)) "main" && isSym (tokOf (restOf ts)) "(" then DR.mk Decl.stopD eofTL
  else if isBuiltin (idText (tokOf ts)) then DR.mk Decl.skipD (skipToTop (restOf ts))
  else parseDefType (idText (tokOf ts)) (parseParams (restOf ts))

partial def skipAttr (ts : TL) : TL :=
  if isSym (tokOf ts) "]" then restOf ts
  else if isEof (tokOf ts) then ts
  else skipAttr (restOf ts)

def parseDecl (ts : TL) : DR :=
  if isKw (tokOf ts) "inductive" then parseInductive (restOf ts)
  else if isKw (tokOf ts) "structure" then parseStructure (restOf ts)
  else if isKw (tokOf ts) "partial" then parseDef (restOf (restOf ts))
  else if isKw (tokOf ts) "def" then parseDef (restOf ts)
  else if isKw (tokOf ts) "mutual" || isKw (tokOf ts) "end" || isKw (tokOf ts) "section" || isKw (tokOf ts) "namespace" || isKw (tokOf ts) "open" then DR.mk Decl.skipD (skipToTop (restOf ts))
  else if isKw (tokOf ts) "private" || isKw (tokOf ts) "protected" then DR.mk Decl.skipD (restOf ts)
  else if isSym (tokOf ts) "@" then DR.mk Decl.skipD (skipAttr (restOf ts))
  else if isSym (tokOf ts) "#" then DR.mk Decl.skipD (skipToTop (restOf ts))
  else DR.mk Decl.errD TL.nil

mutual
partial def parseProgram (ts : TL) : DL :=
  match ts with
  | TL.nil => DL.cons Decl.errD DL.nil
  | TL.cons t _ => if isEof t then DL.nil else parseProgramDR (parseDecl ts)

partial def parseProgramDR (p : DR) : DL :=
  match p with
  | DR.mk d r => DL.cons d (parseProgram r)
end

-- ============ 6. 代码生成：查找与字符串工具 ============
-- 查找函数返回 "下标+1"，0 表示未找到。

partial def clTag (tn : String) (cl : CL) (name : String) (i : Nat) : Nat :=
  match cl with
  | CL.nil => 0
  | CL.cons cn _ _ rest => if strEq (tn ++ "." ++ cn) name then i + 1 else clTag tn rest name (i + 1)

def declCtorTag (d : Decl) (name : String) : Nat :=
  match d with
  | Decl.inductiveD tn cl => clTag tn cl name 0
  | Decl.structD sn _ _ => if strEq name (sn ++ ".mk") then 1 else 0
  | _ => 0

partial def ctorTag (ds : DL) (name : String) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons d rest => if natEq (declCtorTag d name) 0 then ctorTag rest name else declCtorTag d name

def declFnArity (d : Decl) (name : String) : Nat :=
  match d with
  | Decl.funcD n ps _ _ _ => if strEq n name then slLen ps + 1 else 0
  | _ => 0

partial def fnArity (ds : DL) (name : String) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons d rest => if natEq (declFnArity d name) 0 then fnArity rest name else declFnArity d name

partial def slIndex (l : SL) (f : String) (i : Nat) : Nat :=
  match l with
  | SL.nil => 0
  | SL.cons h rest => if strEq h f then i + 1 else slIndex rest f (i + 1)

def declFieldIdx (d : Decl) (f : String) : Nat :=
  match d with
  | Decl.structD _ sl _ => slIndex sl f 0
  | _ => 0

partial def fieldIdx (ds : DL) (f : String) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons d rest => if natEq (declFieldIdx d f) 0 then fieldIdx rest f else declFieldIdx d f

partial def splitDot (s : String) (i : Nat) (st : Nat) : SL :=
  if i < strLen s then
    (if natEq (strByte s i) 46 then SL.cons (strSub s st i) (splitDot s (i + 1) (i + 1)) else splitDot s (i + 1) st)
  else SL.cons (strSub s st i) SL.nil

def slMulti (l : SL) : Bool :=
  match l with
  | SL.cons _ r => !(slIsNil r)
  | SL.nil => false

def hasDot (s : String) : Bool := slMulti (splitDot s 0 0)

def isUpperStart (s : String) : Bool := isUpper (strByte s 0)

partial def mangle (s : String) : String :=
  if strLen s < 1 then ""
  else (if natEq (strByte s 0) 46 then "_" else strSub s 0 1) ++ mangle (strSub s 1 (strLen s))

partial def projChain (ds : DL) (cur : String) (fs : SL) : String :=
  match fs with
  | SL.nil => cur
  | SL.cons f rest =>
    if natEq (fieldIdx ds f) 0 then "__undefined_field_" ++ mangle f
    else projChain ds ("(((Node*)(" ++ cur ++ "))->f[" ++ natToStr (fieldIdx ds f - 1) ++ "])") rest

def genProj (ds : DL) (x : String) : String :=
  match splitDot x 0 0 with
  | SL.cons h t => projChain ds ("v_" ++ h) t
  | SL.nil => "v_" ++ x

def octal (b : Nat) : String :=
  "\\" ++ natToStr (b / 64) ++ natToStr ((b / 8) % 8) ++ natToStr (b % 8)

def byteEsc (b : Nat) : String :=
  if natEq b 34 then "\\\""
  else if natEq b 92 then "\\\\"
  else if (b < 32) || (127 < b) then octal b
  else byteStr b

partial def escBytes (s : String) (i : Nat) (acc : String) : String :=
  if i < strLen s then escBytes s (i + 1) (acc ++ byteEsc (strByte s i)) else acc

def cstr (s : String) : String := "\"" ++ escBytes s 0 "" ++ "\""

partial def paramsRest (ps : SL) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p rest => ", V v_" ++ p ++ paramsRest rest

def paramsDecl (ps : SL) : String :=
  match ps with
  | SL.nil => "void"
  | SL.cons p rest => "V v_" ++ p ++ paramsRest rest

partial def bindVars (d : Nat) (vs : SL) (i : Nat) : String :=
  match vs with
  | SL.nil => ""
  | SL.cons v rest =>
    (if strEq v "_" then "" else "V v_" ++ v ++ " = ((Node*)_s" ++ natToStr d ++ ")->f[" ++ natToStr i ++ "]; ") ++ bindVars d rest (i + 1)

def caseTag (ds : DL) (cname : String) : String :=
  if 0 < ctorTag ds cname then natToStr (ctorTag ds cname - 1) else "__undefined_" ++ mangle cname

-- ============ 6b. Lambda 提升（闭包转换）============
-- 每个 fun 变成顶层的 lamD（参数 = 捕获变量 ++ 形参），表达式处换成 clo（闭包对象）。
-- 捕获：外层所有可见的局部名（去重；去掉 _ 与被形参遮蔽的名字）。

partial def slHas (l : SL) (x : String) : Bool :=
  match l with
  | SL.nil => false
  | SL.cons h r => strEq h x || slHas r x

partial def slAddVars (vs : SL) (sc : SL) : SL :=
  match vs with
  | SL.nil => sc
  | SL.cons v r => if strEq v "_" then slAddVars r sc else slAddVars r (SL.cons v sc)

partial def capsGo (sc : SL) (acc : SL) (ps : SL) : SL :=
  match sc with
  | SL.nil => acc
  | SL.cons v r => if strEq v "_" || slHas ps v || slHas acc v then capsGo r acc ps else capsGo r (SL.cons v acc) ps

def capsOf (sc : SL) (ps : SL) : SL := capsGo sc SL.nil ps

partial def elLen (xs : EL) : Nat :=
  match xs with
  | EL.nil => 0
  | EL.cons _ r => 1 + elLen r

partial def takeEL (xs : EL) (k : Nat) : EL :=
  match xs with
  | EL.nil => EL.nil
  | EL.cons e r => if natEq k 0 then EL.nil else EL.cons e (takeEL r (k - 1))

partial def dropEL (xs : EL) (k : Nat) : EL :=
  match xs with
  | EL.nil => EL.nil
  | EL.cons _ r => if natEq k 0 then xs else dropEL r (k - 1)

partial def capsExprs (caps : SL) : EL :=
  match caps with
  | SL.nil => EL.nil
  | SL.cons v r => EL.cons (Expr.var v) (capsExprs r)

partial def addLocals (vs : SL) (ds : DL) : DL :=
  match vs with
  | SL.nil => ds
  | SL.cons v r => if strEq v "_" then addLocals r ds else DL.cons (Decl.localD v) (addLocals r ds)

partial def isLocalIn (ds : DL) (x : String) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.localD v => strEq v x || isLocalIn r x
    | _ => isLocalIn r x)

partial def appendDL (a : DL) (b : DL) : DL :=
  match a with
  | DL.nil => b
  | DL.cons d r => DL.cons d (appendDL r b)

def lamName (pre : String) (n : Nat) : String := pre ++ "_lam" ++ natToStr n

partial def cloArgsFrom (k : Nat) (ncap : Nat) (np : Nat) : String :=
  if k < ncap + np then (if natEq k 0 then "" else ", ") ++ (if k < ncap then "((Node*)self)->f[" ++ natToStr (2 + k) ++ "]" else "a[" ++ natToStr (k - ncap) ++ "]") ++ cloArgsFrom (k + 1) ncap np
  else ""

structure LR where
  le : Expr
  ln : Nat
  lx : DL
  deriving Inhabited

structure LRL where
  lxs : EL
  ln : Nat
  lx : DL
  deriving Inhabited

structure LRA where
  las : AL
  ln : Nat
  lx : DL
  deriving Inhabited

mutual
partial def liftE (sc : SL) (pre : String) (n : Nat) (e : Expr) : LR :=
  match e with
  | Expr.call f xs => (match liftEL sc pre n xs with | LRL.mk xs2 n2 x2 => LR.mk (Expr.call f xs2) n2 x2)
  | Expr.bin op a b => (match liftE sc pre n a with | LR.mk ea n1 x1 => (match liftE sc pre n1 b with | LR.mk eb n2 x2 => LR.mk (Expr.bin op ea eb) n2 (appendDL x1 x2)))
  | Expr.bnot a => (match liftE sc pre n a with | LR.mk ea n1 x1 => LR.mk (Expr.bnot ea) n1 x1)
  | Expr.ifE c t f => (match liftE sc pre n c with | LR.mk ec n1 x1 => (match liftE sc pre n1 t with | LR.mk et n2 x2 => (match liftE sc pre n2 f with | LR.mk ef n3 x3 => LR.mk (Expr.ifE ec et ef) n3 (appendDL x1 (appendDL x2 x3)))))
  | Expr.mat s arms => (match liftE sc pre n s with | LR.mk es n1 x1 => (match liftAL sc pre n1 arms with | LRA.mk as2 n2 x2 => LR.mk (Expr.mat es as2) n2 (appendDL x1 x2)))
  | Expr.letE x v b => (match liftE sc pre n v with | LR.mk ev n1 x1 => (match liftE (SL.cons x sc) pre n1 b with | LR.mk eb n2 x2 => LR.mk (Expr.letE x ev eb) n2 (appendDL x1 x2)))
  | Expr.lam ps b => (match liftE (slAddVars ps sc) pre (n + 1) b with | LR.mk eb n2 x2 => LR.mk (Expr.clo (lamName pre n) (slLen ps) (capsExprs (capsOf sc ps))) n2 (appendDL x2 (DL.cons (Decl.lamD (lamName pre n) (capsOf sc ps) ps eb) DL.nil)))
  | _ => LR.mk e n DL.nil

partial def liftEL (sc : SL) (pre : String) (n : Nat) (xs : EL) : LRL :=
  match xs with
  | EL.nil => LRL.mk EL.nil n DL.nil
  | EL.cons e r => (match liftE sc pre n e with | LR.mk e2 n1 x1 => (match liftEL sc pre n1 r with | LRL.mk r2 n2 x2 => LRL.mk (EL.cons e2 r2) n2 (appendDL x1 x2)))

partial def liftAL (sc : SL) (pre : String) (n : Nat) (arms : AL) : LRA :=
  match arms with
  | AL.nil => LRA.mk AL.nil n DL.nil
  | AL.cons cn vs body rest => (match liftE (slAddVars vs sc) pre n body with | LR.mk b2 n1 x1 => (match liftAL sc pre n1 rest with | LRA.mk r2 n2 x2 => LRA.mk (AL.cons cn vs b2 r2) n2 (appendDL x1 x2)))
end

partial def liftDecls (cur : DL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD nm ps ptys ret body => (match liftE ps nm 0 body with | LR.mk b2 _ x1 => DL.cons (Decl.funcD nm ps ptys ret b2) (appendDL x1 (liftDecls r)))
    | _ => DL.cons d (liftDecls r))

def liftProg (ds : DL) : DL := liftDecls ds

-- ============ 7. 代码生成：表达式 ============
-- 每个值在 C 中都是 V（intptr_t）。d 是 match 嵌套深度，用于生成不重名的 _s<d>/_r<d>。

def isStrE (e : Expr) : Bool :=
  match e with
  | Expr.str _ => true
  | Expr.bin op _ _ => strEq op "++"
  | Expr.call f _ => strEq f "strSub" || strEq f "natToStr" || strEq f "byteStr"
  | _ => false

mutual
partial def genExpr (ds : DL) (d : Nat) (e : Expr) : String :=
  match e with
  | Expr.nat n => "((V)" ++ natToStr n ++ ")"
  | Expr.str s => "rt_mk(" ++ cstr s ++ ", " ++ natToStr (strLen s) ++ ")"
  | Expr.var x => genVar ds d x
  | Expr.call f xs => genCall ds d f xs
  | Expr.bin op a b => genBin ds d op a b
  | Expr.bnot a => "(!" ++ genExpr ds d a ++ ")"
  | Expr.ifE c t f => "((" ++ genExpr ds d c ++ ") ? (" ++ genExpr ds d t ++ ") : (" ++ genExpr ds d f ++ "))"
  | Expr.mat s arms => genMatch ds d s arms
  | Expr.lam _ _ => "((V)0)"
  | Expr.clo nm np caps => "rt_clo((void*)clo_" ++ mangle nm ++ ", " ++ natToStr np ++ ", " ++ natToStr (elLen caps) ++ ", " ++ capsArr ds d caps ++ ")"
  | Expr.letE x v b => "({ V _l" ++ natToStr d ++ " = " ++ genExpr ds d v ++ "; V v_" ++ x ++ " = _l" ++ natToStr d ++ "; " ++ genExpr (DL.cons (Decl.localD x) ds) d b ++ "; })"

partial def genVar (ds : DL) (d : Nat) (x : String) : String :=
  if isLocalIn ds x then "v_" ++ x
  else if hasDot x then (if isUpperStart x then genCall ds d x EL.nil else genProj ds x)
  else if isUpperStart x then genCall ds d x EL.nil
  else if natEq (fnArity ds x) 1 then genCall ds d x EL.nil
  else "v_" ++ x

partial def genCall (ds : DL) (d : Nat) (f : String) (xs : EL) : String :=
  if isLocalIn ds f && !(elNil xs) then "rt_apply(v_" ++ f ++ ", " ++ natToStr (elLen xs) ++ ", (V[]){" ++ genArgs ds d xs ++ "})"
  else if strEq f "Char.toNat" || strEq f "Char.ofNat" then genIdArg ds d xs
  else if isBuiltin f then "rt_" ++ f ++ "(" ++ genArgs ds d xs ++ ")"
  else if 0 < ctorTag ds f then "c_" ++ mangle f ++ "(" ++ genArgs ds d xs ++ ")"
  else if 0 < fnArity ds f then genFnCall ds d f xs (fnArity ds f - 1)
  else "__undefined_" ++ mangle f

partial def genFnCall (ds : DL) (d : Nat) (f : String) (xs : EL) (p : Nat) : String :=
  if elLen xs <= p then "f_" ++ mangle f ++ "(" ++ genArgs ds d xs ++ ")"
  else "rt_apply(f_" ++ mangle f ++ "(" ++ genArgs ds d (takeEL xs p) ++ "), " ++ natToStr (elLen xs - p) ++ ", (V[]){" ++ genArgs ds d (dropEL xs p) ++ "})"

partial def capsArr (ds : DL) (d : Nat) (caps : EL) : String :=
  if elNil caps then "(V[]){0}" else "(V[]){" ++ genArgs ds d caps ++ ", 0}"

partial def genIdArg (ds : DL) (d : Nat) (xs : EL) : String :=
  match xs with
  | EL.cons e _ => genExpr ds d e
  | EL.nil => "((V)0)"

partial def genArgs (ds : DL) (d : Nat) (xs : EL) : String :=
  match xs with
  | EL.nil => ""
  | EL.cons e rest => genExpr ds d e ++ genArgsRest ds d rest

partial def genArgsRest (ds : DL) (d : Nat) (xs : EL) : String :=
  match xs with
  | EL.nil => ""
  | EL.cons e rest => ", " ++ genExpr ds d e ++ genArgsRest ds d rest

partial def genStrEq (ds : DL) (d : Nat) (op : String) (a : Expr) (b : Expr) : String :=
  if strEq op "==" then "rt_strEq(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else "(!rt_strEq(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ "))"

partial def genBin (ds : DL) (d : Nat) (op : String) (a : Expr) (b : Expr) : String :=
  if (strEq op "==" || strEq op "!=") && (isStrE a || isStrE b) then genStrEq ds d op a b
  else if strEq op "-" then "rt_nsub(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "/" then "rt_ndiv(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "%" then "rt_nmod(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "++" then "rt_strCat(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else "(" ++ genExpr ds d a ++ " " ++ op ++ " " ++ genExpr ds d b ++ ")"

partial def genMatch (ds : DL) (d : Nat) (s : Expr) (arms : AL) : String :=
  "({ Node *_s" ++ natToStr d ++ " = (Node*)(" ++ genExpr ds (d + 1) s ++ "); V _r" ++ natToStr d ++ " = 0; switch (_s" ++ natToStr d ++ "->tag) { " ++ genArms ds d arms ++ "} _r" ++ natToStr d ++ "; })"

partial def genArms (ds : DL) (d : Nat) (arms : AL) : String :=
  match arms with
  | AL.nil => ""
  | AL.cons cn vs body rest => genArm ds d cn vs body ++ genArms ds d rest

partial def genArm (ds : DL) (d : Nat) (cn : String) (vs : SL) (body : Expr) : String :=
  if strEq cn "_" then "default: { _r" ++ natToStr d ++ " = " ++ genExpr ds (d + 1) body ++ "; break; } "
  else "case " ++ caseTag ds cn ++ ": { " ++ bindVars d vs 0 ++ "_r" ++ natToStr d ++ " = " ++ genExpr (addLocals vs ds) (d + 1) body ++ "; break; } "
end

-- ============ 8. 代码生成：声明 ============

partial def argsDeclFrom (n : Nat) (i : Nat) : String :=
  if i < n then (if natEq i 0 then "" else ", ") ++ "V a" ++ natToStr i ++ argsDeclFrom n (i + 1)
  else ""

def ctorParams (n : Nat) : String :=
  if n < 1 then "void" else argsDeclFrom n 0

partial def argVals (n : Nat) (i : Nat) : String :=
  if i < n then (if natEq i 0 then "" else ", ") ++ "a" ++ natToStr i ++ argVals n (i + 1)
  else ""

def ctorBody (n : Nat) (tag : Nat) : String :=
  if n < 1 then "return rt_node(" ++ natToStr tag ++ ", 0, 0);"
  else "V f[] = {" ++ argVals n 0 ++ "}; return rt_node(" ++ natToStr tag ++ ", " ++ natToStr n ++ ", f);"

def genCtorFn (cn : String) (n : Nat) (tag : Nat) : String :=
  "static V c_" ++ mangle cn ++ "(" ++ ctorParams n ++ ") { " ++ ctorBody n tag ++ " }\n"

partial def genCtorList (tn : String) (cl : CL) (i : Nat) : String :=
  match cl with
  | CL.nil => ""
  | CL.cons cn ar _ rest => genCtorFn (tn ++ "." ++ cn) ar i ++ genCtorList tn rest (i + 1)

def genCtorD (d : Decl) : String :=
  match d with
  | Decl.inductiveD tn cl => genCtorList tn cl 0
  | Decl.structD sn sl _ => genCtorFn (sn ++ ".mk") (slLen sl) 0
  | _ => ""

partial def genCtorsAll (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d rest => genCtorD d ++ genCtorsAll rest

def genProtoD (d : Decl) : String :=
  match d with
  | Decl.funcD n ps _ _ _ => "V f_" ++ mangle n ++ "(" ++ paramsDecl ps ++ ");\n"
  | Decl.lamD nm caps ps _ => "V f_" ++ mangle nm ++ "(" ++ paramsDecl (slAppend caps ps) ++ ");\nstatic V clo_" ++ mangle nm ++ "(V, V *);\n"
  | _ => ""

partial def genProtosAll (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d rest => genProtoD d ++ genProtosAll rest

def genFnD (ds : DL) (d : Decl) : String :=
  match d with
  | Decl.funcD n ps _ _ body => "V f_" ++ mangle n ++ "(" ++ paramsDecl ps ++ ") { return " ++ genExpr (addLocals ps ds) 0 body ++ "; }\n"
  | Decl.lamD nm caps ps body => "V f_" ++ mangle nm ++ "(" ++ paramsDecl (slAppend caps ps) ++ ") { return " ++ genExpr (addLocals (slAppend caps ps) ds) 0 body ++ "; }\nstatic V clo_" ++ mangle nm ++ "(V self, V *a) { return f_" ++ mangle nm ++ "(" ++ cloArgsFrom 0 (slLen caps) (slLen ps) ++ "); }\n"
  | Decl.errD => "#error syntax error\n"
  | _ => ""

partial def genFnsFrom (ds : DL) (cur : DL) : String :=
  match cur with
  | DL.nil => ""
  | DL.cons d rest => genFnD ds d ++ genFnsFrom ds rest

def genFnsAll (ds : DL) : String := genFnsFrom ds ds

def genDriver (ds : DL) : String :=
  if natEq (fnArity ds "main") 1 then "int main(void) { printf(\"%lld\\n\", (long long)f_main()); return 0; }\n"
  else if natEq (fnArity ds "compile") 2 then "int main(int argc, char **argv) { rt_print(f_compile(rt_readfile(argv[argc - 1]))); return 0; }\n"
  else ""

-- ============ 9. C 运行时（prelude）与入口 ============

def prelude : String := "#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef intptr_t V;
typedef struct { long n; const char *p; } Str;
typedef struct { long tag; V f[]; } Node;
static Str *rt_s(V v) { return (Str *)v; }
static V rt_mk(const char *p, long n) { Str *s = malloc(sizeof(Str)); char *q = malloc(n + 1); memcpy(q, p, n); q[n] = 0; s->n = n; s->p = q; return (V)s; }
static V rt_node(long tag, long n, V *f) { Node *x = malloc(sizeof(Node) + n * sizeof(V)); long i; x->tag = tag; for (i = 0; i < n; i++) x->f[i] = f[i]; return (V)x; }
static V rt_strLen(V s) { return rt_s(s)->n; }
static V rt_strByte(V s, V i) { return i < rt_s(s)->n ? (unsigned char)rt_s(s)->p[i] : 0; }
static V rt_strSub(V s, V i, V j) { long n = rt_s(s)->n; if (j > n) j = n; if (i >= j) return rt_mk(\"\", 0); return rt_mk(rt_s(s)->p + i, j - i); }
static V rt_strCat(V a, V b) { long na = rt_s(a)->n, nb = rt_s(b)->n; char *q = malloc(na + nb + 1); Str *s = malloc(sizeof(Str)); memcpy(q, rt_s(a)->p, na); memcpy(q + na, rt_s(b)->p, nb); q[na + nb] = 0; s->n = na + nb; s->p = q; return (V)s; }
static V rt_strEq(V a, V b) { return rt_s(a)->n == rt_s(b)->n && memcmp(rt_s(a)->p, rt_s(b)->p, rt_s(a)->n) == 0; }
static V rt_natEq(V a, V b) { return a == b; }
static V rt_natToStr(V n) { char buf[32]; snprintf(buf, sizeof buf, \"%lld\", (long long)n); return rt_mk(buf, strlen(buf)); }
static V rt_byteStr(V b) { char c = (char)b; return rt_mk(&c, 1); }
static V rt_nsub(V a, V b) { return a > b ? a - b : 0; }
static V rt_ndiv(V a, V b) { return b == 0 ? 0 : a / b; }
static V rt_nmod(V a, V b) { return b == 0 ? a : a % b; }
static V rt_readfile(const char *path) { FILE *f = fopen(path, \"rb\"); long n; char *q; if (!f) { fprintf(stderr, \"cannot open %s\\n\", path); exit(1); } fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET); q = malloc(n + 1); fread(q, 1, n, f); fclose(f); return rt_mk(q, n); }
static V rt_clo(void *fp, V np, V nc, V *caps) { V f[64]; long i; f[0] = (V)fp; f[1] = np; for (i = 0; i < nc; i++) f[2 + i] = caps[i]; return rt_node(1000000007L, 2 + nc, f); } static V rt_apply(V c, V n, V *a) { Node *x = (Node *)c; if (n != x->f[1]) exit(1); return ((V (*)(V, V *))(void *)x->f[0])(c, a); }
static void rt_print(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); }
"

def genProgram (ds : DL) : String :=
  prelude ++ genCtorsAll ds ++ genProtosAll ds ++ genFnsAll ds ++ genDriver ds

def preludeSrc : String := "inductive List where\n  | nil\n  | cons (h : Nat) (t : Nat)\n  deriving Inhabited\ninductive Option where\n  | none\n  | some (x : Nat)\n  deriving Inhabited\n"

def compile (src : String) : String :=
  genProgram (liftProg (parseProgram (lexFrom (preludeSrc ++ src) 0)))

mutual
partial def showTy (t : Ty) : String :=
  match t with
  | Ty.con n args => (match args with | TyL.nil => n | _ => "(" ++ n ++ showArgs args ++ ")")
  | Ty.fn a b => "(" ++ showTy a ++ " -> " ++ showTy b ++ ")"
  | Ty.gen g => "'" ++ g

partial def showArgs (l : TyL) : String :=
  match l with
  | TyL.nil => ""
  | TyL.cons h r => " " ++ showTy h ++ showArgs r
end

def showCL (c : CL) : String :=
  match c with
  | CL.nil => ""
  | CL.cons n ar tys r => " | " ++ n ++ "/" ++ natToStr ar ++ showArgs tys ++ showCL r

def showDecl (d : Decl) : String :=
  match d with
  | Decl.inductiveD tn cl => "inductive " ++ tn ++ showCL cl
  | Decl.structD sn _ tys => "structure " ++ sn ++ " {" ++ showArgs tys ++ " }"
  | Decl.funcD n _ ptys ret _ => n ++ " ::" ++ showArgs ptys ++ " => " ++ showTy ret
  | _ => "(other)"

def showAll (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => showDecl d ++ "\n" ++ showAll r

#eval IO.print (showAll (parseProgram (lexFrom "inductive T where\n  | rect (w h : Nat)\n  | circ (r : Option (List Nat))\n  | nil\n  deriving Inhabited\nstructure P where\n  x : Nat\n  ys : List Nat\n  f : Nat → Bool\n" 0)))
