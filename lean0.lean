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
-- 位元組區間；切到多位元組字元中間時（例如詞法分析往前看 3 個位元組）回傳 ""，
-- 與 C runtime 一樣不會等於任何合法的符號，也不觸發 String.fromUTF8! 的 PANIC
def strSub (s : String) (i j : Nat) : String :=
  match String.fromUTF8? (s.toUTF8.extract i (min j s.utf8ByteSize)) with
  | some r => r
  | none => ""
def strConcat (xs : List String) : String := String.join xs
def natToStr (n : Nat) : String := toString n
def byteStr (b : Nat) : String := String.singleton (Char.ofNat b)
def utf8Str (n : Nat) : String := String.singleton (Char.ofNat n)
-- v3.6 讀二進位檔（讀真 Lean 的 .olean）：子集裡是 C runtime／IR 的 baRead；真 Lean 用 unsafe IO 實作（子集略過這兩個宣告）
unsafe def baReadImpl (p : String) : ByteArray :=
  match unsafeBaseIO (IO.FS.readBinFile p).toBaseIO with
  | .ok b => b
  | .error _ => ByteArray.empty
@[implemented_by baReadImpl] opaque baRead (p : String) : ByteArray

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
  | cons (t : Tok) (p : Nat) (r : TL)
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
  | mv (id : Nat)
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
  | dob (ss : StL)
  deriving Inhabited

inductive EL where
  | nil
  | cons (h : Expr) (t : EL)
  deriving Inhabited

inductive AL where
  | nil
  | cons (cname : String) (vars : SL) (body : Expr) (rest : AL)
  deriving Inhabited

inductive St where
  | sbind (x : String) (e : Expr)
  | slet (x : String) (e : Expr)
  | sret (e : Expr)
  | sexp (e : Expr)
  | smut (x : String) (e : Expr)
  | sset (x : String) (e : Expr)
  | sfor (x : String) (a : Expr) (b : Expr) (body : StL)
  | sforl (x : String) (e : Expr) (body : StL)
  | swhile (c : Expr) (body : StL)
  deriving Inhabited

inductive StL where
  | nil
  | cons (s : St) (r : StL)
  deriving Inhabited
end

inductive CL where
  | nil
  | cons (cname : String) (ar : Nat) (tys : TyL) (fns : SL) (rest : CL)
  deriving Inhabited

mutual
inductive Decl where
  | inductiveD (name : String) (params : SL) (cl : CL)
  | structD (name : String) (fields : SL) (ftys : TyL) (params : SL)
  | funcD (name : String) (ps : SL) (ptys : TyL) (ret : Ty) (body : Expr)
  | skipD
  | stopD
  | errD
  | localD (x : String)
  | lamD (name : String) (caps : SL) (ps : SL) (body : Expr)
  | classD (name : String) (pname : String) (ms : SL) (mtys : TyL)
  | instD (cls : String) (ity : Ty) (ms : DL)
  | idxD (bk : Array DL)
  deriving Inhabited

inductive DL where
  | nil
  | cons (d : Decl) (rest : DL)
  deriving Inhabited
end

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

-- 多 scrutinee match：一列 = 數個 pattern + body
structure ELR where
  eel : EL
  er : TL
  deriving Inhabited

-- 巢狀 pattern AST（v0.8.0）
mutual
inductive P where
  | pwild
  | pvar (x : String)
  | plit (n : Nat)
  | plitc (n : Nat)
  | plits (s : String)
  | pctor (c : String) (args : PL2)
  deriving Inhabited

inductive PL2 where
  | nil
  | cons (h : P) (t : PL2)
  deriving Inhabited
end

structure PNR where
  pp : P
  pr : TL
  deriving Inhabited

structure PLLR where
  ppl : PL2
  pr : TL
  deriving Inhabited

-- 巢狀 pattern 編譯用：一列 = 每個 scrutinee 一個 P + body
structure NR where
  nps : PL2
  nbody : Expr
  deriving Inhabited

inductive NRL where
  | nil
  | cons (h : NR) (t : NRL)
  deriving Inhabited

structure NGrp where
  nk : String
  nv : SL
  nss : EL
  ns : NRL
  deriving Inhabited

inductive NGL where
  | nil
  | cons (h : NGrp) (t : NGL)
  deriving Inhabited

structure NRLR where
  nrl : NRL
  nr : TL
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
-- 高字节（UTF-8）视为标识符的一部分，让 Unicode 标识符可以被词法扫描。
def isIdStart (b : Nat) : Bool := isLower b || isUpper b || natEq b 95 || !(b < 128)
def isIdChar (b : Nat) : Bool := isIdStart b || isDigit b || natEq b 39
def isSafeC (b : Nat) : Bool := isLower b || isUpper b || isDigit b || natEq b 95
def isSpace (b : Nat) : Bool := natEq b 32 || natEq b 10 || natEq b 9 || natEq b 13

def isTwoSym (s : String) : Bool :=
  strEq s ":=" || strEq s "=>" || strEq s "++" || strEq s "&&" || strEq s "||" || strEq s "==" || strEq s "!=" || strEq s "<=" || strEq s ">=" || strEq s "::" || strEq s "->" || strEq s "<-" || strEq s "|>" || strEq s "<|"

def isReserved (s : String) : Bool :=
  strEq s "def" || strEq s "partial" || strEq s "inductive" || strEq s "structure" || strEq s "where" || strEq s "deriving" || strEq s "mutual" || strEq s "end" || strEq s "if" || strEq s "then" || strEq s "else" || strEq s "match" || strEq s "with" || strEq s "let" || strEq s "private" || strEq s "protected" || strEq s "namespace" || strEq s "section" || strEq s "open" || strEq s "fun" || strEq s "class" || strEq s "instance" || strEq s "do" || strEq s "return" || strEq s "for" || strEq s "while" || strEq s "break" || strEq s "continue" || strEq s "have" || strEq s "show" || strEq s "from" || strEq s "termination_by" || strEq s "decreasing_by"
  || strEq s "import" || strEq s "theorem" || strEq s "lemma" || strEq s "example" || strEq s "abbrev" || strEq s "opaque" || strEq s "axiom" || strEq s "constant" || strEq s "variable" || strEq s "universe" || strEq s "set_option" || strEq s "attribute" || strEq s "export" || strEq s "noncomputable" || strEq s "unsafe"

def isNumBuiltin (s : String) : Bool :=
  strEq s "uOfNat" || strEq s "uArith" || strEq s "uCast" || strEq s "fArith" || strEq s "fCmp" || strEq s "fNeg" || strEq s "fAbs"
  || strEq s "fSqrt" || strEq s "fFloor" || strEq s "fCeil" || strEq s "fRound" || strEq s "fExp" || strEq s "fLog" || strEq s "fSin"
  || strEq s "fCos" || strEq s "fPow" || strEq s "fOfNat" || strEq s "fToU64" || strEq s "fToStr" || strEq s "strLt" || strEq s "eqD" || strEq s "showD"
  || strEq s "iOfNat" || strEq s "iNeg" || strEq s "iToNat" || strEq s "iNatAbs" || strEq s "iCmp" || strEq s "iArith" || strEq s "iToStr"

-- v2.7 ByteArray 與二進位檔案 IO 的 runtime 原語
def isBaBuiltin (s : String) : Bool :=
  strEq s "baEmpty" || strEq s "baPush" || strEq s "baSize" || strEq s "baGet" || strEq s "baSet" || strEq s "baAppend" || strEq s "baExtract"
  || strEq s "baOfStr" || strEq s "baToStr" || strEq s "baEq" || strEq s "baWrite" || strEq s "baRead" || strEq s "strWrite"
  || strEq s "sysEnvHas" || strEq s "sysEnvStr" || strEq s "sysMonoNs"
  || strEq s "layoutPos" || strEq s "hsKey"

-- v2.7：IO.println／IO.print 等接受任意 ToString 值（真 Lean 是 [ToString α]），推論與改寫時一致地包上 toString
def isPrintFn (f : String) : Bool := strEq f "IO.println" || strEq f "IO.print" || strEq f "IO.eprintln" || strEq f "IO.eprint"

def needTsWrap (xs : EL) : Bool :=
  match xs with
  | EL.cons e r => (match r with
    | EL.nil => (match e with
      | Expr.str _ => false
      | Expr.call g _ => !(strEq g "toString")
      | _ => true)
    | _ => false)
  | EL.nil => false

def wrapTs (xs : EL) : EL := EL.cons (Expr.call "toString" xs) EL.nil

def isBuiltin (s : String) : Bool :=
  strEq s "natEq" || strEq s "strEq" || strEq s "strLen" || strEq s "strByte" || strEq s "strSub" || strEq s "natToStr" || strEq s "byteStr" || strEq s "utf8Str" || strEq s "strConcat"
  || strEq s "arrEmpty" || strEq s "arrPush" || strEq s "arrGet" || strEq s "arrSet" || strEq s "arrSize" || strEq s "arrPop" || strEq s "arrToList" || strEq s "forInL"
  || isBaBuiltin s || isNumBuiltin s

partial def startsWith (s : String) (p : String) : Bool :=
  strLen p <= strLen s && strEq (strSub s 0 (strLen p)) p

-- token 位置的行／欄（供產生唯一的暫時名稱）
def tokLC (ts : TL) : Nat :=
  match ts with
  | TL.nil => 0
  | TL.cons _ p _ => p

def tokOf (ts : TL) : Tok :=
  match ts with
  | TL.nil => Tok.eof
  | TL.cons t _ _ => t

def restOf (ts : TL) : TL :=
  match ts with
  | TL.nil => TL.nil
  | TL.cons _ _ r => r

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

def isNumTok (t : Tok) : Bool :=
  match t with
  | Tok.num _ => true
  | _ => false

def isStrTok (t : Tok) : Bool :=
  match t with
  | Tok.str _ => true
  | _ => false

def strTokText (t : Tok) : String :=
  match t with
  | Tok.str x => x
  | _ => ""

def numText (t : Tok) : Nat :=
  match t with
  | Tok.num n => n
  | _ => 0

partial def strToNat (s : String) (i : Nat) (acc : Nat) : Nat :=
  if i < strLen s then strToNat s (i + 1) (acc * 10 + (strByte s i - 48)) else acc

def isTopKw (t : Tok) : Bool :=
  isEof t || isKw t "class" || isKw t "instance" || isKw t "def" || isKw t "partial" || isKw t "inductive" || isKw t "structure" || isKw t "mutual" || isKw t "end"
  || isKw t "import" || isKw t "theorem" || isKw t "lemma" || isKw t "example" || isKw t "abbrev" || isKw t "opaque" || isKw t "axiom" || isKw t "constant" || isKw t "variable" || isKw t "universe" || isKw t "set_option" || isKw t "attribute" || isKw t "export" || isKw t "noncomputable" || isKw t "unsafe"

def eofTL : TL := TL.cons Tok.eof 0 TL.nil

-- 優先級（數字只看相對大小，與 Lean 的次序一致）
def binPrec (op : String) : Nat :=
  if strEq op "||" then 10
  else if strEq op "&&" then 20
  else if strEq op "==" || strEq op "!=" || strEq op "<" || strEq op ">" || strEq op "<=" || strEq op ">=" then 30
  else if strEq op "|||" then 33
  else if strEq op "^^^" then 34
  else if strEq op "&&&" then 36
  else if strEq op "++" || strEq op "+" || strEq op "-" then 40
  else if strEq op "::" then 50
  else if strEq op "*" || strEq op "/" || strEq op "%" then 60
  else if strEq op "<<<" || strEq op ">>>" then 70
  else if strEq op "^" then 75
  else 0

def startsAtom (t : Tok) : Bool :=
  match t with
  | Tok.num _ => true
  | Tok.str _ => true
  | Tok.id s => !(isReserved s)
  | Tok.sym s => strEq s "(" || strEq s "!" || strEq s "[" || strEq s "#[" || strEq s "{" || strEq s "⟨" || strEq s "·"
  | Tok.eof => false

-- v2.6 (· + 1) 簡寫：括號內同層的每個 · 依序成為 lambda 參數 _cd<位置>
partial def cdotNames (ts : TL) (depth : Nat) : SL :=
  if isEof (tokOf ts) then SL.nil
  else if isSym (tokOf ts) "(" || isSym (tokOf ts) "[" || isSym (tokOf ts) "#[" || isSym (tokOf ts) "{" || isSym (tokOf ts) "⟨" then cdotNames (restOf ts) (depth + 1)
  else if isSym (tokOf ts) ")" || isSym (tokOf ts) "]" || isSym (tokOf ts) "}" || isSym (tokOf ts) "⟩" then (if depth == 0 then SL.nil else cdotNames (restOf ts) (depth - 1))
  else if depth == 0 && isSym (tokOf ts) "·" then SL.cons ("_cd" ++ toString (tokLC ts)) (cdotNames (restOf ts) depth)
  else cdotNames (restOf ts) depth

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

-- v2.9：也停在 namespace／section／open／@[（之前 inductive 後面緊接 open X 會被吞掉）
partial def skipToTop (ts : TL) : TL :=
  if isTopKw (tokOf ts) || isKw (tokOf ts) "namespace" || isKw (tokOf ts) "section" || isKw (tokOf ts) "open"
    || (isSym (tokOf ts) "@" && isSym (tokOf (restOf ts)) "[") then ts else skipToTop (restOf ts)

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

-- v2.5 識別字裡不包含的 Unicode 符號：⟨ ⟩、箭頭、≤ ≥ ≠ ∧ ∨、¬ · « 等（下標 ₀ 與希臘字母仍可用）
def isSymU (src : String) (pos : Nat) : Bool :=
  (natEq (strByte src pos) 226 && (natEq (strByte src (pos + 1)) 128 || natEq (strByte src (pos + 1)) 134 || natEq (strByte src (pos + 1)) 135
     || natEq (strByte src (pos + 1)) 136 || natEq (strByte src (pos + 1)) 137 || natEq (strByte src (pos + 1)) 138 || natEq (strByte src (pos + 1)) 159))
  || natEq (strByte src pos) 194 || (natEq (strByte src pos) 195 && natEq (strByte src (pos + 1)) 151)

partial def scanIdent (src : String) (pos : Nat) : Nat :=
  if isSymU src pos then pos
  else if isIdChar (strByte src pos) then scanIdent src (pos + 1)
  else if natEq (strByte src pos) 46 && isIdStart (strByte src (pos + 1)) then scanIdent src (pos + 1)
  else if natEq (strByte src pos) 33 || natEq (strByte src pos) 63 then scanIdent src (pos + 1)
  else pos

def digitVal (b : Nat) : Nat :=
  if b < 58 then b - 48 else if b < 71 then b - 55 else b - 87

def isDigitR (b : Nat) (radix : Nat) : Bool :=
  if natEq radix 16 then isDigit b || (!(b < 97) && b < 103) || (!(b < 65) && b < 71)
  else if natEq radix 8 then !(b < 48) && b < 56
  else if natEq radix 2 then natEq b 48 || natEq b 49
  else isDigit b

partial def scanDigitsR (src : String) (pos : Nat) (radix : Nat) : Nat :=
  if isDigitR (strByte src pos) radix || natEq (strByte src pos) 95 then scanDigitsR src (pos + 1) radix
  else pos

partial def numValR (src : String) (pos : Nat) (stop : Nat) (radix : Nat) (acc : Nat) : Nat :=
  if pos < stop then
    (if natEq (strByte src pos) 95 then numValR src (pos + 1) stop radix acc
     else numValR src (pos + 1) stop radix (acc * radix + digitVal (strByte src pos)))
  else acc

structure NP where
  nv : Nat
  np : Nat
  deriving Inhabited

-- 支持十進位、0x、0b、0o 與底線分隔。
def scanNumber (src : String) (pos : Nat) : NP :=
  if natEq (strByte src pos) 48 && (natEq (strByte src (pos + 1)) 120 || natEq (strByte src (pos + 1)) 88) then
    NP.mk (numValR src (pos + 2) (scanDigitsR src (pos + 2) 16) 16 0) (scanDigitsR src (pos + 2) 16)
  else if natEq (strByte src pos) 48 && (natEq (strByte src (pos + 1)) 98 || natEq (strByte src (pos + 1)) 66) then
    NP.mk (numValR src (pos + 2) (scanDigitsR src (pos + 2) 2) 2 0) (scanDigitsR src (pos + 2) 2)
  else if natEq (strByte src pos) 48 && (natEq (strByte src (pos + 1)) 111 || natEq (strByte src (pos + 1)) 79) then
    NP.mk (numValR src (pos + 2) (scanDigitsR src (pos + 2) 8) 8 0) (scanDigitsR src (pos + 2) 8)
  else NP.mk (numValR src pos (scanDigitsR src pos 10) 10 0) (scanDigitsR src pos 10)

-- Lean 的块注释可以嵌套：/- ... /- ... -/ ... -/
partial def skipBlockD (src : String) (pos : Nat) (depth : Nat) : Nat :=
  if pos + 1 < strLen src then
    (if natEq (strByte src pos) 47 && natEq (strByte src (pos + 1)) 45 then skipBlockD src (pos + 2) (depth + 1)
     else if natEq (strByte src pos) 45 && natEq (strByte src (pos + 1)) 47 then
       (if natEq depth 1 then pos + 2 else skipBlockD src (pos + 2) (depth - 1))
     else skipBlockD src (pos + 1) depth)
  else strLen src

def skipBlock (src : String) (pos : Nat) : Nat := skipBlockD src pos 1

partial def skipLine (src : String) (pos : Nat) : Nat :=
  if pos < strLen src then (if natEq (strByte src pos) 10 then pos else skipLine src (pos + 1)) else pos

def unesc (b : Nat) : String :=
  if natEq b 110 then "\n"
  else if natEq b 116 then "\t"
  else if natEq b 114 then "\r"
  else if natEq b 48 then byteStr 0
  else byteStr b

partial def readHex (src : String) (pos : Nat) (k : Nat) (acc : Nat) : Nat :=
  if natEq k 0 then acc else readHex src (pos + 1) (k - 1) (acc * 16 + digitVal (strByte src pos))

def escTok (src : String) (pos : Nat) : SP :=
  (let b := strByte src (pos + 1);
   if natEq b 120 then SP.mk (utf8Str (readHex src (pos + 2) 2 0)) (pos + 4)
   else if natEq b 117 then SP.mk (utf8Str (readHex src (pos + 2) 4 0)) (pos + 6)
   else SP.mk (unesc b) (pos + 2))

partial def plainEnd (src : String) (pos : Nat) : Nat :=
  if pos < strLen src then (if natEq (strByte src pos) 34 || natEq (strByte src pos) 92 then pos else plainEnd src (pos + 1))
  else pos

-- 普通段整体按原始字节切出（保留多字节 UTF-8），只有转义序列逐个翻译
partial def strBody (src : String) (pos : Nat) (acc : String) : SP :=
  if natEq (strByte src pos) 34 then SP.mk acc (pos + 1)
  else if !(pos < strLen src) then SP.mk acc pos
  else if natEq (strByte src pos) 92 then
    (match escTok src pos with
    | SP.mk e np => strBody src np (acc ++ e))
  else strBody src (plainEnd src pos) (acc ++ strSub src pos (plainEnd src pos))

def isTwoAt (src : String) (pos : Nat) : Bool :=
  strByte src (pos + 1) < 128 && isTwoSym (strSub src pos (pos + 2))

-- 布局：每个 token 的位置编码为 col*2 + first（first=1 表示它是所在行的第一个 token）
partial def lineStartOf (src : String) (i : Nat) : Nat :=
  if natEq i 0 then 0 else if natEq (strByte src (i - 1)) 10 then i else lineStartOf src (i - 1)

partial def allBlankTo (src : String) (i : Nat) (stop : Nat) : Bool :=
  if i < stop then (if natEq (strByte src i) 32 || natEq (strByte src i) 9 then allBlankTo src (i + 1) stop else false)
  else true

partial def layoutPos (src : String) (pos : Nat) : Nat :=
  (pos - lineStartOf src pos) * 2 + (if allBlankTo src (lineStartOf src pos) pos then 1 else 0)

partial def countNL (src : String) (a : Nat) (b : Nat) : Nat :=
  if a < b then (if natEq (strByte src a) 10 then countNL src (a + 1) b + 1 else countNL src (a + 1) b) else 0

partial def pushT (src : String) (pos : Nat) (line : Nat) (t : Tok) (acc : TL) : TL :=
  TL.cons t (line * 1048576 + layoutPos src pos) acc

partial def revTL (l : TL) (acc : TL) : TL :=
  match l with
  | TL.nil => acc
  | TL.cons t p r => revTL r (TL.cons t p acc)

structure TP where
  tk : Tok
  np : Nat
  deriving Inhabited

def isThreeSym (s : String) : Bool :=
  strEq s "&&&" || strEq s "|||" || strEq s "^^^" || strEq s "<<<" || strEq s ">>>" || strEq s "|>." || strEq s "<;>"

def symTok (src : String) (pos : Nat) : TP :=
  if isThreeSym (strSub src pos (pos + 3)) then TP.mk (Tok.sym (strSub src pos (pos + 3))) (pos + 3)
  else if isTwoAt src pos then TP.mk (Tok.sym (strSub src pos (pos + 2))) (pos + 2)
  else TP.mk (Tok.sym (strSub src pos (pos + 1))) (pos + 1)

def cp2 (src : String) (pos : Nat) : Nat :=
  strByte src pos * 256 + strByte src (pos + 1)

def cp3 (src : String) (pos : Nat) : Nat :=
  strByte src pos * 65536 + strByte src (pos + 1) * 256 + strByte src (pos + 2)

-- 把常見的 Unicode 記法映射成子集已有的 ASCII 符號；其餘非 ASCII 視為識別字。
def u8Len (b : Nat) : Nat := if b < 128 then 1 else if b < 224 then 2 else if b < 240 then 3 else 4

def unicodeTok (src : String) (pos : Nat) : TP :=
  if cp3 src pos == 14845586 then TP.mk (Tok.sym "->") (pos + 3)
  else if cp3 src pos == 14845584 then TP.mk (Tok.sym "<-") (pos + 3)
  else if cp3 src pos == 14846372 then TP.mk (Tok.sym "<=") (pos + 3)
  else if cp3 src pos == 14846373 then TP.mk (Tok.sym ">=") (pos + 3)
  else if cp3 src pos == 14846368 then TP.mk (Tok.sym "!=") (pos + 3)
  else if cp3 src pos == 14846119 then TP.mk (Tok.sym "&&") (pos + 3)
  else if cp3 src pos == 14846120 then TP.mk (Tok.sym "||") (pos + 3)
  else if cp3 src pos == 14845842 then TP.mk (Tok.sym "=>") (pos + 3)
  else if cp3 src pos == 14852008 then TP.mk (Tok.sym "⟨") (pos + 3)
  else if cp3 src pos == 14852009 then TP.mk (Tok.sym "⟩") (pos + 3)
  else if cp2 src pos == 49836 then TP.mk (Tok.sym "!") (pos + 2)
  else if cp2 src pos == 52923 then TP.mk (Tok.id "fun") (pos + 2)
  else if natEq (scanIdent src pos) pos then TP.mk (Tok.sym (strSub src pos (pos + u8Len (strByte src pos)))) (pos + u8Len (strByte src pos))
  else TP.mk (Tok.id (strSub src pos (scanIdent src pos))) (scanIdent src pos)

-- «...» 轉義識別字：內容可以包含空白與符號。
partial def guillemetEnd (src : String) (pos : Nat) : Nat :=
  if pos + 1 < strLen src then
    (if cp2 src pos == 49851 then pos else guillemetEnd src (pos + 1))
  else strLen src

def guillemetTok (src : String) (pos : Nat) : SP :=
  SP.mk (strSub src (pos + 2) (guillemetEnd src (pos + 2))) (guillemetEnd src (pos + 2) + 2)

-- 原始字串：r"..." 或 r#"..."#（可有多個 #）。內容不處理反斜線轉義。
structure RP where
  ok : Bool
  sv : String
  np : Nat
  deriving Inhabited

partial def hashesAt (src : String) (pos : Nat) (k : Nat) : Bool :=
  if natEq k 0 then true
  else if natEq (strByte src pos) 35 then hashesAt src (pos + 1) (k - 1)
  else false

partial def rawEnd (src : String) (pos : Nat) (k : Nat) : Nat :=
  if pos < strLen src then
    (if natEq (strByte src pos) 34 && hashesAt src (pos + 1) k then pos
     else rawEnd src (pos + 1) k)
  else strLen src

partial def countHashes (src : String) (pos : Nat) : Nat :=
  if natEq (strByte src pos) 35 then countHashes src (pos + 1) else pos

def rawHashed (src : String) (hs : Nat) (pos : Nat) : RP :=
  if natEq (strByte src hs) 34 then
    (let k := hs - (pos + 1);
     RP.mk true (strSub src (hs + 1) (rawEnd src (hs + 1) k)) (rawEnd src (hs + 1) k + k + 1))
  else RP.mk false "" pos

def rawTry (src : String) (pos : Nat) : RP :=
  if natEq (strByte src (pos + 1)) 34 then
    RP.mk true (strSub src (pos + 2) (rawEnd src (pos + 2) 0)) (rawEnd src (pos + 2) 0 + 1)
  else if natEq (strByte src (pos + 1)) 35 then rawHashed src (countHashes src (pos + 1)) pos
  else RP.mk false "" pos

def u8At (src : String) (i : Nat) : Nat :=
  if strByte src i < 128 then strByte src i
  else if strByte src i < 224 then (strByte src i - 192) * 64 + (strByte src (i + 1) - 128)
  else if strByte src i < 240 then (strByte src i - 224) * 4096 + (strByte src (i + 1) - 128) * 64 + (strByte src (i + 2) - 128)
  else (strByte src i - 240) * 262144 + (strByte src (i + 1) - 128) * 4096 + (strByte src (i + 2) - 128) * 64 + (strByte src (i + 3) - 128)

-- v2.5 字元字面值：跳脫 \n \t \r \0 \\ \' \" 與 UTF-8 多位元組字元
def charCode (src : String) (pos : Nat) : Nat :=
  if natEq (strByte src (pos + 1)) 92 then
    (if natEq (strByte src (pos + 2)) 110 then 10 else if natEq (strByte src (pos + 2)) 116 then 9
     else if natEq (strByte src (pos + 2)) 114 then 13 else if natEq (strByte src (pos + 2)) 48 then 0 else strByte src (pos + 2))
  else u8At src (pos + 1)

def charEnd (src : String) (pos : Nat) : Nat :=
  if natEq (strByte src (pos + 1)) 92 then pos + 4 else pos + 2 + u8Len (strByte src (pos + 1))

-- 单个自递归函数：所有分支都是对自身的尾调用，便于解释器与 C 编译器优化
-- s!"..." 插值字串：詞法階段整段掃出（含跳脫不會提前結束），內容原樣存入 token
-- 一般字串字面值的結尾（pos 在開頭引號之後；回傳結尾引號之後的位置）
partial def strLitEnd (src : String) (pos : Nat) : Nat :=
  if !(pos < strLen src) then pos
  else if natEq (strByte src pos) 92 then strLitEnd src (pos + 2)
  else if natEq (strByte src pos) 34 then pos + 1
  else strLitEnd src (pos + 1)

-- v2.5 `{…}` 裡可以有字串字面值與巢狀大括號（d 為大括號深度）
partial def interpEndD (src : String) (pos : Nat) (d : Nat) : Nat :=
  if !(pos < strLen src) then pos
  else if natEq (strByte src pos) 92 then interpEndD src (pos + 2) d
  else if natEq (strByte src pos) 34 then (if natEq d 0 then pos else interpEndD src (strLitEnd src (pos + 1)) d)
  else if natEq (strByte src pos) 123 then interpEndD src (pos + 1) (d + 1)
  else if natEq (strByte src pos) 125 && 0 < d then interpEndD src (pos + 1) (d - 1)
  else interpEndD src (pos + 1) d

partial def interpEnd (src : String) (pos : Nat) : Nat := interpEndD src pos 0

def interpScan (src : String) (pos : Nat) : SP :=
  SP.mk (strSub src (pos + 3) (interpEnd src (pos + 3))) (interpEnd src (pos + 3) + 1)

-- v2.4 小數字面值：整數部分之後的 `.數字` 或指數 `e[+-]數字`；回傳結尾（== p 表示不是小數）
partial def digitsEnd (src : String) (p : Nat) : Nat :=
  if p < strLen src && isDigit (strByte src p) then digitsEnd src (p + 1) else p

partial def expEnd (src : String) (p : Nat) : Nat :=
  if p < strLen src && (natEq (strByte src p) 101 || natEq (strByte src p) 69) then
    (if isDigit (strByte src (p + 1)) then digitsEnd src (p + 1)
     else if (natEq (strByte src (p + 1)) 43 || natEq (strByte src (p + 1)) 45) && isDigit (strByte src (p + 2)) then digitsEnd src (p + 2)
     else p)
  else p

partial def floatEnd (src : String) (p : Nat) : Nat :=
  if p < strLen src && natEq (strByte src p) 46 && isDigit (strByte src (p + 1)) then expEnd src (digitsEnd src (p + 1))
  else expEnd src p

-- 緊貼在識別字、`)`、`]`、`!`、`?` 之後的 `[` 是索引（a[i]!），否則是串列字面值
-- v2.6 投影 p.1 / p.2 → p.fst / p.snd（可連用 p.2.1）
def isProjAt (src : String) (e : Nat) : Bool :=
  natEq (strByte src e) 46 && (natEq (strByte src (e + 1)) 49 || natEq (strByte src (e + 1)) 50) && (!(isIdChar (strByte src (e + 2))) || isSymU src (e + 2))

partial def projScan (src : String) (e : Nat) (acc : String) : SP :=
  if isProjAt src e then projScan src (e + 2) (acc ++ (if natEq (strByte src (e + 1)) 49 then ".fst" else ".snd"))
  else SP.mk acc e

-- v2.6 前置點建構子 `.leaf`：點前是空白或開括號、逗號
def isDotcPrev (b : Nat) : Bool := natEq b 32 || natEq b 10 || natEq b 9 || natEq b 40 || natEq b 91 || natEq b 44 || natEq b 123

def isIdxPrev (b : Nat) : Bool := isIdChar b || natEq b 41 || natEq b 93 || natEq b 33 || natEq b 63

partial def lexAt (src : String) (pos : Nat) (line : Nat) (acc : TL) : TL :=
  if !(pos < strLen src) then revTL (TL.cons Tok.eof 0 acc) TL.nil
  else if cp2 src pos == 49835 then (match guillemetTok src pos with
    | SP.mk s p => lexAt src p (line + countNL src pos p) (pushT src pos line (Tok.id s) acc))
  else if !(strByte src pos < 128) then (match unicodeTok src pos with
    | TP.mk tk np => lexAt src np (line + countNL src pos np) (pushT src pos line tk acc))
  else if natEq (strByte src pos) 10 then lexAt src (pos + 1) (line + 1) acc
  else if isSpace (strByte src pos) then lexAt src (pos + 1) line acc
  else if natEq (strByte src pos) 45 && natEq (strByte src (pos + 1)) 45 then lexAt src (skipLine src pos) (line + countNL src pos (skipLine src pos)) acc
  else if natEq (strByte src pos) 47 && natEq (strByte src (pos + 1)) 45 then lexAt src (skipBlock src (pos + 2)) (line + countNL src pos (skipBlock src (pos + 2))) acc
  else if natEq (strByte src pos) 39 then lexAt src (charEnd src pos) (line + countNL src pos (charEnd src pos)) (pushT src pos line (Tok.id ("#C:" ++ natToStr (charCode src pos))) acc)
  else if natEq (strByte src pos) 114 && (natEq (strByte src (pos + 1)) 34 || natEq (strByte src (pos + 1)) 35) then
    (match rawTry src pos with
    | RP.mk ok s p => if ok then lexAt src p (line + countNL src pos p) (pushT src pos line (Tok.str s) acc)
      else lexAt src (scanIdent src pos) (line + countNL src pos (scanIdent src pos)) (pushT src pos line (Tok.id (strSub src pos (scanIdent src pos))) acc))
  else if natEq (strByte src pos) 115 && natEq (strByte src (pos + 1)) 33 && natEq (strByte src (pos + 2)) 34 then
    (match interpScan src pos with
    | SP.mk raw np => lexAt src np (line + countNL src pos np) (pushT src pos line (Tok.id ("s!" ++ raw)) acc))
  else if isIdStart (strByte src pos) then (match projScan src (scanIdent src pos) (strSub src pos (scanIdent src pos)) with
    | SP.mk idt np => lexAt src np (line + countNL src pos np) (pushT src pos line (Tok.id idt) acc))
  else if 0 < pos && (natEq (strByte src (pos - 1)) 41 || natEq (strByte src (pos - 1)) 93) && isProjAt src pos then (match projScan src pos "" with
    | SP.mk idt np => lexAt src np line (pushT src pos line (Tok.id (strSub idt 1 (strLen idt))) (pushT src pos line (Tok.sym "#dot") acc)))
  else if isDigit (strByte src pos) then (match scanNumber src pos with
    | NP.mk v p => if floatEnd src p > p && !(natEq (strByte src (pos + 1)) 120) && !(natEq (strByte src (pos + 1)) 98) && !(natEq (strByte src (pos + 1)) 111)
      then lexAt src (floatEnd src p) line (pushT src pos line (Tok.id ("#F:" ++ strSub src pos (floatEnd src p))) acc)
      else lexAt src p (line + countNL src pos p) (pushT src pos line (Tok.num v) acc))
  else if natEq (strByte src pos) 34 then (match strBody src (pos + 1) "" with
    | SP.mk s p => lexAt src p (line + countNL src pos p) (pushT src pos line (Tok.str s) acc))
  else if natEq (strByte src pos) 35 && natEq (strByte src (pos + 1)) 91 then lexAt src (pos + 2) line (pushT src pos line (Tok.sym "#[") acc)
  else if natEq (strByte src pos) 46 && 0 < pos && (natEq (strByte src (pos - 1)) 41 || natEq (strByte src (pos - 1)) 93 || natEq (strByte src (pos - 1)) 34 || natEq (strByte src (pos - 1)) 39) && isIdStart (strByte src (pos + 1)) then lexAt src (pos + 1) line (pushT src pos line (Tok.sym "#dot") acc)
  else if natEq (strByte src pos) 46 && 0 < pos && isDotcPrev (strByte src (pos - 1)) && isIdStart (strByte src (pos + 1)) then lexAt src (scanIdent src (pos + 1)) line (pushT src pos line (Tok.id ("#dotc:" ++ strSub src (pos + 1) (scanIdent src (pos + 1)))) acc)
  else if natEq (strByte src pos) 91 && 0 < pos && isIdxPrev (strByte src (pos - 1)) then lexAt src (pos + 1) line (pushT src pos line (Tok.sym "[idx") acc)
  else (match symTok src pos with
    | TP.mk tk np => lexAt src np (line + countNL src pos np) (pushT src pos line tk acc))

def lexFrom (src : String) (pos : Nat) : TL := lexAt src pos 0 TL.nil

-- ============ 3b. 类型语法分析 ============

def isLowerName (s : String) : Bool := isLower (strByte s 0) || natEq (strByte s 0) 206 || natEq (strByte s 0) 207

def startsTyAtom (t : Tok) : Bool :=
  match t with
  | Tok.id s => !(isReserved s)
  | Tok.sym s => strEq s "("
  | _ => false

-- v2.9 { x := 1 : T } 的型別標註放在欄位串最後
partial def elLastE (xs : EL) : Expr :=
  match xs with
  | EL.cons x EL.nil => x
  | EL.cons _ r => elLastE r
  | EL.nil => Expr.nat 0

partial def elInitE (xs : EL) : EL :=
  match xs with
  | EL.cons _ EL.nil => EL.nil
  | EL.cons x r => EL.cons x (elInitE r)
  | EL.nil => EL.nil

mutual
partial def parseTyArrow (ts : TL) : TR :=
  match parseTyProd ts with
  | TR.mk a r => if isSym (tokOf r) "->" then parseTyArrowRhs a (parseTyArrow (restOf r)) else TR.mk a r

partial def parseTyArrowRhs (a : Ty) (p : TR) : TR :=
  match p with
  | TR.mk b r => TR.mk (Ty.fn a b) r

-- v2.6 α × β → Prod α β（右結合，比 → 緊）
partial def parseTyProd (ts : TL) : TR :=
  match parseTyApp ts with
  | TR.mk a r => if isSym (tokOf r) "×" then (match parseTyProd (restOf r) with
      | TR.mk b r2 => TR.mk (Ty.con "Prod" (TyL.cons a (TyL.cons b TyL.nil))) r2)
    else TR.mk a r

partial def parseTyApp (ts : TL) : TR :=
  match tokOf ts with
  | Tok.id s =>
    if isLowerName s then TR.mk (Ty.gen s) (restOf ts)
    else parseTyAppArgs (conName s) (parseTyArgs (restOf ts))
  | Tok.sym s => if strEq s "(" then (if isIdTok (tokOf (restOf ts)) && isSym (tokOf (skipN ts 2)) ":" then parseTyParen (parseTyArrow (skipN ts 3)) else parseTyParen (parseTyArrow (restOf ts))) else TR.mk (Ty.con "?" TyL.nil) TL.nil
  | _ => TR.mk (Ty.con "?" TyL.nil) TL.nil

partial def parseTyAppArgs (s : String) (p : TAR) : TR :=
  match p with
  | TAR.mk args r => if strEq s "IO" then (match args with
    | TyL.cons t _ => TR.mk t r
    | TyL.nil => TR.mk (Ty.con "IO" TyL.nil) r)
    else TR.mk (Ty.con s args) r

partial def parseTyParen (p : TR) : TR :=
  match p with
  | TR.mk t r => if isSym (tokOf r) ")" then TR.mk t (restOf r) else TR.mk t TL.nil

partial def conName (s : String) : String := s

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
  | Tok.id s => if isLowerName s then TR.mk (Ty.gen s) (restOf ts) else TR.mk (Ty.con (conName s) TyL.nil) (restOf ts)
  | Tok.sym s => if strEq s "(" then parseTyParen (parseTyArrow (restOf ts)) else TR.mk (Ty.con "?" TyL.nil) TL.nil
  | _ => TR.mk (Ty.con "?" TyL.nil) TL.nil
end

-- v2.4 型別標註 (e : T)：型別編成 Expr 樹放進 #asc 呼叫（型別變數用字串，避免被當成區域變數）
mutual
partial def tyToE (t : Ty) : Expr :=
  match t with
  | Ty.con n args => Expr.call ("#T:" ++ n) (tylToE args)
  | Ty.fn a b => Expr.call "#T->" (EL.cons (tyToE a) (EL.cons (tyToE b) EL.nil))
  | Ty.gen g => Expr.str g
  | Ty.mv _ => Expr.call "#T:?" EL.nil

partial def tylToE (ts : TyL) : EL :=
  match ts with
  | TyL.nil => EL.nil
  | TyL.cons h r => EL.cons (tyToE h) (tylToE r)
end

-- v2.5 let x : T := e 的標註改成 (e : T)；只用於不含型別變數與 ? 的型別
mutual
partial def tyClosed (t : Ty) : Bool :=
  match t with
  | Ty.con n args => !(strEq n "?") && tylClosed args
  | Ty.fn a b => tyClosed a && tyClosed b
  | _ => false

partial def tylClosed (ts : TyL) : Bool :=
  match ts with
  | TyL.nil => true
  | TyL.cons h r => tyClosed h && tylClosed r
end

def ascPE (t : Ty) (p : PE) : PE :=
  match p with
  | PE.mk e r => PE.mk (Expr.call "#asc" (EL.cons e (EL.cons (tyToE t) EL.nil))) r

mutual
partial def tyOfE (e : Expr) : Ty :=
  match e with
  | Expr.call f xs => if strEq f "#T->" then (match xs with
      | EL.cons a (EL.cons b EL.nil) => Ty.fn (tyOfE a) (tyOfE b)
      | _ => Ty.con "?" TyL.nil)
    else Ty.con (strSub f 3 (strLen f)) (tylOfE xs)
  | _ => Ty.con "?" TyL.nil

partial def tylOfE (xs : EL) : TyL :=
  match xs with
  | EL.nil => TyL.nil
  | EL.cons h r => TyL.cons (tyOfE h) (tylOfE r)
end

-- ============ 4. 语法分析：表达式 ============
-- 约定：出错时把剩余 token 置为 TL.nil，错误在上层以 Decl.errD 报告。
-- 子集约束：嵌套的 match 一律加括号，本文件中 if/match 的分支也尽量只用函数调用。

def aliasName (s : String) : String :=
  if strEq s "some" then "Option.some" else if strEq s "none" then "Option.none" else s

def consE (e : Expr) (t : Expr) : Expr := Expr.call "List.cons" (EL.cons e (EL.cons t EL.nil))

def nilE : Expr := Expr.call "List.nil" EL.nil

def rhsPrec (op : String) : Nat := if strEq op "::" || strEq op "^" then binPrec op else binPrec op + 1

def mkBin (op : String) (a : Expr) (b : Expr) : Expr :=
  if strEq op "::" then consE a b
  else if strEq op "^" then Expr.call "#pow" (EL.cons a (EL.cons b EL.nil))
  else Expr.bin op a b

structure StOne where
  so : St
  sr : TL
  deriving Inhabited

structure StsR where
  sss : StL
  srs : TL
  deriving Inhabited

structure SplitT where
  sp : TL
  sr : TL
  deriving Inhabited

def slAppend (a : SL) (b : SL) : SL :=
  match a with
  | SL.nil => b
  | SL.cons h r => SL.cons h (slAppend r b)

def headName (sl : SL) : String :=
  match sl with
  | SL.nil => "this"
  | SL.cons h _ => h

partial def skipParen (d : Nat) (ts : TL) : TL :=
  if natEq d 0 then ts
  else if isSym (tokOf ts) "(" then skipParen (d + 1) (restOf ts)
  else if isSym (tokOf ts) ")" then skipParen (d - 1) (restOf ts)
  else if isEof (tokOf ts) then ts
  else skipParen d (restOf ts)

partial def collectNames (ts : TL) : SR :=
  if isIdTok (tokOf ts) then consSR (idText (tokOf ts)) (collectNames (restOf ts))
  else SR.mk SL.nil ts

def lamCat (names : SL) (p : SR) : SR :=
  match p with
  | SR.mk ps r => SR.mk (slAppend names ps) r

-- v2.6 fun (x : T) => b：參數改名 _lpx，本體前加 let x := (_lpx : T)，讓標註參與型別推斷
partial def lamRen (xs : SL) : SL :=
  match xs with
  | SL.nil => SL.nil
  | SL.cons x r => SL.cons ("_lp" ++ x) (lamRen r)

partial def lamAsc (xs : SL) (t : Ty) (b : Expr) : Expr :=
  match xs with
  | SL.nil => b
  | SL.cons x r => Expr.letE x (Expr.call "#asc" (EL.cons (Expr.var ("_lp" ++ x)) (EL.cons (tyToE t) EL.nil))) (lamAsc r t b)

-- fun (a, b) => …：括號內同層有逗號 → 樣式 lambda
partial def parenHasComma (ts : TL) (depth : Nat) : Bool :=
  if isEof (tokOf ts) then false
  else if isSym (tokOf ts) "(" || isSym (tokOf ts) "[" || isSym (tokOf ts) "⟨" || isSym (tokOf ts) "{" then parenHasComma (restOf ts) (depth + 1)
  else if isSym (tokOf ts) ")" || isSym (tokOf ts) "]" || isSym (tokOf ts) "⟩" || isSym (tokOf ts) "}" then (if depth == 0 then false else parenHasComma (restOf ts) (depth - 1))
  else if depth == 0 && isSym (tokOf ts) "," then true
  else parenHasComma (restOf ts) depth

mutual
partial def parseLamParen (ts : TL) : SR :=
  match collectNames (restOf ts) with
  | SR.mk names r =>
    if isSym (tokOf r) ":" then lamCat names (parseLamPs (skipParen 1 (restOf r)))
    else if isSym (tokOf r) ")" then lamCat names (parseLamPs (restOf r))
    else SR.mk SL.nil TL.nil

partial def parseLamPs (ts : TL) : SR :=
  if isIdTok (tokOf ts) then consSR (idText (tokOf ts)) (parseLamPs (restOf ts))
  else if isSym (tokOf ts) "(" then parseLamParen ts
  else SR.mk SL.nil ts
end

def consArg (e : Expr) (ar : AR) : AR := consAR e ar

-- ============ 4b. 多 scrutinee match 降階 ============
-- 依第一個 pattern 分組成巢狀 match；同組不同 binder 名用位置改名統一。
def bindLitVars (vs : SL) (s : Expr) (body : Expr) : Expr :=
  match vs with
  | SL.nil => body
  | SL.cons v rest => if strEq v "_" then bindLitVars rest s body else Expr.letE v s (bindLitVars rest s body)

partial def litKeyE (k : String) : Expr :=
  if 3 < strLen k && strEq (strSub k 0 3) "#C:" then Expr.call k EL.nil
  else if 2 < strLen k && strEq (strSub k 0 3) "#S:" then Expr.str (strSub k 3 (strLen k))
  else if 2 < strLen k && strEq (strSub k 0 3) "#B:" then Expr.call (strSub k 3 (strLen k)) EL.nil
  else Expr.nat (strToNat k 0 0)

-- "#suc:k"：v2.6 的 n+k 樣式（x ≥ k 時 n := x - k），與字面值同樣以 if 鏈編譯
partial def isLitKey (k : String) : Bool := 5 < strLen k && (strEq (strSub k 0 5) "#lit:" || strEq (strSub k 0 5) "#suc:")

mutual
partial def renameEL (xs : EL) (a : String) (b : String) : EL :=
  match xs with
  | EL.nil => EL.nil
  | EL.cons h t => EL.cons (renameE h a b) (renameEL t a b)

partial def renameAL (arms : AL) (a : String) (b : String) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons c vs body rest => AL.cons c vs (renameE body a b) (renameAL rest a b)

partial def renameE (e : Expr) (a : String) (b : String) : Expr :=
  if strEq a b then e
  else
    (match e with
    | Expr.nat _ => e
    | Expr.str _ => e
    | Expr.var x => if strEq x a then Expr.var b else e
    | Expr.call f xs => Expr.call f (renameEL xs a b)
    | Expr.bin op x y => Expr.bin op (renameE x a b) (renameE y a b)
    | Expr.bnot x => Expr.bnot (renameE x a b)
    | Expr.ifE c t f => Expr.ifE (renameE c a b) (renameE t a b) (renameE f a b)
    | Expr.mat sc arms => Expr.mat (renameE sc a b) (renameAL arms a b)
    | Expr.letE x v body => Expr.letE x (renameE v a b) (renameE body a b)
    | Expr.lam ps body => Expr.lam ps (renameE body a b)
    | Expr.clo nm np caps => Expr.clo nm np (renameEL caps a b)
    | Expr.dob _ => e)
end

-- ============ 4c. 巢狀 pattern 編譯（v0.8.0） ============
-- 把 P 樹依第一層分組降階為巢狀 match；欄位以 _f<i> 為新 scrutinee 遞迴編譯。
partial def pl2len (l : PL2) : Nat :=
  match l with
  | PL2.nil => 0
  | PL2.cons _ t => 1 + pl2len t

partial def appendPL2 (a : PL2) (b : PL2) : PL2 :=
  match a with
  | PL2.nil => b
  | PL2.cons h t => PL2.cons h (appendPL2 t b)

partial def revPL2Into (l : PL2) (acc : PL2) : PL2 :=
  match l with
  | PL2.nil => acc
  | PL2.cons h t => revPL2Into t (PL2.cons h acc)

def revPL2 (l : PL2) : PL2 := revPL2Into l PL2.nil

partial def slToEL (l : SL) : EL :=
  match l with
  | SL.nil => EL.nil
  | SL.cons h t => EL.cons (Expr.var h) (slToEL t)

partial def elAppend2 (a : EL) (b : EL) : EL :=
  match a with
  | EL.nil => b
  | EL.cons h t => EL.cons h (elAppend2 t b)

-- v2.5 巢狀樣式的欄位名稱依 scrutinee 加前綴（_f0 底下是 _f0_0…），避免內層覆寫外層
partial def freshFields (pfx : String) (i : Nat) (k : Nat) : SL :=
  if i < k then SL.cons (pfx ++ natToStr i) (freshFields pfx (i + 1) k) else SL.nil

def fieldPfx (s : Expr) : String :=
  match s with
  | Expr.var v => if 2 < strLen v && strEq (strSub v 0 2) "_f" then v ++ "_" else "_f"
  | _ => "_f"

partial def appendNRL (a : NRL) (b : NRL) : NRL :=
  match a with
  | NRL.nil => b
  | NRL.cons h t => NRL.cons h (appendNRL t b)

partial def renameNR (r : NR) (a : String) (b : String) : NR :=
  NR.mk r.nps (renameE r.nbody a b)

partial def zipRenameSeq (r : NR) (src : SL) (dst : SL) : NR :=
  match src with
  | SL.nil => r
  | SL.cons h t =>
    (match dst with
    | SL.cons h2 t2 => renameNR (zipRenameSeq r t t2) h h2
    | SL.nil => r)

partial def zrTmps (xs : SL) (i : Nat) : SL :=
  match xs with
  | SL.nil => SL.nil
  | SL.cons _ t => SL.cons ("#zr" ++ natToStr i) (zrTmps t (i + 1))

-- v3.6 同時代換：先換成暫時名稱再換成目標（逐一代換時 [x, y] 與 [y, x, a] 這種交換名稱的列會互相覆寫）
partial def zipRenameNR (r : NR) (src : SL) (dst : SL) : NR :=
  zipRenameSeq (zipRenameSeq r src (zrTmps src 0)) (zrTmps src 0) dst

-- v3.6 樣式變數改名時避免捕獲：目標名稱若是同一列後面欄位的樣式變數（例如 [x, y] 之後的 [a, x, y]：
-- a 要改成 x，但第二個元素也叫 x），先把後面那個綁定改成新名稱
mutual
partial def pHasVar (p : P) (v : String) : Bool :=
  match p with
  | P.pvar x => strEq x v
  | P.pctor _ args => plHasVar args v
  | _ => false

partial def plHasVar (ps : PL2) (v : String) : Bool :=
  match ps with
  | PL2.nil => false
  | PL2.cons h t => pHasVar h v || plHasVar t v
end

mutual
partial def pRen (p : P) (a : String) (b : String) : P :=
  match p with
  | P.pvar x => if strEq x a then P.pvar b else p
  | P.pctor c args => P.pctor c (plRen args a b)
  | _ => p

partial def plRen (ps : PL2) (a : String) (b : String) : PL2 :=
  match ps with
  | PL2.nil => PL2.nil
  | PL2.cons h t => PL2.cons (pRen h a b) (plRen t a b)
end

partial def capFresh (r : NR) (v : String) : String :=
  if plHasVar r.nps v then capFresh r (v ++ "'") else v

partial def avoidCap (r : NR) (vs : SL) : NR :=
  match vs with
  | SL.nil => r
  | SL.cons v t => if plHasVar r.nps v then
      (let nv := capFresh r (v ++ "'");
       avoidCap (NR.mk (plRen r.nps v nv) (renameE r.nbody v nv)) t)
    else avoidCap r t

partial def addToGrpsN (g : NGL) (key : String) (nv : SL) (nss : EL) (row : NR) : NGL :=
  match g with
  | NGL.nil => NGL.cons (NGrp.mk key nv nss (NRL.cons row NRL.nil)) NGL.nil
  | NGL.cons grp rest =>
    (match grp with
    | NGrp.mk k vs subss sub =>
      (if strEq k key then
        (match vs with
        | SL.nil => NGL.cons (NGrp.mk k nv subss (appendNRL sub (NRL.cons row NRL.nil))) rest
        | _ => NGL.cons (NGrp.mk k vs subss (appendNRL sub (NRL.cons (zipRenameNR (avoidCap row vs) nv vs) NRL.nil))) rest)
       else NGL.cons grp (addToGrpsN rest key nv nss row)))

partial def groupN (pfx : String) (rows : NRL) (rest_s : EL) (acc : NGL) : NGL :=
  match rows with
  | NRL.nil => acc
  | NRL.cons r rest =>
    (match r.nps with
    | PL2.nil => groupN pfx rest rest_s acc
    | PL2.cons p tail =>
      (match p with
      | P.pwild => groupN pfx rest rest_s (addToGrpsN acc "_" SL.nil rest_s (NR.mk tail r.nbody))
      | P.pvar x => groupN pfx rest rest_s (addToGrpsN acc "_" (SL.cons x SL.nil) rest_s (NR.mk tail r.nbody))
      | P.plit n => groupN pfx rest rest_s (addToGrpsN acc ("#lit:" ++ natToStr n) SL.nil rest_s (NR.mk tail r.nbody))
      | P.plitc n => groupN pfx rest rest_s (addToGrpsN acc ("#lit:#C:" ++ natToStr n) SL.nil rest_s (NR.mk tail r.nbody))
      | P.plits t => groupN pfx rest rest_s (addToGrpsN acc ("#lit:#S:" ++ t) SL.nil rest_s (NR.mk tail r.nbody))
      | P.pctor c args =>
        if strEq c "Bool.true" || strEq c "Bool.false" then groupN pfx rest rest_s (addToGrpsN acc ("#lit:#B:" ++ c) SL.nil rest_s (NR.mk tail r.nbody))
        else
        (let nv := freshFields pfx 0 (pl2len args);
         let nss := elAppend2 (slToEL nv) rest_s;
         groupN pfx rest rest_s (addToGrpsN acc c nv nss (NR.mk (appendPL2 args tail) r.nbody)))))

partial def allWildN (g : NGL) : Bool :=
  match g with
  | NGL.nil => true
  | NGL.cons grp rest => (match grp with
    | NGrp.mk k _ _ _ => strEq k "_" && allWildN rest)

partial def allWildLitN (g : NGL) : Bool :=
  match g with
  | NGL.nil => true
  | NGL.cons grp rest => (match grp with
    | NGrp.mk k _ _ _ => (strEq k "_" || isLitKey k) && allWildLitN rest)

-- 矩陣展開：把「_」組的列（fallback）下推進每個構造子組，
-- 使巢狀 match 在子模式不匹配時仍能回退（修正 v1.3 記錄的
-- structure scrutinee「建構子+變數混用」缺 fallback 問題）。
partial def defVarsN (g : NGL) : SL :=
  match g with
  | NGL.nil => SL.nil
  | NGL.cons grp rest => (match grp with
    | NGrp.mk k nv _ _ => if strEq k "_" then nv else defVarsN rest)

partial def defRowsN (g : NGL) : NRL :=
  match g with
  | NGL.nil => NRL.nil
  | NGL.cons grp rest => (match grp with
    | NGrp.mk k _ _ ns => if strEq k "_" then ns else defRowsN rest)

partial def repWildP (n : Nat) (acc : PL2) : PL2 :=
  if natEq n 0 then acc else repWildP (n - 1) (PL2.cons P.pwild acc)

partial def pushRowsN (dsrc : NRL) (dv : SL) (k : Nat) (s : Expr) : NRL :=
  match dsrc with
  | NRL.nil => NRL.nil
  | NRL.cons r rest =>
    NRL.cons (NR.mk (repWildP k r.nps) (bindLitVars dv s r.nbody))
      (pushRowsN rest dv k s)

partial def pushGrpsN (g : NGL) (dsrc : NRL) (dv : SL) (s : Expr) : NGL :=
  match g with
  | NGL.nil => NGL.nil
  | NGL.cons grp rest => (match grp with
    | NGrp.mk k nv nss ns =>
      (if strEq k "_" || isLitKey k then
        NGL.cons grp (pushGrpsN rest dsrc dv s)
       else
        NGL.cons (NGrp.mk k nv nss (appendNRL ns (pushRowsN dsrc dv (slLen nv) s)))
          (pushGrpsN rest dsrc dv s)))

-- 字面值組也要有回退：把「_」組的列接到每個字面值組後面
-- （否則 (0, true) | _ 在 (0, false) 時會錯配到第一個分支）
partial def pushLitN (g : NGL) (dsrc : NRL) (dv : SL) (s : Expr) : NGL :=
  match g with
  | NGL.nil => NGL.nil
  | NGL.cons grp rest => (match grp with
    | NGrp.mk k nv nss ns =>
      (if strEq k "_" then NGL.cons grp (pushLitN rest dsrc dv s)
       else NGL.cons (NGrp.mk k nv nss (appendNRL ns (pushRowsN dsrc dv 0 s))) (pushLitN rest dsrc dv s)))

mutual
partial def wildN (s : Expr) (g : NGL) : Expr :=
  match g with
  | NGL.nil => Expr.nat 0
  | NGL.cons grp _ =>
    (match grp with
    | NGrp.mk _ nv nss ns => bindLitVars nv s (compileP nss ns))

partial def litN (s : Expr) (g : NGL) : Expr :=
  match g with
  | NGL.nil => Expr.nat 0
  | NGL.cons grp rst =>
    (match grp with
    | NGrp.mk k nv nss ns =>
      (if strEq k "_" then bindLitVars nv s (compileP nss ns)
       else if strEq (strSub k 0 5) "#suc:" then (match strToNat (strSub k 5 (strLen k)) 0 0 with
         | kk => (match rst with
           | NGL.nil => bindLitVars nv (Expr.bin "-" s (Expr.nat kk)) (compileP nss ns)
           | _ => Expr.ifE (Expr.bin "<=" (Expr.nat kk) s) (bindLitVars nv (Expr.bin "-" s (Expr.nat kk)) (compileP nss ns)) (litN s rst)))
       else if startsWith k "#lit:#B:" && (match rst with
         | NGL.nil => true
         | _ => false) then compileP nss ns
       else Expr.ifE (Expr.bin "==" s (litKeyE (strSub k 5 (strLen k)))) (compileP nss ns) (litN s rst)))

partial def alN (g : NGL) : AL :=
  match g with
  | NGL.nil => AL.nil
  | NGL.cons grp rst =>
    (match grp with
    | NGrp.mk k nv nss ns => AL.cons k nv (compileP nss ns) (alN rst))

partial def compileP (ss : EL) (rows : NRL) : Expr :=
  match ss with
  | EL.nil => (match rows with | NRL.cons r _ => r.nbody | NRL.nil => Expr.nat 0)
  | EL.cons s rest =>
    (match rows with
    | NRL.nil => Expr.nat 0
    | _ =>
      (let g := groupN (fieldPfx s) rows rest NGL.nil;
       if allWildN g then wildN s g
       else if allWildLitN g then litN s (pushLitN g (defRowsN g) (defVarsN g) s)
       else Expr.mat s (alN (pushGrpsN g (defRowsN g) (defVarsN g) s))))
end

-- v2.9 do 區塊的元組重新賦值 (a, b) := e → match e with | (_tq_a, _tq_b) => a := _tq_a; b := _tq_b
mutual
partial def tqRename (p : P) : P :=
  match p with
  | P.pvar v => P.pvar ("_tq_" ++ v)
  | P.pctor c ps => P.pctor c (tqRenameL ps)
  | q => q

partial def tqRenameL (ps : PL2) : PL2 :=
  match ps with
  | PL2.nil => PL2.nil
  | PL2.cons h t => PL2.cons (tqRename h) (tqRenameL t)
end

mutual
partial def tqSets (p : P) (rest : StL) : StL :=
  match p with
  | P.pvar v => StL.cons (St.sset v (Expr.var ("_tq_" ++ v))) rest
  | P.pctor _ ps => tqSetsL ps rest
  | _ => rest

partial def tqSetsL (ps : PL2) (rest : StL) : StL :=
  match ps with
  | PL2.nil => rest
  | PL2.cons h t => tqSets h (tqSetsL t rest)
end

mutual
partial def parseExpr (ts : TL) : PE :=
  if isKw (tokOf ts) "let" then parseLetC (posCol ts) (restOf ts)
  else if isKw (tokOf ts) "have" then parseHave (restOf ts)
  else if isKw (tokOf ts) "show" then parseShow (restOf ts)
  else if isKw (tokOf ts) "if" then parseIf (restOf ts)
  else if isKw (tokOf ts) "match" then parseMatch (restOf ts)
  else parseExprAtom (parseAtom ts)

partial def parseExprAtom (p : PE) : PE :=
  match p with
  | PE.mk e r => parsePipe (parseBin 1 e r)

-- v2.7 管線（最低優先級）：e |>.f args、e |> f、f <| e
partial def parsePipe (p : PE) : PE :=
  match p with
  | PE.mk e r => if isSym (tokOf r) "|>." && isIdTok (tokOf (restOf r)) then
      (match "_fld" ++ natToStr (tokLC r) with
      | t => (match parseHeadPost (PE.mk (Expr.letE t e (chainVar (t ++ "." ++ idText (tokOf (restOf r))) (tokLC r))) (skipN r 2)) with
        | PE.mk e2 r2 => parsePipe (parseBin 1 e2 r2)))
    else if isSym (tokOf r) "|>" then (match parseAtom (restOf r) with
      | PE.mk f r1 => (match parseBin 1 f r1 with
        | PE.mk f2 r2 => parsePipe (PE.mk (pipeApp f2 e (tokLC r)) r2)))
    else if isSym (tokOf r) "<|" then (match parseExpr (restOf r) with
      | PE.mk a r2 => PE.mk (pipeApp e a (tokLC r)) r2)
    else p

partial def pipeApp (f : Expr) (a : Expr) (k : Nat) : Expr :=
  match f with
  | Expr.var x => Expr.call x (EL.cons a EL.nil)
  | Expr.call x xs => Expr.call x (elAppend2 xs (EL.cons a EL.nil))
  | _ => (match "_pp" ++ natToStr k with
    | t => Expr.letE t f (Expr.call t (EL.cons a EL.nil)))

-- s!"..." 插值：把 raw 內容切成字面量段與 {expr} 段，串成 ++ 鏈
partial def interpBraceD (raw : String) (st : Nat) (pos : Nat) (d : Nat) : SP :=
  if !(pos < strLen raw) then SP.mk (strSub raw st pos) pos
  else if natEq (strByte raw pos) 34 then interpBraceD raw st (strLitEnd raw (pos + 1)) d
  else if natEq (strByte raw pos) 123 then interpBraceD raw st (pos + 1) (d + 1)
  else if natEq (strByte raw pos) 125 then (if natEq d 0 then SP.mk (strSub raw st pos) (pos + 1) else interpBraceD raw st (pos + 1) (d - 1))
  else interpBraceD raw st (pos + 1) d

partial def interpBrace (raw : String) (st : Nat) (pos : Nat) : SP := interpBraceD raw st pos 0

partial def litRun (raw : String) (st : Nat) (i : Nat) : SP :=
  if !(i < strLen raw) then SP.mk (strSub raw st i) i
  else if natEq (strByte raw i) 123 then SP.mk (strSub raw st i) i
  else if natEq (strByte raw i) 92 then
    (if natEq (strByte raw (i + 1)) 123 then SP.mk (strSub raw st i ++ "{") (i + 2)
     else SP.mk (strSub raw st i ++ unesc (strByte raw (i + 1))) (i + 2))
  else litRun raw st (i + 1)

partial def interpExpr (ex : String) : Expr :=
  match parseExpr (lexFrom ex 0) with
  | PE.mk e _ => e

partial def interpPiece (ex : String) : Expr := Expr.call "toString" (EL.cons (interpExpr ex) EL.nil)

partial def interpBuild (raw : String) (i : Nat) (acc : Expr) : Expr :=
  if !(i < strLen raw) then acc
  else
    (match litRun raw i i with
    | SP.mk lit j =>
      (let acc2 := Expr.bin "++" acc (Expr.str lit);
       if !(j < strLen raw) then acc2
       else
         (match interpBrace raw (j + 1) (j + 1) with
         | SP.mk ex k => interpBuild raw k (Expr.bin "++" acc2 (interpPiece ex)))))

partial def interpOf (s : String) : Expr := interpBuild (strSub s 2 (strLen s)) 0 (Expr.str "")

partial def parseAtom (ts : TL) : PE :=
  match tokOf ts with
  | Tok.id s => if strEq s "Id.run" then idRunWrap (parseSimple (restOf ts)) else if 1 < strLen s && strEq (strSub s 0 2) "s!" then PE.mk (interpOf s) (restOf ts) else if startsWith s "#F:" || startsWith s "#C:" then parseHeadPost (parseSimple ts) else if isHeadId s then parseCall s (restOf ts) else parseSimple ts
  | Tok.sym s => if strEq s "@" then parseAtom (restOf ts)
    else if strEq s "·" && isSym (tokOf (restOf ts)) "." && isIdTok (tokOf (skipN ts 2)) then parseCall ("_cd" ++ toString (tokLC ts) ++ "." ++ idText (tokOf (skipN ts 2))) (skipN ts 3)
    else if strEq s "(" then parseParenApp (tokLC ts) (parseHeadPost (parseSimple ts)) else parseHeadPost (parseSimple ts)
  | _ => parseHeadPost (parseSimple ts)

-- v2.10 Id.run do：標記起來，讓 desugar 不把它當成 Option／Except 的 do（回傳型別是 Option 時）
partial def idRunWrap (p : PE) : PE :=
  match p with
  | PE.mk e r => (match e with
    | Expr.dob _ => PE.mk (Expr.call "#idrun" (EL.cons e EL.nil)) r
    | _ => p)

-- v2.10 (f x) y：括號運算式後面接引數時套用（let rec 改寫後的呼叫也需要）
partial def parseParenApp (k : Nat) (p : PE) : PE :=
  match p with
  | PE.mk e r => (match parseArgs r with
    | AR.mk xs rx => if elNil xs then p else PE.mk (pipeAppL e xs k) rx)

partial def pipeAppL (f : Expr) (xs : EL) (k : Nat) : Expr :=
  match f with
  | Expr.var x => Expr.call x xs
  | Expr.call x ys => Expr.call x (elAppend2 ys xs)
  | _ => (match "_pa" ++ natToStr k with
    | t => Expr.letE t f (Expr.call t xs))

-- v2.5 點記法鏈：小寫開頭且含兩個以上 `.` 的名稱 a.b.c 拆成 let _fldK := a.b; _fldK.c
partial def dotCountFrom (s : String) (i : Nat) (n : Nat) : Nat :=
  if i < strLen s then dotCountFrom s (i + 1) (if natEq (strByte s i) 46 then n + 1 else n) else n

partial def lastDotFrom (s : String) (i : Nat) (best : Nat) : Nat :=
  if i < strLen s then lastDotFrom s (i + 1) (if natEq (strByte s i) 46 then i else best) else best

partial def isDotChain (s : String) : Bool := (isLowerName s || natEq (strByte s 0) 95) && 2 <= dotCountFrom s 0 0

partial def chainVar (s : String) (k : Nat) : Expr :=
  if isDotChain s then (match lastDotFrom s 0 0 with
    | j => (match "_fld" ++ natToStr k ++ "c" ++ natToStr j with
      | t => Expr.letE t (chainVar (strSub s 0 j) k) (Expr.var (t ++ strSub s j (strLen s)))))
  else if startsWith s "#dotc:" then Expr.call s EL.nil
  else Expr.var s

partial def chainCall (s : String) (xs : EL) (k : Nat) : Expr :=
  if isDotChain s then (match lastDotFrom s 0 0 with
    | j => (match "_fld" ++ natToStr k ++ "c" ++ natToStr j with
      | t => Expr.letE t (chainVar (strSub s 0 j) k) (Expr.call (t ++ strSub s j (strLen s)) xs)))
  else Expr.call s xs

partial def parseCall (s : String) (ts : TL) : PE :=
  parseCallDone s (tokLC ts) (parseArgs ts)

partial def parseCallDone (s : String) (k : Nat) (ar : AR) : PE :=
  match ar with
  | AR.mk xs rx => if elNil xs && strEq (aliasName s) s then parsePostfix (PE.mk (chainVar s k) rx) else PE.mk (chainCall (aliasName s) xs k) rx

partial def methodStartFrom (ts : TL) : Bool :=
  if isIdTok (tokOf ts) then (if isSym (tokOf (restOf ts)) ":=" then true else if isIdTok (tokOf (restOf ts)) then methodStartFrom (restOf ts) else false)
  else false

partial def parseArgs (ts : TL) : AR :=
  if startsAtom (tokOf ts) && !(methodStartFrom ts) then parseArgsOne (parseSimple ts)
  else AR.mk EL.nil ts

partial def parseArgsOne (p : PE) : AR :=
  match p with
  | PE.mk e r => consArg e (parseArgs r)

partial def parseSimple (ts : TL) : PE := parsePostfix (parseSimple0 ts)

-- 後綴索引：e[i]! / e[i] → arrGet；e[i]? → arrGetOpt
partial def parsePostfix (p : PE) : PE :=
  match p with
  | PE.mk e r => if isSym (tokOf r) "[idx" then parseIdx e (parseExpr (restOf r))
    else if isSym (tokOf r) "#dot" && isIdTok (tokOf (restOf r)) then
      (let t := "_fld" ++ natToStr (tokLC r);
       parsePostfix (PE.mk (Expr.letE t e (chainVar (t ++ "." ++ idText (tokOf (restOf r))) (tokLC r))) (restOf (restOf r))))
    else p

-- 位於呼叫開頭的 (e).f：後面的引數屬於 f
partial def isFldChain (e : Expr) : Bool :=
  match e with
  | Expr.letE t _ b => startsWith t "_fld" && (match b with
    | Expr.var x => startsWith x (t ++ ".")
    | _ => isFldChain b)
  | _ => false

partial def callify (e : Expr) (xs : EL) : Expr :=
  match e with
  | Expr.letE t v b => Expr.letE t v (callify b xs)
  | Expr.var x => Expr.call x xs
  | _ => e

partial def parseHeadPost (p : PE) : PE :=
  match p with
  | PE.mk e r => if isFldChain e then (match parseArgs r with
      | AR.mk xs rx => if elNil xs then p else PE.mk (callify e xs) rx)
    else p

partial def parseIdx (e : Expr) (p : PE) : PE :=
  match p with
  | PE.mk i r => if isSym (tokOf r) "]" then
      (if isSym (tokOf (restOf r)) "!" then parsePostfix (PE.mk (Expr.call "#idx" (EL.cons e (EL.cons i EL.nil))) (restOf (restOf r)))
       else if isSym (tokOf (restOf r)) "?" then parsePostfix (PE.mk (Expr.call "arrGetOpt" (EL.cons e (EL.cons i EL.nil))) (restOf (restOf r)))
       else parsePostfix (PE.mk (Expr.call "arrGet" (EL.cons e (EL.cons i EL.nil))) (restOf r)))
    else PE.mk e TL.nil

-- #[a, b, c]：先解析成串列，再轉成 arrPush 鏈
partial def arrOfCons (acc : Expr) (e : Expr) : Expr :=
  match e with
  | Expr.call f xs => if strEq f "List.cons" then (match xs with
      | EL.cons h (EL.cons t EL.nil) => arrOfCons (Expr.call "arrPush" (EL.cons acc (EL.cons h EL.nil))) t
      | _ => acc) else acc
  | _ => acc

partial def parseArrLit (ts : TL) : PE :=
  match parseListLit ts with
  | PE.mk e r => PE.mk (arrOfCons (Expr.call "arrEmpty" EL.nil) e) r

partial def parseSimple0 (ts : TL) : PE :=
  match tokOf ts with
  | Tok.num n => PE.mk (Expr.nat n) (restOf ts)
  | Tok.str s => PE.mk (Expr.str s) (restOf ts)
  | Tok.id s =>
    if strEq s "true" then PE.mk (Expr.call "Bool.true" EL.nil) (restOf ts)
    else if strEq s "false" then PE.mk (Expr.call "Bool.false" EL.nil) (restOf ts)
    else if strEq s "fun" then parseLam (restOf ts)
    else if strEq s "do" then parseDoBlock (restOf ts)
    else if strEq s "none" then PE.mk (Expr.call "Option.none" EL.nil) (restOf ts)
    else if 1 < strLen s && strEq (strSub s 0 2) "s!" then PE.mk (interpOf s) (restOf ts)
    else if startsWith s "#F:" || startsWith s "#C:" then PE.mk (Expr.call s EL.nil) (restOf ts)
    else if isReserved s then PE.mk (Expr.nat 0) TL.nil
    else PE.mk (chainVar s (tokLC ts)) (restOf ts)
  | Tok.sym s =>
    if strEq s "(" then (match cdotNames (restOf ts) 0 with
      | SL.nil => parseParen (restOf ts)
      | cds => (match parseParen (restOf ts) with
        | PE.mk e r => PE.mk (Expr.lam cds e) r))
    else if strEq s "·" then (if isSym (tokOf (restOf ts)) "." && isIdTok (tokOf (skipN ts 2)) then parsePostfix (PE.mk (chainVar ("_cd" ++ toString (tokLC ts) ++ "." ++ idText (tokOf (skipN ts 2))) (tokLC ts)) (skipN ts 3))
      else PE.mk (Expr.var ("_cd" ++ toString (tokLC ts))) (restOf ts))
    else if strEq s "!" then parseBang (restOf ts)
    else if strEq s "[" then parseListLit (restOf ts)
    else if strEq s "#[" then parseArrLit (restOf ts)
    else if strEq s "-" then parseNeg (restOf ts)
    else if strEq s "{" then parseBrace (restOf ts)
    else if strEq s "⟨" then parseAnon (restOf ts)
    else PE.mk (Expr.nat 0) TL.nil
  | _ => PE.mk (Expr.nat 0) TL.nil

-- v2.4 structure 字面值：{ x := e, y := e } → #mk，{ p with x := e } → #with（欄位以 名稱字串、運算式 交錯排列）
partial def isFieldStart (ts : TL) : Bool :=
  isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":="

partial def parseBrace (ts : TL) : PE :=
  if isFieldStart ts then (match parseSFields ts with
    | PE.mk e r => (match e with
      | Expr.call fn xs => if strEq fn "#fsA" then PE.mk (Expr.call "#asc" (EL.cons (Expr.call "#mk" (elInitE xs)) (EL.cons (elLastE xs) EL.nil))) r
        else PE.mk (Expr.call "#mk" xs) r
      | _ => PE.mk e TL.nil))
  else if isSym (tokOf ts) "}" then PE.mk (Expr.nat 0) TL.nil
  else (match parseExpr ts with
    | PE.mk b r => if isIdTok (tokOf r) && strEq (idText (tokOf r)) "with" then (match parseSFields (restOf r) with
        | PE.mk e r2 => (match e with
          | Expr.call _ xs => PE.mk (Expr.call "#with" (EL.cons b xs)) r2
          | _ => PE.mk e TL.nil))
      else PE.mk b TL.nil)

-- 回傳 Expr.call "#fs" [名稱, 值, ...]，吃掉結尾的 }
partial def parseSFields (ts : TL) : PE :=
  if isSym (tokOf ts) "}" then PE.mk (Expr.call "#fs" EL.nil) (restOf ts)
  else if isFieldStart ts then (match parseExpr (restOf (restOf ts)) with
    | PE.mk v r => (match (if isSym (tokOf r) ":" then (match parseTyArrow (restOf r) with
          | TR.mk t r3 => if isSym (tokOf r3) "}" then PE.mk (Expr.call "#fsA" (EL.cons (tyToE t) EL.nil)) (restOf r3) else PE.mk (Expr.nat 0) TL.nil)
        else parseSFields (if isSym (tokOf r) "," then restOf r else r)) with
      | PE.mk rest r2 => (match rest with
        | Expr.call fn xs => PE.mk (Expr.call fn (EL.cons (Expr.str (idText (tokOf ts))) (EL.cons v xs))) r2
        | _ => PE.mk rest TL.nil)))
  else PE.mk (Expr.nat 0) TL.nil

partial def parseNeg (ts : TL) : PE :=
  match parseSimple ts with
  | PE.mk e r => PE.mk (Expr.call "#neg" (EL.cons e EL.nil)) r

partial def parseParen (ts : TL) : PE :=
  parseParenEnd (parseExpr ts)

-- v2.6 (a, b, c) → Prod.mk a (Prod.mk b c)
partial def parseTupleRest (e : Expr) (p : PE) : PE :=
  match p with
  | PE.mk e2 r => if isSym (tokOf r) "," then (match parseTupleRest e2 (parseExpr (restOf r)) with
      | PE.mk t r3 => PE.mk (Expr.call "Prod.mk" (EL.cons e (EL.cons t EL.nil))) r3)
    else if isSym (tokOf r) ")" then PE.mk (Expr.call "Prod.mk" (EL.cons e (EL.cons e2 EL.nil))) (restOf r)
    else PE.mk e TL.nil

partial def parseParenEnd (p : PE) : PE :=
  match p with
  | PE.mk e r => if isSym (tokOf r) ")" then PE.mk e (restOf r)
    else if isSym (tokOf r) "," then parseTupleRest e (parseExpr (restOf r))
    else if isSym (tokOf r) ":" then (match parseTyArrow (restOf r) with
      | TR.mk t r2 => if isSym (tokOf r2) ")" then PE.mk (Expr.call "#asc" (EL.cons e (EL.cons (tyToE t) EL.nil))) (restOf r2) else PE.mk e TL.nil)
    else PE.mk e TL.nil

-- v3.6 與 Lean 相同：`!` 的運算元在優先序 40 解析（`!f x` 是 `!(f x)`、`!a :: b` 是 `!(a :: b)`、`!a == b` 是 `!(a == b)`，`&&`／`||` 不包含在內）
partial def parseBang (ts : TL) : PE :=
  match parseAtom ts with
  | PE.mk e r => (match parseBin 30 e r with
    | PE.mk e2 r2 => PE.mk (Expr.bnot e2) r2)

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

-- v2.9 項層級的 let：值在「行首、欄位不大於 let」的 token 前結束（之後是本體），
-- 避免 `let n := s` 換行 `n` 被當成函式套用 `s n`
partial def splitLet (ts : TL) (bc : Nat) (dep : Nat) (acc : TL) : SplitT :=
  match ts with
  | TL.nil => SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) TL.nil
  | TL.cons t p r => if isEof t then SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) ts
    else if natEq dep 0 && (match acc with | TL.nil => false | TL.cons _ _ _ => true) && natEq (p % 2) 1 && (p % 1048576) / 2 <= bc
      then SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) ts
    else if isSym t "(" || isSym t "[" || isSym t "{" || isSym t "⟨" then splitLet r bc (dep + 1) (TL.cons t p acc)
    else if isSym t ")" || isSym t "]" || isSym t "}" || isSym t "⟩" then (if natEq dep 0 then SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) ts
      else splitLet r bc (dep - 1) (TL.cons t p acc))
    else splitLet r bc dep (TL.cons t p acc)

partial def parseExprUpTo (ts : TL) (bc : Nat) : PE :=
  match splitLet ts bc 0 TL.nil with
  | SplitT.mk piece _ => (match parseExpr piece with
    | PE.mk v lo => PE.mk v (skipCount ts (tlCount piece - tlCount lo)))

partial def parseLetC (bc : Nat) (ts : TL) : PE :=
  if isSym (tokOf ts) "⟨" || isSym (tokOf ts) "(" then (match parsePatN ts with
    | PNR.mk pat r => if isSym (tokOf r) ":=" then (match parseExprUpTo (restOf r) bc with
        | PE.mk v r2 => (match parseExpr (if isSym (tokOf r2) ";" then restOf r2 else r2) with
          | PE.mk b r3 => PE.mk (compileP (EL.cons v EL.nil) (NRL.cons (NR.mk (PL2.cons pat PL2.nil) b) NRL.nil)) r3))
      else PE.mk (Expr.nat 0) TL.nil)
  else if isSym (tokOf (restOf ts)) ":=" then parseLetVal (idText (tokOf ts)) (parseExprUpTo (restOf (restOf ts)) bc)
  else if isSym (tokOf (restOf ts)) ":" then
    (match parseTyArrow (restOf (restOf ts)) with
    | TR.mk t r1 => if isSym (tokOf r1) ":=" && tyClosed t then parseLetVal (idText (tokOf ts)) (ascPE t (parseExprUpTo (restOf r1) bc))
      else (match skipToColonEq (restOf (restOf ts)) with
      | r => if isSym (tokOf r) ":=" then parseLetVal (idText (tokOf ts)) (parseExprUpTo (restOf r) bc)
        else PE.mk (Expr.nat 0) TL.nil))
  else PE.mk (Expr.nat 0) TL.nil

partial def parseLetVal (name : String) (p : PE) : PE :=
  match p with
  | PE.mk v r => parseLetBody name v (if isSym (tokOf r) ";" then restOf r else r)

partial def parseLetBody (name : String) (v : Expr) (ts : TL) : PE :=
  parseLetFin name v (parseExpr ts)

partial def parseLetFin (name : String) (v : Expr) (p : PE) : PE :=
  match p with
  | PE.mk b r => PE.mk (Expr.letE name v b) r

partial def skipToColonEq (ts : TL) : TL :=
  if isSym (tokOf ts) ":=" then ts
  else if isEof (tokOf ts) then ts
  else if isTopKw (tokOf ts) then ts
  else skipToColonEq (restOf ts)

partial def parseHave (ts : TL) : PE :=
  match collectNames ts with
  | SR.mk names r =>
    (match skipToColonEq r with
    | r2 => if isSym (tokOf r2) ":=" then parseLetVal (headName names) (parseExpr (restOf r2))
      else PE.mk (Expr.nat 0) TL.nil)

partial def skipToFrom (ts : TL) : TL :=
  if isKw (tokOf ts) "from" then restOf ts
  else if isEof (tokOf ts) then ts
  else if isTopKw (tokOf ts) then ts
  else skipToFrom (restOf ts)

partial def parseShow (ts : TL) : PE :=
  parseExpr (skipToFrom ts)

-- v2.5 匿名建構子 ⟨a, b⟩ → #anon（型別檢查後依預期型別換成唯一的建構子）
partial def parseAnon (ts : TL) : PE :=
  if isSym (tokOf ts) "⟩" then PE.mk (Expr.call "#anon" EL.nil) (restOf ts)
  else (match parseExpr ts with
    | PE.mk e r => if isSym (tokOf r) "," then (match parseAnon (restOf r) with
        | PE.mk rest r2 => (match rest with
          | Expr.call _ xs => PE.mk (Expr.call "#anon" (EL.cons e xs)) r2
          | _ => PE.mk e TL.nil))
      else if isSym (tokOf r) "⟩" then PE.mk (Expr.call "#anon" (EL.cons e EL.nil)) (restOf r)
      else PE.mk e TL.nil)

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

partial def parseStmtLet (x : String) (ts : TL) : StOne :=
  if isSym (tokOf ts) "<-" then parseStmtVal (fun e => St.sbind x e) (parseExpr (restOf ts))
  else if isSym (tokOf ts) ":=" then parseStmtVal (fun e => St.slet x e) (parseExpr (restOf ts))
  else if isSym (tokOf ts) ":" then
    (match parseTyArrow (restOf ts) with
    | TR.mk t r1 => if isSym (tokOf r1) ":=" && tyClosed t then parseStmtVal (fun e => St.slet x e) (ascPE t (parseExpr (restOf r1)))
      else (match skipToColonEq (restOf ts) with
      | r => if isSym (tokOf r) ":=" then parseStmtVal (fun e => St.slet x e) (parseExpr (restOf r))
        else stSynErr))
  else stSynErr

partial def parseStmtVal (mk : Expr -> St) (p : PE) : StOne :=
  match p with
  | PE.mk e r => StOne.mk (mk e) r

partial def parseStmt (ts : TL) : StOne :=
  if isKw (tokOf ts) "let" then (if strEq (idText (tokOf (restOf ts))) "mut"
    then markMut (parseStmtLet (idText (tokOf (restOf (restOf ts)))) (restOf (restOf (restOf ts))))
    else parseStmtLet (idText (tokOf (restOf ts))) (restOf (restOf ts)))
  else if isKw (tokOf ts) "return" then parseStmtRet (parseExpr (restOf ts))
  else if isKw (tokOf ts) "for" then parseForStmt (restOf ts)
  else if isKw (tokOf ts) "while" then parseWhileStmt (restOf ts)
  else if isKw (tokOf ts) "break" then StOne.mk (St.sexp (Expr.call "#break" EL.nil)) (restOf ts)
  else if isKw (tokOf ts) "continue" then StOne.mk (St.sexp (Expr.call "#continue" EL.nil)) (restOf ts)
  else if isKw (tokOf ts) "if" && isKw (tokOf (restOf ts)) "let" then parseStmtIfLet (skipN ts 2)
  else if isKw (tokOf ts) "if" then parseStmtIf (restOf ts)
  else if isKw (tokOf ts) "match" then parseStmtMatch (restOf ts)
  else if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":=" then parseStmtSet (idText (tokOf ts)) (restOf (restOf ts))
  else if isSym (tokOf ts) "(" && isIdTok (tokOf (restOf ts)) && isSym (tokOf (skipN ts 2)) "," then parseStmtTupSet ts
  else parseStmtExp (parseExpr ts)

partial def parseStmtTupSet (ts : TL) : StOne :=
  match parsePatN ts with
  | PNR.mk p r1 => if isSym (tokOf r1) ":=" then (match parseExpr (restOf r1) with
      | PE.mk e r2 => StOne.mk (St.sexp (compileP (EL.cons e EL.nil)
          (NRL.cons (NR.mk (PL2.cons (tqRename p) PL2.nil) (Expr.dob (tqSets p StL.nil))) NRL.nil))) r2)
    else parseStmtExp (parseExpr ts)

-- v2.3 語句層級的 if：if c then <區塊> [else if … | else <區塊>]，分支內可重新賦值 mut 變數、可 return
partial def parseStmtIf (ts : TL) : StOne :=
  if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":" then parseStmtIfC (parseExpr (restOf (restOf ts)))
  else parseStmtIfC (parseExpr ts)

partial def parseStmtIfC (p : PE) : StOne :=
  match p with
  | PE.mk c r1 => if isKw (tokOf r1) "then" then
      (match parseBlock (restOf r1) (posCol (restOf r1)) with
      | StsR.mk tb r2 => if isKw (tokOf r2) "else" then
          (if isKw (tokOf (restOf r2)) "if" then (match parseStmtIfAny (restOf (restOf r2)) with
              | StOne.mk st r3 => StOne.mk (St.sexp (Expr.ifE c (Expr.dob tb) (Expr.dob (StL.cons st StL.nil)))) r3)
           else (match parseBlock (restOf r2) (posCol (restOf r2)) with
              | StsR.mk eb r3 => StOne.mk (St.sexp (Expr.ifE c (Expr.dob tb) (Expr.dob eb))) r3))
        else StOne.mk (St.sexp (Expr.ifE c (Expr.dob tb) (Expr.dob (StL.cons (St.sexp (Expr.call "pure" (EL.cons (Expr.call "Unit.unit" EL.nil) EL.nil))) StL.nil)))) r2)
    else stSynErr

-- v2.9 do 區塊裡的 `if let p := e then <块> [else <块>]` → match（else 省略時為 pure ()）
partial def parseStmtIfLet (ts : TL) : StOne :=
  match parsePatN ts with
  | PNR.mk p r1 => if isSym (tokOf r1) ":=" then (match parseExpr (restOf r1) with
      | PE.mk e r2 => if isKw (tokOf r2) "then" then (match parseBlock (restOf r2) (posCol (restOf r2)) with
          | StsR.mk tb r3 => (let mk := fun (eb : StL) (r4 : TL) => StOne.mk (St.sexp (compileP (EL.cons e EL.nil)
                (NRL.cons (NR.mk (PL2.cons p PL2.nil) (Expr.dob tb))
                  (NRL.cons (NR.mk (PL2.cons P.pwild PL2.nil) (Expr.dob eb)) NRL.nil)))) r4;
              if isKw (tokOf r3) "else" then (if isKw (tokOf (restOf r3)) "if" then (match parseStmtIfAny (skipN r3 2) with
                  | StOne.mk st r4 => mk (StL.cons st StL.nil) r4)
                else (match parseBlock (restOf r3) (posCol (restOf r3)) with
                  | StsR.mk eb r4 => mk eb r4))
              else mk (StL.cons (St.sexp (Expr.call "pure" (EL.cons (Expr.call "Unit.unit" EL.nil) EL.nil))) StL.nil) r3))
        else stSynErr)
    else stSynErr

-- v2.9 語句層級的 match：每個分支是一段語句（可重新賦值 mut 變數、可 return）
partial def parseStmtMatch (ts : TL) : StOne :=
  match parseScruts (if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":" then skipN ts 2 else ts) with
  | ELR.mk ss r1 => if isKw (tokOf r1) "with" then (match parseMRowsS (restOf r1) with
      | NRLR.mk rows r2 => if isNRNil rows || !(rowLenOk ss rows) then stSynErr
        else StOne.mk (St.sexp (compileP ss rows)) r2)
    else stSynErr

partial def parseStmtIfAny (ts : TL) : StOne :=
  if isKw (tokOf ts) "let" then parseStmtIfLet (restOf ts) else parseStmtIf ts

partial def markMut (p : StOne) : StOne :=
  match p with
  | StOne.mk st r => (match st with
    | St.slet x e => StOne.mk (St.smut x e) r
    | _ => StOne.mk st r)

partial def parseStmtSet (x : String) (ts : TL) : StOne :=
  match parseExpr ts with
  | PE.mk e r => StOne.mk (St.sset x e) r

-- for x in [a:b] do <块>
partial def parseWhileStmt (ts : TL) : StOne :=
  match parseExpr ts with
  | PE.mk c r => if isKw (tokOf r) "do" then (match parseBlock (restOf r) (posCol (restOf r)) with
    | StsR.mk body rr => StOne.mk (St.swhile c body) rr)
    else stSynErr

-- `[a:b]` 是範圍、`[a, b]` 是串列：在 `[` 內深度 0 找 `:` 判別
partial def colonInBracket (d : Nat) (ts : TL) : Bool :=
  if isEof (tokOf ts) then false
  else if natEq d 0 then false
  else if isSym (tokOf ts) ":" then true
  else if isSym (tokOf ts) "[" then colonInBracket (d + 1) (restOf ts)
  else if isSym (tokOf ts) "]" then colonInBracket (d - 1) (restOf ts)
  else colonInBracket d (restOf ts)

-- `for _ in …`：迴圈變數要能傳給展開出的迴圈函式，換成一個不會被寫到的名字
partial def forVar (x : String) : String := if strEq x "_" then "_loopv" else x

partial def parseForStmt (ts : TL) : StOne :=
  if isIdTok (tokOf ts) && isKw (tokOf (restOf ts)) "in" && isSym (tokOf (restOf (restOf ts))) "[" && colonInBracket 1 (restOf (restOf (restOf ts))) then
    parseForRange (forVar (idText (tokOf ts))) (restOf (restOf (restOf ts)))
  else if isIdTok (tokOf ts) && isKw (tokOf (restOf ts)) "in" then
    parseForList (forVar (idText (tokOf ts))) (restOf (restOf ts))
  else if isSym (tokOf ts) "(" || isSym (tokOf ts) "⟨" then parseForPat (parsePatAtomN ts)
  else stSynErr

-- v2.11 do 區塊內無法解析的語句：以前會靜默丟掉區塊其餘部分，現在推導時回報語法錯誤
partial def stSynErr : StOne := StOne.mk (St.sexp (Expr.call "#syn" EL.nil)) TL.nil

-- v2.11 `for (a, b) in xs do body` → `for _fpv in xs do match _fpv with | (a, b) => body`
partial def parseForPat (pr : PNR) : StOne :=
  match pr with
  | PNR.mk p r1 => if isKw (tokOf r1) "in" then (match parseForList "_fpv" (restOf r1) with
      | StOne.mk (St.sforl x e body) r2 => StOne.mk (St.sforl x e (StL.cons (St.sexp (compileP (EL.cons (Expr.var "_fpv") EL.nil)
          (NRL.cons (NR.mk (PL2.cons p PL2.nil) (Expr.dob body)) NRL.nil))) StL.nil)) r2
      | other => other)
    else stSynErr

partial def parseForList (x : String) (ts : TL) : StOne :=
  match parseExpr ts with
  | PE.mk e r => if isKw (tokOf r) "do" then
    (match parseBlock (restOf r) (posCol (restOf r)) with
    | StsR.mk body rr => StOne.mk (St.sforl x e body) rr)
    else stSynErr

partial def parseForRange (x : String) (ts : TL) : StOne :=
  match parseExpr ts with
  | PE.mk a r1 => if isSym (tokOf r1) ":" then parseForEnd x a (parseExpr (restOf r1)) else stSynErr

partial def parseForEnd (x : String) (a : Expr) (p : PE) : StOne :=
  match p with
  | PE.mk b r2 => if isSym (tokOf r2) "]" && isKw (tokOf (restOf r2)) "do" then parseForBody x a b (restOf (restOf r2)) else stSynErr

partial def parseForBody (x : String) (a : Expr) (b : Expr) (ts : TL) : StOne :=
  match parseBlock ts (posCol ts) with
  | StsR.mk body rr => StOne.mk (St.sfor x a b body) rr

partial def parseStmtRet (p : PE) : StOne :=
  match p with
  | PE.mk e r => StOne.mk (St.sret e) r

partial def parseStmtExp (p : PE) : StOne :=
  match p with
  | PE.mk e r => StOne.mk (St.sexp e) r

partial def posCol (ts : TL) : Nat :=
  match ts with
  | TL.nil => 0
  | TL.cons _ p _ => (p % 1048576) / 2

partial def posLine (ts : TL) : Nat :=
  match ts with
  | TL.nil => 0
  | TL.cons _ p _ => p / 1048576

partial def posFirst (ts : TL) : Bool :=
  match ts with
  | TL.nil => false
  | TL.cons _ p _ => natEq (p % 2) 1

partial def isEofTL (ts : TL) : Bool :=
  match ts with
  | TL.nil => true
  | TL.cons t _ _ => isEof t

partial def tlCount (ts : TL) : Nat :=
  match ts with
  | TL.nil => 0
  | TL.cons t _ r => if isEof t then 0 else 1 + tlCount r

partial def skipCount (ts : TL) (k : Nat) : TL :=
  if natEq k 0 then ts else skipCount (restOf ts) (k - 1)

partial def appendStL (a : StL) (b : StL) : StL :=
  match a with
  | StL.nil => b
  | StL.cons st r => StL.cons st (appendStL r b)

-- 切出一个语句：从 ts 开始，直到遇到"行首且欄位 <= bc"的 token（或 eof）。欄位剛好 = bc 的行首 `|` 是 match 分支的延續，不切。
-- 结果是一个以 eof 结尾的新列表（piece），rest 是原列表中的剩余部分。
-- v2.11 `| p => match e with` 後面換行的分支欄位比區塊小：不在這些 | 切開，交給 match 依欄位決定分支歸屬
partial def tlHasKw (ts : TL) (k : String) : Bool :=
  match ts with
  | TL.nil => false
  | TL.cons t _ r => isKw t k || tlHasKw r k

partial def splitGo (ts : TL) (bc : Nat) (acc : TL) : SplitT :=
  match ts with
  | TL.nil => SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) TL.nil
  | TL.cons t p r => if isEof t then SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) ts
    else if (match acc with | TL.nil => false | TL.cons _ _ _ => true) && natEq (p % 2) 1 && (p % 1048576) / 2 <= bc
      && !((isSym t "|" || isKw t "else") && natEq ((p % 1048576) / 2) bc)
      && !(isSym t "|" && tlHasKw acc "match")
      then SplitT.mk (revTL acc (TL.cons Tok.eof 0 TL.nil)) ts
      else splitGo r bc (TL.cons t p acc)

partial def dropSemiTL (r : TL) : TL :=
  if isSym (tokOf r) ";" then restOf r else r

partial def continuesBlock (r : TL) (bc : Nat) : Bool :=
  !(isEofTL r) && posFirst r && natEq (posCol r) bc

-- v2.5 do 區塊裡的 let ⟨a, b⟩ := e / let ⟨a, b⟩ ← e：先綁到暫存變數，再逐一取出樣式變數
partial def patVarsP (p : P) (acc : SL) : SL :=
  match p with
  | P.pvar x => SL.cons x acc
  | P.pctor _ args => patVarsPL args acc
  | _ => acc

partial def patVarsPL (ps : PL2) (acc : SL) : SL :=
  match ps with
  | PL2.nil => acc
  | PL2.cons h t => patVarsPL t (patVarsP h acc)

partial def patLets (pat : P) (t : String) (vs : SL) : StL :=
  match vs with
  | SL.nil => StL.nil
  | SL.cons v r => StL.cons (St.slet v (compileP (EL.cons (Expr.var t) EL.nil) (NRL.cons (NR.mk (PL2.cons pat PL2.nil) (Expr.var v)) NRL.nil))) (patLets pat t r)

partial def parseStmtLetPat (ts : TL) : StsR :=
  match parsePatN ts with
  | PNR.mk pat r => (match "_pv" ++ natToStr (tokLC ts) with
    | t => if isSym (tokOf r) ":=" || isSym (tokOf r) "<-" then (match parseExpr (restOf r) with
        | PE.mk v r2 => StsR.mk (StL.cons (if isSym (tokOf r) ":=" then St.slet t v else St.sbind t v) (patLets pat t (patVarsP pat SL.nil))) r2)
      else StsR.mk StL.nil TL.nil)

partial def parseStmtsPiece (ts : TL) : StsR :=
  if isKw (tokOf ts) "let" && (isSym (tokOf (restOf ts)) "⟨" || isSym (tokOf (restOf ts)) "(") then (match parseStmtLetPat (restOf ts) with
    | StsR.mk ss pr => if isSym (tokOf pr) ";" && !(isEofTL (restOf pr)) then (match parseStmtsPiece (restOf pr) with
        | StsR.mk ss2 lo => StsR.mk (appendStL ss ss2) lo)
      else StsR.mk ss pr)
  else match parseStmt ts with
  | StOne.mk st pr => if isSym (tokOf pr) ";" && !(isEofTL (restOf pr)) then (match parseStmtsPiece (restOf pr) with
    | StsR.mk ss2 lo => StsR.mk (StL.cons st ss2) lo)
    else StsR.mk (StL.cons st StL.nil) pr

-- 一个 do 块：语句以"欄位等于 bc 的行首 token"分隔；欄位更小的行首 token 结束整个块
partial def parseBlock (ts : TL) (bc : Nat) : StsR :=
  match splitGo ts bc TL.nil with
  | SplitT.mk piece _ => (match parseStmtsPiece piece with
    | StsR.mk ss lo => (match skipCount ts (tlCount piece - tlCount lo) with
      | r => (if natEq (tlCount piece - tlCount lo) 0 then StsR.mk ss ts
        else (if continuesBlock (dropSemiTL r) bc then (match parseBlock (dropSemiTL r) bc with
          | StsR.mk ss2 rr => StsR.mk (appendStL ss ss2) rr)
          else StsR.mk ss r))))

partial def parseDoBlock (ts : TL) : PE :=
  match parseBlock ts (posCol ts) with
  | StsR.mk ss r => PE.mk (Expr.dob ss) r

-- v2.6 lambda 參數逐一解析：名稱、(x y : T)（封閉型別時加標註）、樣式 (a, b) / ⟨a, b⟩
partial def parseLam (ts : TL) : PE :=
  if isSym (tokOf ts) "=>" then (match parseExpr (restOf ts) with
    | PE.mk b r => PE.mk (Expr.lam SL.nil b) r)
  else if isIdTok (tokOf ts) && !(isReserved (idText (tokOf ts))) then lamAdd (idText (tokOf ts)) (parseLam (restOf ts))
  else if isSym (tokOf ts) "⟨" || (isSym (tokOf ts) "(" && parenHasComma (restOf ts) 0) then (match parsePatN ts with
    | PNR.mk pat r => lamPat ("_lpv" ++ toString (tokLC ts)) pat (parseLam r))
  else if isSym (tokOf ts) "(" then (match collectNames (restOf ts) with
    | SR.mk names r => if isSym (tokOf r) ")" then lamAddL names (parseLam (restOf r))
      else if isSym (tokOf r) ":" then (match parseTyArrow (restOf r) with
        | TR.mk t r2 => if isSym (tokOf r2) ")" && tyClosed t then lamTyped names t (parseLam (restOf r2))
          else lamAddL names (parseLam (skipParen 1 (restOf r))))
      else PE.mk (Expr.nat 0) TL.nil)
  else PE.mk (Expr.nat 0) TL.nil

partial def lamAdd (x : String) (p : PE) : PE :=
  match p with
  | PE.mk (Expr.lam ps b) r => PE.mk (Expr.lam (SL.cons x ps) b) r
  | q => q

partial def lamAddL (xs : SL) (p : PE) : PE :=
  match p with
  | PE.mk (Expr.lam ps b) r => PE.mk (Expr.lam (slAppend xs ps) b) r
  | q => q

partial def lamTyped (xs : SL) (t : Ty) (p : PE) : PE :=
  match p with
  | PE.mk (Expr.lam ps b) r => PE.mk (Expr.lam (slAppend (lamRen xs) ps) (lamAsc xs t b)) r
  | q => q

partial def lamPat (v : String) (pat : P) (p : PE) : PE :=
  match p with
  | PE.mk (Expr.lam ps b) r => PE.mk (Expr.lam (SL.cons v ps) (compileP (EL.cons (Expr.var v) EL.nil) (NRL.cons (NR.mk (PL2.cons pat PL2.nil) b) NRL.nil))) r
  | q => q

partial def parseLamBody (ps : SL) (p : PE) : PE :=
  match p with
  | PE.mk b r => PE.mk (Expr.lam ps b) r

partial def parseIf (ts : TL) : PE :=
  if isKw (tokOf ts) "let" then parseIfLet (restOf ts)
  else if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":" then parseIfCond (parseExpr (restOf (restOf ts)))
  else parseIfCond (parseExpr ts)

partial def parseIfLet (ts : TL) : PE :=
  (match parsePatN ts with
  | PNR.mk p r1 =>
    if isSym (tokOf r1) ":=" then
      (match parseExpr (restOf r1) with
      | PE.mk e r2 =>
        if isKw (tokOf r2) "then" then
          (match parseExpr (restOf r2) with
          | PE.mk t r3 =>
            if isKw (tokOf r3) "else" then
              (match parseExpr (restOf r3) with
              | PE.mk f r4 => PE.mk (compileP (EL.cons e EL.nil)
                (NRL.cons (NR.mk (PL2.cons p PL2.nil) t)
                  (NRL.cons (NR.mk (PL2.cons P.pwild PL2.nil) f) NRL.nil))) r4)
            else PE.mk (Expr.nat 0) TL.nil)
        else PE.mk (Expr.nat 0) TL.nil)
    else PE.mk (Expr.nat 0) TL.nil)

partial def parseIfCond (p : PE) : PE :=
  match p with
  | PE.mk c r1 => if isKw (tokOf r1) "then" then parseIfThen c (parseExpr (restOf r1)) else PE.mk c TL.nil

partial def parseIfThen (c : Expr) (p : PE) : PE :=
  match p with
  | PE.mk t r2 => if isKw (tokOf r2) "else" then parseIfElse c t (parseExpr (restOf r2)) else PE.mk c TL.nil

partial def parseIfElse (c : Expr) (t : Expr) (p : PE) : PE :=
  match p with
  | PE.mk e r3 => PE.mk (Expr.ifE c t e) r3

partial def elLen (xs : EL) : Nat :=
  match xs with
  | EL.nil => 0
  | EL.cons _ r => 1 + elLen r

partial def rowLenOk (ss : EL) (rows : NRL) : Bool :=
  match rows with
  | NRL.nil => true
  | NRL.cons r rest => natEq (pl2len r.nps) (elLen ss) && rowLenOk ss rest

partial def isNRNil (rows : NRL) : Bool :=
  match rows with
  | NRL.nil => true
  | _ => false

partial def parseMatch (ts : TL) : PE :=
  if isIdTok (tokOf ts) && isSym (tokOf (restOf ts)) ":" then
    (match parseScruts (restOf (restOf ts)) with
    | ELR.mk ss r1 => parseMatchDone ss r1)
  else
    (match parseScruts ts with
    | ELR.mk ss r1 => parseMatchDone ss r1)

partial def parseMatchDone (ss : EL) (r1 : TL) : PE :=
  if isKw (tokOf r1) "with" then
    (match parseMRowsN (restOf r1) with
    | NRLR.mk rows r2 =>
      (if isNRNil rows then PE.mk (Expr.nat 0) TL.nil
       else if rowLenOk ss rows then PE.mk (compileP ss rows) r2
       else PE.mk (Expr.nat 0) TL.nil))
  else PE.mk (Expr.nat 0) TL.nil

partial def parseScruts (ts : TL) : ELR :=
  match parseExpr ts with
  | PE.mk e r =>
    if isSym (tokOf r) "," then
      (match parseScruts (restOf r) with
      | ELR.mk more r2 => ELR.mk (EL.cons e more) r2)
    else ELR.mk (EL.cons e EL.nil) r

-- 巢狀 pattern 解析（v0.8.0）：_ / 變數 / 字面量 / 構造子（含參數）/ [a, b] / x :: xs
partial def startsPatAtom (t : Tok) : Bool :=
  match t with
  | Tok.id _ => true
  | Tok.num _ => true
  | Tok.sym s => strEq s "(" || strEq s "["
  | _ => false

partial def parseListPat (ts : TL) : PNR :=
  if isSym (tokOf ts) "]" then PNR.mk (P.pctor "List.nil" PL2.nil) (restOf ts)
  else
    (match parsePatN ts with
    | PNR.mk p r =>
      (if isSym (tokOf r) "," then
        (match parseListPat (restOf r) with
        | PNR.mk q rr => PNR.mk (P.pctor "List.cons" (PL2.cons p (PL2.cons q PL2.nil))) rr)
       else if isSym (tokOf r) "]" then PNR.mk (P.pctor "List.cons" (PL2.cons p (PL2.cons (P.pctor "List.nil" PL2.nil) PL2.nil))) (restOf r)
       else PNR.mk p TL.nil))

partial def parseAnonPat (ts : TL) (acc : PL2) : PNR :=
  if isSym (tokOf ts) "⟩" then PNR.mk (P.pctor "#anon" (revPL2 acc)) (restOf ts)
  else (match parsePatN ts with
    | PNR.mk p r => if isSym (tokOf r) "," then parseAnonPat (restOf r) (PL2.cons p acc)
      else if isSym (tokOf r) "⟩" then PNR.mk (P.pctor "#anon" (revPL2 (PL2.cons p acc))) (restOf r)
      else PNR.mk p TL.nil)

partial def parsePatAtomN (ts : TL) : PNR :=
  if isSym (tokOf ts) "(" then
    (match parsePatN (restOf ts) with
    | PNR.mk p r => if isSym (tokOf r) ")" then PNR.mk p (restOf r)
      else if isSym (tokOf r) "," then parsePatTuple p (parsePatN (restOf r))
      else PNR.mk p TL.nil)
  else if isSym (tokOf ts) "[" then parseListPat (restOf ts)
  else if isSym (tokOf ts) "⟨" then parseAnonPat (restOf ts) PL2.nil
  else if isNumTok (tokOf ts) then PNR.mk (P.plit (numText (tokOf ts))) (restOf ts)
  else if isStrTok (tokOf ts) then PNR.mk (P.plits (strTokText (tokOf ts))) (restOf ts)
  else if isIdTok (tokOf ts) && startsWith (idText (tokOf ts)) "#C:" then PNR.mk (P.plitc (strToNat (strSub (idText (tokOf ts)) 3 (strLen (idText (tokOf ts)))) 0 0)) (restOf ts)
  else if isIdTok (tokOf ts) then
    (let s := idText (tokOf ts);
     if strEq s "_" then PNR.mk P.pwild (restOf ts)
     else if strEq s "none" then PNR.mk (P.pctor "Option.none" PL2.nil) (restOf ts)
     else if strEq s "some" then PNR.mk (P.pctor "Option.some" PL2.nil) (restOf ts)
     else if strEq s "true" || strEq s "false" then PNR.mk (P.pctor ("Bool." ++ s) PL2.nil) (restOf ts)
     else if isLowerName s && isSym (tokOf (restOf ts)) "+" && isNumTok (tokOf (skipN ts 2)) then PNR.mk (P.pctor ("#suc:" ++ natToStr (numText (tokOf (skipN ts 2)))) (PL2.cons (P.pvar s) PL2.nil)) (skipN ts 3)
     else if isLowerName s || natEq (strByte s 0) 95 then PNR.mk (P.pvar s) (restOf ts)
     else PNR.mk (P.pctor (aliasName s) PL2.nil) (restOf ts))
  else PNR.mk P.pwild TL.nil

partial def parsePatTuple (p : P) (q : PNR) : PNR :=
  match q with
  | PNR.mk p2 r => if isSym (tokOf r) "," then (match parsePatTuple p2 (parsePatN (restOf r)) with
      | PNR.mk t r3 => PNR.mk (P.pctor "Prod.mk" (PL2.cons p (PL2.cons t PL2.nil))) r3)
    else if isSym (tokOf r) ")" then PNR.mk (P.pctor "Prod.mk" (PL2.cons p (PL2.cons p2 PL2.nil))) (restOf r)
    else PNR.mk p TL.nil

partial def parseCtorArgsN (c : String) (pre : PL2) (acc : PL2) (ts : TL) : PNR :=
  if startsPatAtom (tokOf ts) then
    (match parsePatAtomN ts with
    | PNR.mk p r => parseCtorArgsN c pre (PL2.cons p acc) r)
  else PNR.mk (P.pctor c (appendPL2 pre (revPL2 acc))) ts

partial def parseConsSugar (p : P) (ts : TL) : PNR :=
  if isSym (tokOf ts) "::" then
    (match parsePatN (restOf ts) with
    | PNR.mk q r => PNR.mk (P.pctor "List.cons" (PL2.cons p (PL2.cons q PL2.nil))) r)
  else PNR.mk p ts

partial def parsePatN (ts : TL) : PNR :=
  (match parsePatAtomN ts with
  | PNR.mk p r =>
    (match p with
    | P.pctor c args => (match parseCtorArgsN c args PL2.nil r with
      | PNR.mk p2 r2 => parseConsSugar p2 r2)
    | _ => parseConsSugar p r))

partial def parsePatNs (ts : TL) : PLLR :=
  (match parsePatN ts with
  | PNR.mk p r =>
    (if isSym (tokOf r) "," then
      (match parsePatNs (restOf r) with
      | PLLR.mk more r2 => PLLR.mk (PL2.cons p more) r2)
     else PLLR.mk (PL2.cons p PL2.nil) r))

partial def parseMRowsN (ts : TL) : NRLR := parseMRowsNC ts (posCol ts)

-- v2.11 與真 Lean 相同：分支要在第一個 | 的欄位以右，巢狀 match 不再吃掉外層的分支（以前會靜默算錯）
partial def parseMRowsNC (ts : TL) (c0 : Nat) : NRLR :=
  if isSym (tokOf ts) "|" && c0 <= posCol ts then
    (match parsePatNs (restOf ts) with
    | PLLR.mk ps r1 =>
      if isSym (tokOf r1) "=>" then
        (match parseExpr (restOf r1) with
        | PE.mk b r2 =>
          (match parseMRowsNC r2 c0 with
          | NRLR.mk rst r3 => NRLR.mk (NRL.cons (NR.mk ps b) rst) r3))
      else NRLR.mk NRL.nil TL.nil)
  else NRLR.mk NRL.nil ts

partial def parseMRowsS (ts : TL) : NRLR := parseMRowsSC ts (posCol ts)

-- v2.11 語句層級 match 的分支要在第一個 | 的欄位以右：巢狀 match 不會吃掉外層後面的分支
partial def parseMRowsSC (ts : TL) (c0 : Nat) : NRLR :=
  if isSym (tokOf ts) "|" && c0 <= posCol ts then
    (match parsePatNs (restOf ts) with
    | PLLR.mk ps r1 =>
      if isSym (tokOf r1) "=>" then
        (match parseBlock (restOf r1) (posCol (restOf r1)) with
        | StsR.mk b r2 =>
          (match parseMRowsSC r2 c0 with
          | NRLR.mk rst r3 => NRLR.mk (NRL.cons (NR.mk ps (Expr.dob b)) rst) r3))
      else NRLR.mk NRL.nil TL.nil)
  else NRLR.mk NRL.nil ts

end

-- ============ 5. 语法分析：声明 ============

partial def tyRepHead (names : SL) (t : Ty) (rest : TyL) : TyL :=
  match names with
  | SL.nil => rest
  | SL.cons _ r => TyL.cons t (tyRepHead r t rest)

-- v2.6 隱式參數 {α : Type}、{α β} 直接略過（型別變數由自動繫結處理）
partial def skipImplicit (ts : TL) (depth : Nat) : TL :=
  if isEof (tokOf ts) then ts
  else if isSym (tokOf ts) "{" then skipImplicit (restOf ts) (depth + 1)
  else if isSym (tokOf ts) "}" then (if natEq depth 0 then restOf ts else skipImplicit (restOf ts) (depth - 1))
  else skipImplicit (restOf ts) depth

mutual
partial def parseParams (ts : TL) : PBR :=
  if isSym (tokOf ts) "(" then parseBinderNames (restOf ts)
  else if isSym (tokOf ts) "{" then parseParams (skipImplicit (restOf ts) 0)
  else if isSym (tokOf ts) "[" then parseDictBinder (restOf ts)
  else PBR.mk SL.nil TyL.nil ts

partial def parseDictBinder (ts : TL) : PBR :=
  match parseParams (restOf (restOf (restOf ts))) with
  | PBR.mk ps2 ts2 rs2 => PBR.mk (SL.cons ("_dict_" ++ idText (tokOf ts) ++ "_" ++ idText (tokOf (restOf ts))) ps2)
    (TyL.cons (Ty.con ("#" ++ idText (tokOf ts)) (TyL.cons (Ty.gen (idText (tokOf (restOf ts)))) TyL.nil)) ts2) rs2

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

def consCL (cname : String) (n : Nat) (tys : TyL) (fns : SL) (c : CLR) : CLR :=
  match c with
  | CLR.mk cl clr => CLR.mk (CL.cons cname n tys fns cl) clr

-- v3.5 建構子簽名裡箭頭左側的參數沒有名稱（kernel 常數裡由 kFixNames 補成 a、a_1…）
partial def fnArgsNm (t : Ty) : SL :=
  match t with
  | Ty.fn _ b => SL.cons "" (fnArgsNm b)
  | _ => SL.nil

-- v2.6 建構子型別簽名 `| node : Tree α → α → Tree α → Tree α`：取箭頭左側為參數型別
partial def fnArgsTy (t : Ty) : TyL :=
  match t with
  | Ty.fn a b => TyL.cons a (fnArgsTy b)
  | _ => TyL.nil

partial def tylCount (ts : TyL) : Nat :=
  match ts with
  | TyL.nil => 0
  | TyL.cons _ r => 1 + tylCount r

partial def tylCat (a : TyL) (b : TyL) : TyL :=
  match a with
  | TyL.nil => b
  | TyL.cons h r => TyL.cons h (tylCat r b)

mutual
partial def parseCtors (ts : TL) : CLR :=
  if isSym (tokOf ts) "|" then parseCtorGroups (idText (tokOf (restOf ts))) (parseParams (skipN ts 2))
  else CLR.mk CL.nil ts

partial def parseCtorGroups (cname : String) (pb : PBR) : CLR :=
  match pb with
  | PBR.mk ps tys r => if isSym (tokOf r) ":" then parseCtorSig cname ps tys (parseTyArrow (restOf r)) else consCL cname (slLen ps) tys ps (parseCtors r)

partial def parseCtorSig (cname : String) (ps : SL) (tys : TyL) (p : TR) : CLR :=
  match p with
  | TR.mk t r => consCL cname (slLen ps + tylCount (fnArgsTy t)) (tylCat tys (fnArgsTy t)) (slAppend ps (fnArgsNm t)) (parseCtors r)
end

mutual
partial def parseFields (ts : TL) : PBR :=
  if isIdTok (tokOf ts) && !(isReserved (idText (tokOf ts))) && isSym (tokOf (restOf ts)) ":" then parseFieldsTy (idText (tokOf ts)) (parseTyArrow (skipN ts 2))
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

def parseInductiveDR (name : String) (params : SL) (c : CLR) : DR :=
  match c with
  | CLR.mk cl clr => DR.mk (Decl.inductiveD name params cl) (skipToTop clr)

-- v2.11 structure 欄位預設值 `f : T := e`：每個預設值產生常數 S.f._dflt，
-- 以 instD "#sdef"（結構＋預設值常數）交給 parseProgramDR 展開
structure SFR where
  sfn : SL
  sft : TyL
  sfd : DL
  sfr : TL
  deriving Inhabited

partial def dlCat (a : DL) (b : DL) : DL :=
  match a with
  | DL.nil => b
  | DL.cons d r => DL.cons d (dlCat r b)

partial def sfrAdd (nm : String) (t : Ty) (d : DL) (f : SFR) : SFR :=
  match f with
  | SFR.mk a b c r => SFR.mk (SL.cons nm a) (TyL.cons t b) (dlCat d c) r

mutual
partial def parseStFields (sn : String) (ts : TL) : SFR :=
  if isIdTok (tokOf ts) && !(isReserved (idText (tokOf ts))) && isSym (tokOf (restOf ts)) ":" then parseStFieldsTy sn (idText (tokOf ts)) (posCol ts) (parseTyArrow (skipN ts 2))
  else SFR.mk SL.nil TyL.nil DL.nil ts

partial def parseStFieldsTy (sn : String) (nm : String) (fc : Nat) (p : TR) : SFR :=
  match p with
  | TR.mk t r => if isSym (tokOf r) ":=" then (match splitGo (restOf r) fc TL.nil with
      | SplitT.mk pcs rmn => (match parseExpr pcs with
        | PE.mk de _ => sfrAdd nm t (DL.cons (Decl.funcD (sn ++ "." ++ nm ++ "._dflt") SL.nil TyL.nil t de) DL.nil) (parseStFields sn rmn)))
    else sfrAdd nm t DL.nil (parseStFields sn r)
end

def parseStructDR (name : String) (ps : SL) (f : SFR) : DR :=
  match f with
  | SFR.mk sl tys dfl rv => (match dfl with
    | DL.nil => DR.mk (Decl.structD name sl tys ps) (skipToTop rv)
    | _ => DR.mk (Decl.instD "#sdef" (Ty.con "?" TyL.nil) (DL.cons (Decl.structD name sl tys ps) dfl)) (skipToTop rv))

partial def skipTerBy (ts : TL) : TL :=
  if isKw (tokOf ts) "termination_by" || isKw (tokOf ts) "decreasing_by" then skipToTop (restOf ts)
  else ts

def parseDefFin (name : String) (ps : SL) (ptys : TyL) (ret : Ty) (p : PE) : DR :=
  match p with
  | PE.mk e r => DR.mk (Decl.funcD name ps ptys ret e) (skipTerBy r)

def parseDefBody (name : String) (ps : SL) (ptys : TyL) (ret : Ty) (ts : TL) : DR :=
  parseDefFin name ps ptys ret (parseExpr ts)

-- v2.6 方程式風格定義 `def f : A → B → C | p, q => e`：補上參數 _eq1.._eqk，本體為 match
partial def eqnCommas (ts : TL) (depth : Nat) (acc : Nat) : Nat :=
  if isEof (tokOf ts) then acc
  else if depth == 0 && isSym (tokOf ts) "=>" then acc
  else if isSym (tokOf ts) "(" || isSym (tokOf ts) "[" || isSym (tokOf ts) "⟨" || isSym (tokOf ts) "{" || isSym (tokOf ts) "#[" then eqnCommas (restOf ts) (depth + 1) acc
  else if isSym (tokOf ts) ")" || isSym (tokOf ts) "]" || isSym (tokOf ts) "⟩" || isSym (tokOf ts) "}" then eqnCommas (restOf ts) (depth - 1) acc
  else if depth == 0 && isSym (tokOf ts) "," then eqnCommas (restOf ts) depth (acc + 1)
  else eqnCommas (restOf ts) depth acc

partial def eqnVars (i : Nat) (k : Nat) : SL :=
  if k < i then SL.nil else SL.cons ("_eq" ++ natToStr i) (eqnVars (i + 1) k)

partial def eqnVarEs (xs : SL) : EL :=
  match xs with
  | SL.nil => EL.nil
  | SL.cons x r => EL.cons (Expr.var x) (eqnVarEs r)

partial def takeArrows (k : Nat) (t : Ty) : TyL :=
  if k == 0 then TyL.nil else (match t with
    | Ty.fn a b => TyL.cons a (takeArrows (k - 1) b)
    | _ => TyL.nil)

partial def dropArrows (k : Nat) (t : Ty) : Ty :=
  if k == 0 then t else (match t with
    | Ty.fn _ b => dropArrows (k - 1) b
    | _ => t)

def parseDefEqns (name : String) (ps : SL) (ptys : TyL) (t : Ty) (k : Nat) (r : TL) : DR :=
  match eqnVars 1 k with
  | vs => parseDefFin name (slAppend ps vs) (tylCat ptys (takeArrows k t)) (dropArrows k t) (parseMatchDone (eqnVarEs vs) (TL.cons (Tok.id "with") 0 r))

def parseDefRetTy (name : String) (ps : SL) (ptys : TyL) (p : TR) : DR :=
  match p with
  | TR.mk t r => if isSym (tokOf r) ":=" then parseDefBody name ps ptys t (restOf r)
    else if isSym (tokOf r) "|" then parseDefEqns name ps ptys t (eqnCommas (restOf r) 0 0 + 1) r
    else DR.mk Decl.errD TL.nil

def parseDefRet (name : String) (ps : SL) (ptys : TyL) (ts : TL) : DR :=
  if isSym (tokOf ts) ":=" then parseDefBody name ps ptys (Ty.con "?" TyL.nil) (restOf ts)
  else if isSym (tokOf ts) ":" then parseDefRetTy name ps ptys (parseTyArrow (restOf ts))
  else DR.mk Decl.errD TL.nil

def parseDefType (name : String) (pb : PBR) : DR :=
  match pb with
  | PBR.mk ps ptys ts => parseDefRet name ps ptys ts

def parseIndP (name : String) (pb : PBR) : DR :=
  match pb with
  | PBR.mk ps _ rv => if isKw (tokOf rv) "where" then parseInductiveDR name ps (parseCtors (restOf rv)) else DR.mk Decl.errD TL.nil

def parseInductive (ts : TL) : DR :=
  if isSym (tokOf (restOf ts)) "(" then parseIndP (idText (tokOf ts)) (parseParams (restOf ts))
  else if isKw (tokOf (restOf ts)) "where" then parseIndP (idText (tokOf ts)) (PBR.mk SL.nil TyL.nil (restOf ts))
  else DR.mk Decl.errD TL.nil

def parseStructP (name : String) (pb : PBR) : DR :=
  match pb with
  | PBR.mk ps _ rv => if isKw (tokOf rv) "where" then parseStructDR name ps (parseStFields name (restOf rv)) else DR.mk Decl.errD TL.nil

def parseStructure (ts : TL) : DR :=
  if isKw (tokOf (restOf ts)) "where" then parseStructDR (idText (tokOf ts)) SL.nil (parseStFields (idText (tokOf ts)) (skipN ts 2))
  else if isSym (tokOf (restOf ts)) "(" || isSym (tokOf (restOf ts)) "{" then parseStructP (idText (tokOf ts)) (parseParams (restOf ts))
  else DR.mk Decl.errD TL.nil

-- v2.10 使用者程式可用 `def main (args : List String)`；解析失敗時（lean0 自己的 CLI main）照舊停止
def mainOrStop (r : DR) : DR :=
  match r with
  | DR.mk d _ => (match d with
    | Decl.errD => DR.mk Decl.stopD eofTL
    | _ => r)

def parseDef (ts : TL) : DR :=
  if strEq (idText (tokOf ts)) "main" && isSym (tokOf (restOf ts)) "(" then mainOrStop (parseDefType "main" (parseParams (restOf ts)))
  else if isBuiltin (idText (tokOf ts)) then DR.mk Decl.skipD (skipToTop (restOf ts))
  else parseDefType (idText (tokOf ts)) (parseParams (restOf ts))

partial def skipAttr (ts : TL) : TL :=
  if isSym (tokOf ts) "]" then restOf ts
  else if isEof (tokOf ts) then ts
  else skipAttr (restOf ts)

def parseClassBody (name : String) (ps : SL) (fb : PBR) : DR :=
  match ps with
  | SL.cons p _ => (match fb with
    | PBR.mk ms mtys r => DR.mk (Decl.classD name p ms mtys) (skipToTop r))
  | SL.nil => DR.mk Decl.errD TL.nil

def parseClassP (name : String) (pb : PBR) : DR :=
  match pb with
  | PBR.mk ps _ rv => if isKw (tokOf rv) "where" then parseClassBody name ps (parseFields (restOf rv)) else DR.mk Decl.errD TL.nil

def parseClass (ts : TL) : DR := parseClassP (idText (tokOf ts)) (parseParams (restOf ts))

structure IMR where
  imd : DL
  imr : TL
  deriving Inhabited

mutual
partial def parseInstMethods (ts : TL) : IMR :=
  if isIdTok (tokOf ts) && !(isReserved (idText (tokOf ts))) then parseInstMethod (idText (tokOf ts)) (restOf ts)
  else IMR.mk DL.nil ts

partial def parseInstMethod (name : String) (ts : TL) : IMR :=
  match collectNames ts with
  | SR.mk ps rv => if isSym (tokOf rv) ":=" then parseInstBody name ps (parseExpr (restOf rv)) else IMR.mk DL.nil TL.nil

partial def parseInstBody (name : String) (ps : SL) (p : PE) : IMR :=
  match p with
  | PE.mk e r => (match parseInstMethods r with
    | IMR.mk rest rr => IMR.mk (DL.cons (Decl.funcD name ps (TyL.nil) (Ty.con "?" TyL.nil) e) rest) rr)
end

def parseInstDR (cn : String) (ity : Ty) (im : IMR) : DR :=
  match im with
  | IMR.mk ms rv => DR.mk (Decl.instD cn ity ms) (skipToTop rv)

-- v2.9 instance : C T := ⟨f, g⟩：依位置對應類別方法（展開時改名）
partial def instPosDL (xs : EL) (i : Nat) : DL :=
  match xs with
  | EL.nil => DL.nil
  | EL.cons e r => DL.cons (Decl.funcD ("#pos:" ++ natToStr i) SL.nil TyL.nil (Ty.con "?" TyL.nil) e) (instPosDL r (i + 1))

def parseInstanceDR (h : TR) : DR :=
  match h with
  | TR.mk ty r => (match ty with
    | Ty.con cn args => (match args with
      | TyL.cons ity _ => (if isKw (tokOf r) "where" then parseInstDR cn ity (parseInstMethods (restOf r))
          else if isSym (tokOf r) ":=" then (match parseExpr (restOf r) with
            | PE.mk e r2 => (match e with
              | Expr.call f xs => if strEq f "#anon" then DR.mk (Decl.instD cn ity (instPosDL xs 0)) (skipToTop r2) else DR.mk Decl.errD TL.nil
              | _ => DR.mk Decl.errD TL.nil))
          else DR.mk Decl.errD TL.nil)
      | TyL.nil => DR.mk Decl.errD TL.nil)
    | _ => DR.mk Decl.errD TL.nil)

def parseInstance (ts : TL) : DR :=
  if isSym (tokOf ts) ":" then parseInstanceDR (parseTyArrow (restOf ts))
  else DR.mk Decl.errD TL.nil

-- v2.7：@[extern "c_name"] FFI。宣告綁定到 C 函式（lean0 ABI：參數與回傳皆為 V）。
partial def isCIdGo (s : String) (i : Nat) : Bool :=
  if strLen s <= i then true
  else (let b := strByte s i; (isLower b || isUpper b || isDigit b || natEq b 95) && isCIdGo s (i + 1))

def isCIdent (s : String) : Bool := 0 < strLen s && !(isDigit (strByte s 0)) && isCIdGo s 0

partial def skipToTopAt (ts : TL) : TL :=
  if isTopKw (tokOf ts) || isSym (tokOf ts) "@" then ts else skipToTopAt (restOf ts)

def extBody (c : String) (ps : SL) : Expr := Expr.call ("#ext:" ++ c) (eqnVarEs ps)

def extWrap (c : String) (r : DR) : DR :=
  match r with
  | DR.mk d rest => (match d with
    | Decl.funcD n ps ptys ret _ => DR.mk (Decl.funcD n ps ptys ret (extBody c ps)) rest
    | _ => DR.mk Decl.errD TL.nil)

def extOpaqueTy (c : String) (name : String) (ps : SL) (ptys : TyL) (p : TR) : DR :=
  match p with
  | TR.mk t r => (let k := tylCount (fnArgsTy t);
     let vs := eqnVars 1 k;
     let aps := slAppend ps vs;
     DR.mk (Decl.funcD name aps (tylCat ptys (takeArrows k t)) (dropArrows k t) (extBody c aps)) (skipToTopAt r))

def extOpaque (c : String) (name : String) (pb : PBR) : DR :=
  match pb with
  | PBR.mk ps ptys r => if isSym (tokOf r) ":" then extOpaqueTy c name ps ptys (parseTyArrow (restOf r)) else DR.mk Decl.errD TL.nil

partial def parseExternDecl (c : String) (ts : TL) : DR :=
  if !(isCIdent c) then DR.mk Decl.errD TL.nil
  else if isKw (tokOf ts) "private" || isKw (tokOf ts) "protected" || isKw (tokOf ts) "noncomputable" || isKw (tokOf ts) "unsafe" then parseExternDecl c (restOf ts)
  else if isKw (tokOf ts) "opaque" then extOpaque c (idText (tokOf (restOf ts))) (parseParams (restOf (restOf ts)))
  else if isKw (tokOf ts) "def" then extWrap c (parseDef (restOf ts))
  else if isKw (tokOf ts) "partial" then extWrap c (parseDef (restOf (restOf ts)))
  else DR.mk Decl.errD TL.nil

def parseAttrDecl (ts : TL) : DR :=
  if isSym (tokOf ts) "[" && strEq (idText (tokOf (restOf ts))) "extern" then
    (match tokOf (skipN ts 2) with
    | Tok.str c => if isSym (tokOf (skipN ts 3)) "]" then parseExternDecl c (skipN ts 4) else DR.mk Decl.errD TL.nil
    | _ => DR.mk Decl.errD TL.nil)
  else DR.mk Decl.skipD (skipAttr ts)

def parseDecl (ts : TL) : DR :=
  if isKw (tokOf ts) "class" then parseClass (restOf ts)
  else if isKw (tokOf ts) "instance" then parseInstance (restOf ts)
  else if isKw (tokOf ts) "inductive" then parseInductive (restOf ts)
  else if isKw (tokOf ts) "structure" then parseStructure (restOf ts)
  else if isKw (tokOf ts) "partial" then parseDef (restOf (restOf ts))
  else if isKw (tokOf ts) "def" then parseDef (restOf ts)
  else if isKw (tokOf ts) "namespace" then DR.mk (Decl.localD ("#ns:" ++ idText (tokOf (restOf ts)))) (restOf (restOf ts))
  else if isKw (tokOf ts) "open" then DR.mk (Decl.localD ("#open:" ++ idText (tokOf (restOf ts)))) (skipToTop (restOf (restOf ts)))
  else if isKw (tokOf ts) "end" then
    (match tokOf (restOf ts) with
    | Tok.id nm => if isTopKw (Tok.id nm) then DR.mk (Decl.localD "#end") (restOf ts)
      else DR.mk (Decl.localD "#end") (restOf (restOf ts))
    | _ => DR.mk (Decl.localD "#end") (restOf ts))
  else if isKw (tokOf ts) "mutual" || isKw (tokOf ts) "section" then DR.mk Decl.skipD (skipToTop (restOf ts))
  else if isKw (tokOf ts) "import" || isKw (tokOf ts) "theorem" || isKw (tokOf ts) "lemma" || isKw (tokOf ts) "example" || isKw (tokOf ts) "abbrev" || isKw (tokOf ts) "opaque" || isKw (tokOf ts) "axiom" || isKw (tokOf ts) "constant" || isKw (tokOf ts) "variable" || isKw (tokOf ts) "universe" || isKw (tokOf ts) "set_option" || isKw (tokOf ts) "attribute" || isKw (tokOf ts) "export" || isKw (tokOf ts) "noncomputable" then DR.mk Decl.skipD (skipToTop (restOf ts))
  -- v3.6 unsafe 的宣告整個略過（子集不編譯 unsafe 程式碼；lean0.lean 用它給真 Lean 實作 baRead）
  else if isKw (tokOf ts) "unsafe" then DR.mk Decl.skipD (skipToTop (restOf (restOf ts)))
  else if isKw (tokOf ts) "private" || isKw (tokOf ts) "protected" then DR.mk Decl.skipD (restOf ts)
  else if isSym (tokOf ts) "@" then parseAttrDecl (restOf ts)
  else if isSym (tokOf ts) "#" then DR.mk Decl.skipD (skipToTop (restOf ts))
  else DR.mk Decl.errD TL.nil

partial def appendDL (a : DL) (b : DL) : DL :=
  match a with
  | DL.nil => b
  | DL.cons d r => DL.cons d (appendDL r b)

def parseWhereDef (ts : TL) : DR :=
  if isIdTok (tokOf ts) then parseDefType (idText (tokOf ts)) (parseParams (restOf ts))
  else DR.mk Decl.errD TL.nil

structure WDR where
  wdl : DL
  wdr : TL
  deriving Inhabited

partial def parseWhereBlock (ts : TL) : WDR :=
  if isIdTok (tokOf ts) && !(isReserved (idText (tokOf ts))) && 0 < posCol ts then
    (match parseWhereDef ts with
    | DR.mk d r => (match parseWhereBlock r with
      | WDR.mk rest rr => WDR.mk (DL.cons d rest) rr))
  else WDR.mk DL.nil ts

-- v2.6 structure 欄位投影函式 S.f（讓 Prod.fst 等可當值傳遞；參數名 _projself 標記，介面檔不輸出）
partial def projTys (ps : SL) : TyL :=
  match ps with
  | SL.nil => TyL.nil
  | SL.cons p r => TyL.cons (Ty.gen p) (projTys r)

partial def projDecls (sn : String) (st : Ty) (fs : SL) (tys : TyL) : DL :=
  match fs with
  | SL.nil => DL.nil
  | SL.cons f fr => (match tys with
    | TyL.cons t tr => DL.cons (Decl.funcD (sn ++ "." ++ f) (SL.cons "_projself" SL.nil) (TyL.cons st TyL.nil) t (Expr.var ("_projself." ++ f))) (projDecls sn st fr tr)
    | TyL.nil => DL.nil)

-- v3.6 def 標頭的隱式參數群組 {α β : Type}：記成 "α=0,β=0,"（Type → 0、Type u → t、Sort u → s、沒寫型別 → 空），
-- 放在 funcD 後面的 localD "#imp:…" 標記裡，匯出時決定 universe（{α : Type} 是 Type 0，其餘照真 Lean 的自動繫結）
partial def impNames (ts : TL) (acc : List String) : List String × TL :=
  if isEof (tokOf ts) || isSym (tokOf ts) ":" || isSym (tokOf ts) "}" then (acc, ts)
  else impNames (restOf ts) (acc ++ [idText (tokOf ts)])

partial def impSkipClose (ts : TL) : TL :=
  if isEof (tokOf ts) then ts else if isSym (tokOf ts) "}" then restOf ts else impSkipClose (restOf ts)

partial def impScan (ts : TL) (depth : Nat) (acc : String) : String :=
  if isEof (tokOf ts) then acc
  else if natEq depth 0 && (isSym (tokOf ts) ":=" || isSym (tokOf ts) "|" || isKw (tokOf ts) "where") then acc
  else if natEq depth 0 && isSym (tokOf ts) "{" then
    (match impNames (restOf ts) [] with
    | (ns, r) =>
      (let k := if isSym (tokOf r) ":" then
          (if isKw (tokOf (restOf r)) "Type" then (if isSym (tokOf (restOf (restOf r))) "}" then "0" else "t")
           else if isKw (tokOf (restOf r)) "Sort" then "s" else "")
         else "";
       impScan (impSkipClose r) 0 (ns.foldl (fun a n => a ++ n ++ "=" ++ k ++ ",") acc)))
  else if isSym (tokOf ts) "(" || isSym (tokOf ts) "[" then impScan (restOf ts) (depth + 1) acc
  else if isSym (tokOf ts) ")" || isSym (tokOf ts) "]" then impScan (restOf ts) (if natEq depth 0 then 0 else depth - 1) acc
  else impScan (restOf ts) depth acc

partial def impAttach (n : String) (m : String) (dl : DL) : DL :=
  match dl with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n2 _ _ _ _ => if strEq n n2 then DL.cons d (DL.cons (Decl.localD m) r) else DL.cons d (impAttach n m r)
    | _ => DL.cons d (impAttach n m r))

mutual
partial def parseProgram (ts : TL) : DL :=
  match ts with
  | TL.nil => DL.cons Decl.errD DL.nil
  | TL.cons t _ _ =>
    if isEof t then DL.nil
    else
      (match parseDecl ts with
      | DR.mk d r =>
        (match d with
        | Decl.errD => DL.cons (Decl.localD ("#err:" ++ natToStr (posLine ts))) DL.nil
        | Decl.funcD n _ _ _ _ => (let im := impScan ts 0 "";
            if strEq im "" then parseProgramDR (DR.mk d r) else impAttach n ("#imp:" ++ im) (parseProgramDR (DR.mk d r)))
        | _ => parseProgramDR (DR.mk d r)))

partial def parseProgramDR (p : DR) : DL :=
  match p with
  | DR.mk d r =>
    (match r with
    | TL.nil =>
      (match d with
      | Decl.skipD => DL.nil
      | _ => DL.cons (Decl.localD "#err:?") DL.nil)
    | _ =>
      (if isKw (tokOf r) "where" then
        (match parseWhereBlock (restOf r) with
        | WDR.mk wd r2 => appendDL wd (DL.cons d (parseProgram r2)))
       else (match d with
         | Decl.structD sn fs tys ps => DL.cons d (appendDL (projDecls sn (Ty.con sn (projTys ps)) fs tys) (parseProgram r))
         | Decl.instD c _ (DL.cons (Decl.structD sn fs tys ps) dfl) => if strEq c "#sdef"
             then DL.cons (Decl.structD sn fs tys ps) (appendDL (projDecls sn (Ty.con sn (projTys ps)) fs tys) (appendDL dfl (parseProgram r)))
             else DL.cons d (parseProgram r)
         | _ => DL.cons d (parseProgram r))))
end

-- v2.9 namespace／open 內未限定的建構子樣式（`| leaf =>`、`| node l x r, v =>`）：
-- 先收集 inductive 的建構子（記成 "T.c"），再把「樣式區域」（`|` 到 `=>` 之間）裡、
-- 屬於目前 namespace 或 open 的型別的建構子名稱改寫成 #dotc:c（由被比對值的型別解析）。
partial def cpHas (l : SL) (x : String) : Bool :=
  match l with
  | SL.nil => false
  | SL.cons h r => strEq h x || cpHas r x

partial def cpLast (s : String) (i : Nat) (best : Nat) : String :=
  if i < strLen s then cpLast s (i + 1) (if natEq (strByte s i) 46 then i + 1 else best) else strSub s best (strLen s)

partial def cpCollect (ts : TL) (cur : String) (acc : SL) : SL :=
  match ts with
  | TL.nil => acc
  | TL.cons t _ r =>
    if isKw t "inductive" then cpCollect (restOf r) (cpLast (idText (tokOf r)) 0 0) acc
    else if isTopKw t || isKw t "namespace" || isKw t "open" || isKw t "section" then cpCollect r "" acc
    else if isSym t "|" && !(strEq cur "") && isIdTok (tokOf r) then cpCollect (restOf r) cur (SL.cons (cur ++ "." ++ idText (tokOf r)) acc)
    else cpCollect r cur acc

-- 型別名在作用域內（目前 namespace 的任一層或 open 過）時，回傳該型別建構子 c 是否存在
partial def cpInScope (cs : SL) (scope : SL) (c : String) : Bool :=
  match scope with
  | SL.nil => false
  | SL.cons t r => cpHas cs (t ++ "." ++ c) || cpInScope cs r c

partial def cpIsPat (ts : TL) (depth : Nat) (n : Nat) : Bool :=
  match ts with
  | TL.nil => false
  | TL.cons t _ r =>
    if natEq n 0 || isTopKw t || isKw t "namespace" || isKw t "where" || isKw t "deriving" then false
    else if isSym t "=>" then natEq depth 0
    else if natEq depth 0 && (isSym t ":" || isSym t ":=") then false
    else if isSym t "(" || isSym t "[" || isSym t "⟨" then cpIsPat r (depth + 1) (n - 1)
    else if isSym t ")" || isSym t "]" || isSym t "⟩" then (if natEq depth 0 then false else cpIsPat r (depth - 1) (n - 1))
    else cpIsPat r depth (n - 1)

mutual
partial def cpRewrite (ts : TL) (cs : SL) (scope : SL) (acc : TL) : TL :=
  match ts with
  | TL.nil => revTL acc TL.nil
  | TL.cons t p r =>
    if isKw t "namespace" || isKw t "open" then
      (match r with
      | TL.cons t2 p2 r2 => if isIdTok t2 then cpRewrite r2 cs (SL.cons (cpLast (idText t2) 0 0) scope) (TL.cons t2 p2 (TL.cons t p acc))
        else cpRewrite r cs scope (TL.cons t p acc)
      | TL.nil => cpRewrite r cs scope (TL.cons t p acc))
    else if isSym t "|" && cpIsPat r 0 200 then cpPat r cs scope (TL.cons t p acc)
    else cpRewrite r cs scope (TL.cons t p acc)

partial def cpPat (ts : TL) (cs : SL) (scope : SL) (acc : TL) : TL :=
  match ts with
  | TL.nil => revTL acc TL.nil
  | TL.cons t p r =>
    if isSym t "=>" then cpRewrite r cs scope (TL.cons t p acc)
    else (match t with
      | Tok.id s => if isLowerName s && cpInScope cs scope s then cpPat r cs scope (TL.cons (Tok.id ("#dotc:" ++ s)) p acc)
        else cpPat r cs scope (TL.cons t p acc)
      | _ => cpPat r cs scope (TL.cons t p acc))
end

partial def ctorPats (ts : TL) : TL :=
  (let cs := cpCollect ts "" SL.nil;
   match cs with
   | SL.nil => ts
   | _ => cpRewrite ts cs SL.nil TL.nil)

-- v2.9 deriving BEq：記下宣告了 `deriving …, BEq` 的 structure／inductive，
-- 在型別宣告後面補一個以 Lean 原始碼產生的 T.beq（逐欄位 ==）
partial def drvIds (ts : TL) (acc : SL) : SL :=
  if isIdTok (tokOf ts) && !(isTopKw (tokOf ts)) then (if isSym (tokOf (restOf ts)) "," then drvIds (skipN ts 2) (SL.cons (idText (tokOf ts)) acc) else SL.cons (idText (tokOf ts)) acc)
  else acc

partial def drvScan (ts : TL) (cur : String) (acc : SL) : SL :=
  match ts with
  | TL.nil => acc
  | TL.cons t _ r => if isEof t then acc
    else if (isKw t "structure" || isKw t "inductive") && isIdTok (tokOf r) then drvScan (restOf r) (idText (tokOf r)) acc
    else if isKw t "deriving" && !(strEq cur "") then drvScan r "" (if cpHas (drvIds r SL.nil) "BEq" then SL.cons cur acc else acc)
    else if isTopKw t then drvScan r "" acc
    else drvScan r cur acc

partial def drvTyArgs (ps : SL) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p r => " " ++ p ++ drvTyArgs r

partial def drvInsts (ps : SL) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p r => " [BEq " ++ p ++ "]" ++ drvInsts r

partial def drvFlds (fs : SL) (first : Bool) : String :=
  match fs with
  | SL.nil => if first then "true" else ""
  | SL.cons f r => (if first then "" else " && ") ++ "a." ++ f ++ " == b." ++ f ++ drvFlds r false

partial def drvVars (pre : String) (i : Nat) (n : Nat) : String :=
  if i < n then " " ++ pre ++ natToStr i ++ drvVars pre (i + 1) n else ""

partial def drvEqs (i : Nat) (n : Nat) : String :=
  if i < n then (if natEq i 0 then "" else " && ") ++ "x" ++ natToStr i ++ " == y" ++ natToStr i ++ drvEqs (i + 1) n
  else if natEq n 0 then "true" else ""

partial def drvRows (tn : String) (cl : CL) : String :=
  match cl with
  | CL.nil => ""
  | CL.cons cn ar _ _ r => "  | " ++ tn ++ "." ++ cn ++ drvVars "x" 0 ar ++ ", " ++ tn ++ "." ++ cn ++ drvVars "y" 0 ar ++ " => " ++ drvEqs 0 ar ++ "\n" ++ drvRows tn r

partial def clLen (cl : CL) : Nat :=
  match cl with
  | CL.nil => 0
  | CL.cons _ _ _ _ r => 1 + clLen r

partial def drvSrc (d : Decl) : String :=
  match d with
  | Decl.structD sn fs _ ps => "partial def " ++ sn ++ ".beq" ++ drvInsts ps ++ " (a b : " ++ sn ++ drvTyArgs ps ++ ") : Bool := " ++ drvFlds fs true ++ "\n"
  | Decl.inductiveD tn ps cl => "partial def " ++ tn ++ ".beq" ++ drvInsts ps ++ " (a b : " ++ tn ++ drvTyArgs ps ++ ") : Bool :=\n  match a, b with\n" ++ drvRows tn cl
      ++ (if 1 < clLen cl then "  | _, _ => false\n" else "")
  | _ => ""

partial def drvAdd (ds : DL) (names : SL) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.structD sn _ _ _ => if cpHas names sn then DL.cons d (appendDL (parseProgram (lexFrom (drvSrc d) 0)) (drvAdd r names)) else DL.cons d (drvAdd r names)
    | Decl.inductiveD tn _ _ => if cpHas names tn then DL.cons d (appendDL (parseProgram (lexFrom (drvSrc d) 0)) (drvAdd r names)) else DL.cons d (drvAdd r names)
    | _ => DL.cons d (drvAdd r names))

-- v2.10 abbrev：右邊是型別（大寫開頭或括號）時當型別別名，在記號層級代換成 ( 右邊 )；
-- 其餘 abbrev（有參數或值）當 def
inductive AbL where
  | nil
  | cons (n : String) (rhs : TL) (r : AbL)
  deriving Inhabited

partial def tlHasAbbrev (ts : TL) : Bool :=
  match ts with
  | TL.nil => false
  | TL.cons t _ r => if isKw t "abbrev" then true else tlHasAbbrev r

partial def abTake (ts : TL) (acc : TL) : TL :=
  if isTopKw (tokOf ts) || isSym (tokOf ts) "@" then revTL acc TL.nil
  else (match ts with
    | TL.cons t p r => abTake r (TL.cons t p acc)
    | TL.nil => revTL acc TL.nil)

def abUpperStart (ts : TL) : Bool :=
  match tokOf ts with
  | Tok.id s => 0 < strLen s && 65 <= strByte s 0 && strByte s 0 <= 90
  | Tok.sym s => strEq s "("
  | _ => false

partial def abCollect (ts : TL) (acc : AbL) : AbL :=
  match ts with
  | TL.nil => acc
  | TL.cons t _ r => if isKw t "abbrev" && isIdTok (tokOf r) then (match restOf r with
      | r2 => if isSym (tokOf r2) ":=" && abUpperStart (restOf r2) then abCollect (restOf r2) (AbL.cons (idText (tokOf r)) (abTake (restOf r2) TL.nil) acc)
        else if isSym (tokOf r2) ":" && strEq (idText (tokOf (restOf r2))) "Type" && isSym (tokOf (skipN r2 2)) ":=" then abCollect (skipN r2 3) (AbL.cons (idText (tokOf r)) (abTake (skipN r2 3) TL.nil) acc)
        else abCollect r acc)
    else abCollect r acc

partial def abFind (n : String) (l : AbL) : TL :=
  match l with
  | AbL.nil => TL.nil
  | AbL.cons m rhs r => if strEq m n then rhs else abFind n r

mutual
partial def abPush (rhs : TL) (p : Nat) (l : AbL) (depth : Nat) (acc : TL) : TL :=
  match rhs with
  | TL.nil => acc
  | TL.cons t _ r => (match t with
    | Tok.id s => (match abFind s l with
      | TL.nil => abPush r p l depth (TL.cons t p acc)
      | rhs2 => if depth < 20 then abPush r p l depth (TL.cons (Tok.sym ")") p (abPush rhs2 p l (depth + 1) (TL.cons (Tok.sym "(") p acc)))
        else abPush r p l depth (TL.cons t p acc))
    | _ => abPush r p l depth (TL.cons t p acc))

partial def abRewrite (ts : TL) (l : AbL) (acc : TL) : TL :=
  match ts with
  | TL.nil => revTL acc TL.nil
  | TL.cons t p r => if isKw t "abbrev" && isIdTok (tokOf r) then (match abFind (idText (tokOf r)) l with
      | TL.nil => abRewrite r l (TL.cons (Tok.id "def") p acc)
      | _ => abRewrite (skipToTopAt (restOf r)) l acc)
    else (match t with
      | Tok.id s => (match abFind s l with
        | TL.nil => abRewrite r l (TL.cons t p acc)
        | rhs => abRewrite r l (TL.cons (Tok.sym ")") p (abPush rhs p l 0 (TL.cons (Tok.sym "(") p acc))))
      | _ => abRewrite r l (TL.cons t p acc))
end

partial def abbrevPass (ts : TL) : TL :=
  if tlHasAbbrev ts then abRewrite ts (abCollect ts AbL.nil) TL.nil else ts

-- v2.10 let rec：在記號層級把 `let rec go … := 本體` 提升成 `partial def 外層.go 外層參數… …`，
-- 放在下一個頂層宣告之前；外層與本體裡的 go 換成 (外層.go 外層的明確參數…)
inductive TLP where
  | mk (a : TL) (b : TL)
  deriving Inhabited

-- 兩個反向串列相接：a 在後（a 與結果都反向）
partial def lrCatTL (a : TL) (b : TL) : TL :=
  match a with
  | TL.nil => b
  | TL.cons t p r => TL.cons t p (lrCatTL r b)

inductive RpL where
  | nil
  | cons (n : String) (rhs : TL) (r : RpL)
  deriving Inhabited

partial def tlHasLetRec (ts : TL) : Bool :=
  match ts with
  | TL.nil => false
  | TL.cons t _ r => (isKw t "let" && isKw (tokOf r) "rec") || tlHasLetRec r

-- 外層 def 名稱之後到 : 或 := 或 | 之前的參數記號
partial def lrBinders (ts : TL) (depth : Nat) (acc : TL) : TL :=
  match ts with
  | TL.nil => revTL acc TL.nil
  | TL.cons t p r => if natEq depth 0 && (isSym t ":" || isSym t ":=" || isSym t "|" || isTopKw t) then revTL acc TL.nil
    else if isSym t "(" || isSym t "{" || isSym t "[" || isSym t "⦃" then lrBinders r (depth + 1) (TL.cons t p acc)
    else if isSym t ")" || isSym t "}" || isSym t "]" || isSym t "⦄" then lrBinders r (depth - 1) (TL.cons t p acc)
    else lrBinders r depth (TL.cons t p acc)

partial def lrSkipGrp (ts : TL) (depth : Nat) : TL :=
  match ts with
  | TL.nil => TL.nil
  | TL.cons t _ r => if isSym t "(" || isSym t "{" || isSym t "[" || isSym t "⦃" then lrSkipGrp r (depth + 1)
    else if isSym t ")" || isSym t "}" || isSym t "]" || isSym t "⦄" then (if natEq depth 0 then r else lrSkipGrp r (depth - 1))
    else lrSkipGrp r depth

partial def revSL (l : SL) (acc : SL) : SL :=
  match l with
  | SL.nil => acc
  | SL.cons h t => revSL t (SL.cons h acc)

-- 明確參數 ( x y : T ) 的名稱
partial def lrNames (ts : TL) (inGrp : Bool) (acc : SL) : SL :=
  match ts with
  | TL.nil => revSL acc SL.nil
  | TL.cons t _ r => if isSym t "(" then lrNames r true acc
    else if isSym t ":" then lrNames (lrSkipGrp r 0) false acc
    else if inGrp && isIdTok t then lrNames r true (SL.cons (idText t) acc)
    else if isSym t "{" || isSym t "[" || isSym t "⦃" then lrNames (lrSkipGrp r 0) false acc
    else lrNames r inGrp acc

partial def rpFind (n : String) (l : RpL) : TL :=
  match l with
  | RpL.nil => TL.nil
  | RpL.cons m rhs r => if strEq m n then rhs else rpFind n r

partial def lrPushAt (rhs : TL) (p : Nat) (acc : TL) : TL :=
  match rhs with
  | TL.nil => acc
  | TL.cons t _ r => lrPushAt r p (TL.cons t p acc)

-- 代換 tokens 裡的區域遞迴函式名稱（結果反向接到 acc）
partial def lrSubst (ts : TL) (l : RpL) (acc : TL) : TL :=
  match ts with
  | TL.nil => acc
  | TL.cons t p r => (match t with
    | Tok.id x => (match rpFind x l with
      | TL.nil => lrSubst r l (TL.cons t p acc)
      | rhs => lrSubst r l (lrPushAt rhs p acc))
    | _ => lrSubst r l (TL.cons t p acc))

-- let rec 的定義記號：直到下一行縮排 ≤ let 的欄位
partial def lrTake (ts : TL) (ln : Nat) (c : Nat) (acc : TL) : TLP :=
  match ts with
  | TL.nil => TLP.mk (revTL acc TL.nil) TL.nil
  | TL.cons t _ _ => if isTopKw t || (ln < posLine ts && posCol ts <= c) then TLP.mk (revTL acc TL.nil) ts
    else (match ts with
      | TL.cons t2 p2 r2 => lrTake r2 ln c (TL.cons t2 p2 acc)
      | TL.nil => TLP.mk (revTL acc TL.nil) TL.nil)

partial def lrCallToks (outer : String) (nm : String) (ps : SL) (acc : TL) : TL :=
  match ps with
  | SL.nil => revTL (TL.cons (Tok.sym ")") 0 acc) TL.nil
  | SL.cons x r => lrCallToks outer nm r (TL.cons (Tok.id x) 0 acc)

partial def lrGo (ts : TL) (outer : String) (bnd : TL) (ps : SL) (pend : TL) (rp : RpL) (acc : TL) : TL :=
  match ts with
  | TL.nil => revTL (lrCatTL pend acc) TL.nil
  | TL.cons t p r =>
    if isTopKw t then (match lrCatTL pend acc with
      | acc2 => if isKw t "def" && isIdTok (tokOf r) then (match lrBinders (restOf r) 0 TL.nil with
          | b => lrGo r (idText (tokOf r)) b (lrNames b false SL.nil) TL.nil RpL.nil (TL.cons t p acc2))
        else lrGo r outer bnd ps TL.nil RpL.nil (TL.cons t p acc2))
    else if isKw t "let" && isKw (tokOf r) "rec" && isIdTok (tokOf (restOf r)) && !(strEq outer "") then
      (match idText (tokOf (restOf r)) with
      | nm => (match RpL.cons nm (TL.cons (Tok.sym "(") 0 (TL.cons (Tok.id (outer ++ "." ++ nm)) 0 (lrCallToks outer nm ps TL.nil))) rp with
        | rp2 => (match lrTake (restOf (restOf r)) (posLine ts) (posCol ts) TL.nil with
          | TLP.mk dtoks rest => (match posLine ts * 1048576 with
            | hp => (match lrPushAt bnd hp (TL.cons (Tok.id (outer ++ "." ++ nm)) hp (TL.cons (Tok.id "def") hp (TL.cons (Tok.id "partial") hp TL.nil))) with
              | hdr0 => lrGo rest outer bnd ps (lrCatTL (lrSubst dtoks rp2 hdr0) pend) rp2 acc)))))
    else (match t with
      | Tok.id x => (match rpFind x rp with
        | TL.nil => lrGo r outer bnd ps pend rp (TL.cons t p acc)
        | rhs => lrGo r outer bnd ps pend rp (lrPushAt rhs p acc))
      | _ => lrGo r outer bnd ps pend rp (TL.cons t p acc))

partial def letRecPass (ts : TL) : TL :=
  if tlHasLetRec ts then lrGo ts "" TL.nil SL.nil TL.nil RpL.nil TL.nil else ts

-- v2.10 lean0 自己的原始碼（有 compile）裡的 CLI main 只給真 Lean 用，自編譯時丟掉
partial def hasCompileFn (ds : DL) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => strEq n "compile" || hasCompileFn r
    | _ => hasCompileFn r)

partial def dropCliMain (ds : DL) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps _ _ _ => (match ps with
      | SL.cons _ _ => if strEq n "main" then dropCliMain r else DL.cons d (dropCliMain r)
      | SL.nil => DL.cons d (dropCliMain r))
    | _ => DL.cons d (dropCliMain r))

def cliFix (ds : DL) : DL := if hasCompileFn ds then dropCliMain ds else ds

def parseSrc (ts0 : TL) : DL := (let ts := letRecPass (abbrevPass ts0);
  cliFix (match drvScan ts "" SL.nil with
  | SL.nil => parseProgram (ctorPats ts)
  | names => drvAdd (parseProgram (ctorPats ts)) names))

-- ============ 6. 代码生成：查找与字符串工具 ============
-- 查找函数返回 "下标+1"，0 表示未找到。

partial def clTag (tn : String) (cl : CL) (name : String) (i : Nat) : Nat :=
  match cl with
  | CL.nil => 0
  | CL.cons cn _ _ _ rest => if strEq (tn ++ "." ++ cn) name then i + 1 else clTag tn rest name (i + 1)

def declCtorTag (d : Decl) (name : String) : Nat :=
  match d with
  | Decl.inductiveD tn _ cl => clTag tn cl name 0
  | Decl.structD sn _ _ _ => if strEq name (sn ++ ".mk") then 1 else 0
  | _ => 0

partial def strHash (s : String) (i : Nat) (h : Nat) : Nat :=
  if i < strLen s then strHash s (i + 1) ((h * 31 + strByte s i) % 1048573) else h

def hsSize : Nat := 4096

def hsKey (s : String) : Nat := strHash s 0 7 % hsSize

partial def ctorTag (ds : DL) (name : String) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons d rest => (match d with
    | Decl.idxD bk => ctorTag (bk[hsKey name]!) name
    | _ => if natEq (declCtorTag d name) 0 then ctorTag rest name else declCtorTag d name)

def declFnArity (d : Decl) (name : String) : Nat :=
  match d with
  | Decl.funcD n ps _ _ _ => if strEq n name then slLen ps + 1 else 0
  | _ => 0

partial def fnArity (ds : DL) (name : String) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons d rest => (match d with
    | Decl.idxD bk => fnArity (bk[hsKey name]!) name
    | _ => if natEq (declFnArity d name) 0 then fnArity rest name else declFnArity d name)

partial def slIndex (l : SL) (f : String) (i : Nat) : Nat :=
  match l with
  | SL.nil => 0
  | SL.cons h rest => if strEq h f then i + 1 else slIndex rest f (i + 1)

def declFieldIdx (d : Decl) (f : String) : Nat :=
  match d with
  | Decl.structD _ sl _ _ => slIndex sl f 0
  | _ => 0

partial def fieldIdx (ds : DL) (f : String) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons d rest => (match d with
    | Decl.idxD bk => fieldIdx (bk[hsKey f]!) f
    | _ => if natEq (declFieldIdx d f) 0 then fieldIdx rest f else declFieldIdx d f)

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

def hexDigit (b : Nat) : String :=
  if b < 10 then byteStr (48 + b) else byteStr (87 + b)

partial def hex2 (b : Nat) : String := hexDigit (b / 16) ++ hexDigit (b % 16)

-- 逐位元組改寫：ASCII 保持原樣，點換成底線，非 ASCII 位元組編成 _xHH。
-- 這樣不需要對多位元組字元做切片，也能避免 Unicode 名稱互相碰撞。
partial def mangleFrom (s : String) (i : Nat) : String :=
  if i < strLen s then
    (if natEq (strByte s i) 46 then "_"
     else if isSafeC (strByte s i) then strSub s i (i + 1)
     else "_x" ++ hex2 (strByte s i))
    ++ mangleFrom s (i + 1)
  else ""

def mangle (s : String) : String := mangleFrom s 0

def cvar (x : String) : String := "v_" ++ mangle x

partial def projChain (ds : DL) (cur : String) (fs : SL) : String :=
  match fs with
  | SL.nil => cur
  | SL.cons f rest =>
    if startsWith f "#" then projChain ds ("(((Node*)(" ++ cur ++ "))->f[" ++ natToStr (strToNat (strSub f 1 (strLen f)) 0 0 - 1) ++ "])") rest
    else if natEq (fieldIdx ds f) 0 then "__undefined_field_" ++ mangle f
    else projChain ds ("(((Node*)(" ++ cur ++ "))->f[" ++ natToStr (fieldIdx ds f - 1) ++ "])") rest

def genProj (ds : DL) (x : String) : String :=
  match splitDot x 0 0 with
  | SL.cons h t => projChain ds (cvar h) t
  | SL.nil => cvar x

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
  | SL.cons p rest => ", V " ++ cvar p ++ paramsRest rest

def paramsDecl (ps : SL) : String :=
  match ps with
  | SL.nil => "void"
  | SL.cons p rest => "V " ++ cvar p ++ paramsRest rest

partial def bindVars (d : Nat) (vs : SL) (i : Nat) : String :=
  match vs with
  | SL.nil => ""
  | SL.cons v rest =>
    (if strEq v "_" then "" else "V " ++ cvar v ++ " = ((Node*)_s" ++ natToStr d ++ ")->f[" ++ natToStr i ++ "]; ") ++ bindVars d rest (i + 1)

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

-- v3.2 閉包只捕捉本體真的用到的變數（過去捕捉整個作用域，會讓不相干的值多一個參照、失去原地更新）
-- d.dn、xs.length 這類點號名稱的開頭（區域變數 d、xs）也算被引用
def lfvHead (x : String) : String :=
  match x.splitOn "." with
  | h :: _ => h
  | [] => x

mutual
partial def lfvE (e : Expr) (acc : SL) : SL :=
  match e with
  | Expr.var x => SL.cons x (SL.cons (lfvHead x) acc)
  | Expr.call f xs => lfvL xs (SL.cons f (SL.cons (lfvHead f) acc))
  | Expr.bin _ a b => lfvE a (lfvE b acc)
  | Expr.bnot a => lfvE a acc
  | Expr.ifE c t f => lfvE c (lfvE t (lfvE f acc))
  | Expr.mat sc arms => lfvE sc (lfvA arms acc)
  | Expr.letE _ v b => lfvE v (lfvE b acc)
  | Expr.lam _ b => lfvE b acc
  | Expr.clo _ _ caps => lfvL caps acc
  | Expr.dob _ => SL.cons "#all" acc
  | _ => acc

partial def lfvL (xs : EL) (acc : SL) : SL :=
  match xs with
  | EL.nil => acc
  | EL.cons h r => lfvE h (lfvL r acc)

partial def lfvA (arms : AL) (acc : SL) : SL :=
  match arms with
  | AL.nil => acc
  | AL.cons _ _ b r => lfvE b (lfvA r acc)
end

partial def capsKeep (caps : SL) (refs : SL) : SL :=
  match caps with
  | SL.nil => SL.nil
  | SL.cons v r => if slHas refs v then SL.cons v (capsKeep r refs) else capsKeep r refs

def capsUsed (sc : SL) (ps : SL) (body : Expr) : SL :=
  (let refs := lfvE body SL.nil;
   if slHas refs "#all" then capsOf sc ps else capsKeep (capsOf sc ps) refs)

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
    | Decl.idxD _ => false
    | _ => isLocalIn r x)

def lamName (pre : String) (n : Nat) : String := pre ++ "_lam" ++ natToStr n

partial def cloArgsFrom (k : Nat) (ncap : Nat) (np : Nat) : String :=
  if k < ncap + np then (if natEq k 0 then "" else ", ") ++ (if k < ncap then "((Node*)self)->f[" ++ natToStr (2 + k) ++ "]" else "a[" ++ natToStr (k - ncap) ++ "]") ++ cloArgsFrom (k + 1) ncap np
  else ""

def hsHas (hs : Array SL) (s : String) : Bool := slHas (hs[hsKey s]!) s

def hsAdd (hs : Array SL) (s : String) : Array SL :=
  if hsHas hs s then hs else hs.set! (hsKey s) (SL.cons s (hs[hsKey s]!))

-- v2.8：字串清單轉雜湊集合（名稱解析用）
partial def slToHs (l : SL) (hs : Array SL) : Array SL :=
  match l with
  | SL.nil => hs
  | SL.cons x r => slToHs r (hsAdd hs x)

-- v2.5 名稱 → 宣告（雜湊分桶）；提升階段用來把當成值的全域函式做 η 展開
partial def fnBuckets (ds : DL) (fb : Array DL) : Array DL :=
  match ds with
  | DL.nil => fb
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => fnBuckets r (fb.set! (hsKey n) (DL.cons d (fb[hsKey n]!)))
    | _ => fnBuckets r fb)

-- v2.8 全域宣告索引：Decl.idxD 放在宣告清單最前面，後面仍保留完整清單。
-- 熱門查詢（globalTy／ctorTag／fnArity／fieldIdx／methodClassOf…）遇到它就改查雜湊桶並停止線性掃描；
-- 其他走訪函式照常略過它。桶內宣告維持原清單順序（取第一個符合的語意不變）。
partial def clKeys (tn : String) (cl : CL) : SL :=
  match cl with
  | CL.nil => SL.nil
  | CL.cons cn _ _ _ rest => SL.cons (tn ++ "." ++ cn) (clKeys tn rest)

def declKeys (d : Decl) : SL :=
  match d with
  | Decl.funcD n _ _ _ _ => SL.cons n SL.nil
  | Decl.inductiveD tn _ cl => SL.cons tn (clKeys tn cl)
  | Decl.structD sn fl _ _ => SL.cons sn (SL.cons (sn ++ ".mk") fl)
  | Decl.classD cn _ ms _ => SL.cons cn ms
  | _ => SL.nil

partial def bkAddKeys (bk : Array DL) (d : Decl) (ks : SL) : Array DL :=
  match ks with
  | SL.nil => bk
  | SL.cons k r => bkAddKeys (bk.set! (hsKey k) (DL.cons d (bk[hsKey k]!))) d r

partial def revDL (ds : DL) (acc : DL) : DL :=
  match ds with
  | DL.nil => acc
  | DL.cons d r => revDL r (DL.cons d acc)

partial def bkBuild (rds : DL) (bk : Array DL) : Array DL :=
  match rds with
  | DL.nil => bk
  | DL.cons d r => bkBuild r (bkAddKeys bk d (declKeys d))

def withIdx (ds : DL) : DL := DL.cons (Decl.idxD (bkBuild (revDL ds DL.nil) (Array.replicate hsSize DL.nil))) ds

-- 全域函式的參數個數（找不到或沒有參數則為 0）
def etaN (ft : Array DL) (x : String) : Nat :=
  match fnArity (ft[hsKey x]!) x with
  | k => if k < 2 then 0 else k - 1

partial def etaVars (n : Nat) (i : Nat) (k : Nat) : SL :=
  if i < k then SL.cons ("_eta" ++ natToStr n ++ "_" ++ natToStr i) (etaVars n (i + 1) k) else SL.nil

partial def varsEL (vs : SL) : EL :=
  match vs with
  | SL.nil => EL.nil
  | SL.cons v r => EL.cons (Expr.var v) (varsEL r)

partial def appendELx (a : EL) (b : EL) : EL :=
  match a with
  | EL.nil => b
  | EL.cons h r => EL.cons h (appendELx r b)

def etaLam (f : String) (xs : EL) (k : Nat) (n : Nat) : Expr :=
  match etaVars n 0 k with
  | vs => Expr.lam vs (Expr.call f (appendELx xs (varsEL vs)))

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
partial def liftE (ft : Array DL) (sc : SL) (pre : String) (n : Nat) (e : Expr) : LR :=
  match e with
  | Expr.var x => if slHas sc x then LR.mk e n DL.nil
    else (match etaN ft x with
      | k => if natEq k 0 then LR.mk e n DL.nil else liftE ft sc pre n (etaLam x EL.nil k n))
  | Expr.call f xs => if !(slHas sc f) && elLen xs < etaN ft f && !(elNil xs) then liftE ft sc pre n (etaLam f xs (etaN ft f - elLen xs) n) else (match liftEL ft sc pre n xs with | LRL.mk xs2 n2 x2 => LR.mk (Expr.call f xs2) n2 x2)
  | Expr.bin op a b => (match liftE ft sc pre n a with | LR.mk ea n1 x1 => (match liftE ft sc pre n1 b with | LR.mk eb n2 x2 => LR.mk (Expr.bin op ea eb) n2 (appendDL x1 x2)))
  | Expr.bnot a => (match liftE ft sc pre n a with | LR.mk ea n1 x1 => LR.mk (Expr.bnot ea) n1 x1)
  | Expr.ifE c t f => (match liftE ft sc pre n c with | LR.mk ec n1 x1 => (match liftE ft sc pre n1 t with | LR.mk et n2 x2 => (match liftE ft sc pre n2 f with | LR.mk ef n3 x3 => LR.mk (Expr.ifE ec et ef) n3 (appendDL x1 (appendDL x2 x3)))))
  | Expr.mat s arms => (match liftE ft sc pre n s with | LR.mk es n1 x1 => (match liftAL ft sc pre n1 arms with | LRA.mk as2 n2 x2 => LR.mk (Expr.mat es as2) n2 (appendDL x1 x2)))
  | Expr.letE x v b => (match liftE ft sc pre n v with | LR.mk ev n1 x1 => (match liftE ft (SL.cons x sc) pre n1 b with | LR.mk eb n2 x2 => LR.mk (Expr.letE x ev eb) n2 (appendDL x1 x2)))
  | Expr.lam ps b => (match liftE ft (slAddVars ps sc) pre (n + 1) b with | LR.mk eb n2 x2 => (let cs := capsUsed sc ps eb; LR.mk (Expr.clo (lamName pre n) (slLen ps) (capsExprs cs)) n2 (appendDL x2 (DL.cons (Decl.lamD (lamName pre n) cs ps eb) DL.nil))))
  | _ => LR.mk e n DL.nil

partial def liftEL (ft : Array DL) (sc : SL) (pre : String) (n : Nat) (xs : EL) : LRL :=
  match xs with
  | EL.nil => LRL.mk EL.nil n DL.nil
  | EL.cons e r => (match liftE ft sc pre n e with | LR.mk e2 n1 x1 => (match liftEL ft sc pre n1 r with | LRL.mk r2 n2 x2 => LRL.mk (EL.cons e2 r2) n2 (appendDL x1 x2)))

partial def liftAL (ft : Array DL) (sc : SL) (pre : String) (n : Nat) (arms : AL) : LRA :=
  match arms with
  | AL.nil => LRA.mk AL.nil n DL.nil
  | AL.cons cn vs body rest => (match liftE ft (slAddVars vs sc) pre n body with | LR.mk b2 n1 x1 => (match liftAL ft sc pre n1 rest with | LRA.mk r2 n2 x2 => LRA.mk (AL.cons cn vs b2 r2) n2 (appendDL x1 x2)))
end

partial def liftDecls (ft : Array DL) (cur : DL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD nm ps ptys ret body => (match liftE ft ps nm 0 body with | LR.mk b2 _ x1 => DL.cons (Decl.funcD nm ps ptys ret b2) (appendDL x1 (liftDecls ft r)))
    | _ => DL.cons d (liftDecls ft r))

def liftProg (ds : DL) : DL := liftDecls (fnBuckets ds (Array.replicate hsSize DL.nil)) ds

-- v2.7：分檔編譯時，外部模組（介面）的函式當值使用也要 η 展開成閉包
def liftProgM (ext cur : DL) : DL := liftDecls (fnBuckets (appendDL ext cur) (Array.replicate hsSize DL.nil)) cur

-- ============ 6c. 类型检查（统一化 + HM 风格推导）============
-- 统一变量 mv 的解存放在替换表 SubL 中（函数式，无可变状态）。
-- 第一个错误记在 TSt.terr 中（空串表示没有错误），之后的步骤不再覆盖它。
-- 约定：Char 当作 Nat；未标注返回类型的定义，返回类型为 ?（可与任何类型统一）。

-- v2.2：替換表由關聯串列改為以 id 二進位為鍵的持久 trie（查找/插入 O(log n)）。
-- 鍵 k：0 為本節點；奇數走左子樹 (k-1)/2；正偶數走右子樹 (k-2)/2。
inductive SubL where
  | nil
  | node (has : Bool) (t : Ty) (l : SubL) (r : SubL)
  deriving Inhabited

inductive TEnv where
  | nil
  | cons (x : String) (t : Ty) (r : TEnv)
  deriving Inhabited

inductive CsL where
  | nil
  | cons (meth : String) (cv : Ty) (r : CsL)
  deriving Inhabited

structure TSt where
  tsub : SubL
  tnx : Nat
  terr : String
  tcs : CsL
  deriving Inhabited

structure TyS where
  tyt : Ty
  tys : TSt
  deriving Inhabited

structure UR where
  ur : SubL
  uok : Bool
  deriving Inhabited

structure GM where
  gm : TEnv
  gs : TSt
  deriving Inhabited

structure PBind where
  pe : TEnv
  pt : Ty
  pst : TSt
  deriving Inhabited

structure LamB where
  lenv : TEnv
  ltys : TyL
  lst : TSt
  deriving Inhabited

def tNat : Ty := Ty.con "Nat" TyL.nil
def tBool : Ty := Ty.con "Bool" TyL.nil
def tStr : Ty := Ty.con "String" TyL.nil
def tFloat : Ty := Ty.con "Float" TyL.nil
def tInt : Ty := Ty.con "Int" TyL.nil
def tChar : Ty := Ty.con "Char" TyL.nil
def tBA : Ty := Ty.con "ByteArray" TyL.nil
def tU8 : Ty := Ty.con "UInt8" TyL.nil

-- (e : Int) 的標註：允許 Nat 自動轉型
partial def ascInt (xs : EL) : Bool :=
  match xs with
  | EL.cons _ (EL.cons te EL.nil) => (match tyOfE te with
    | Ty.con n TyL.nil => strEq n "Int"
    | _ => false)
  | _ => false
def anyTy : Ty := Ty.con "?" TyL.nil

partial def tyArity (t : Ty) : Nat :=
  match t with
  | Ty.fn _ b => 1 + tyArity b
  | _ => 0

partial def isAny (t : Ty) : Bool :=
  match t with
  | Ty.con n _ => strEq n "?"
  | _ => false

def isCmp (op : String) : Bool := strEq op "<" || strEq op ">" || strEq op "<=" || strEq op ">="

-- v2.6 Nat→Int 自動轉型的二元運算（一邊 Int、一邊 Nat 時 Nat 那邊包 Int.ofNat）
def coeOp (op : String) : Bool := isCmp op || strEq op "+" || strEq op "-" || strEq op "*" || strEq op "/" || strEq op "%" || strEq op "==" || strEq op "!="

partial def freshTy (st : TSt) : TyS :=
  match st with
  | TSt.mk s n e c => TyS.mk (Ty.mv n) (TSt.mk s (n + 1) e c)

partial def errSt (st : TSt) (msg : String) : TSt :=
  match st with
  | TSt.mk s n e c => if strEq e "" then TSt.mk s n msg c else st

partial def fnChain (xs : TyL) (ret : Ty) : Ty :=
  match xs with
  | TyL.nil => ret
  | TyL.cons h r => Ty.fn h (fnChain r ret)

mutual
partial def showTy (t : Ty) : String :=
  match t with
  | Ty.con n args => (match args with
    | TyL.nil => n
    | TyL.cons _ _ => "(" ++ n ++ showArgs args ++ ")")
  | Ty.fn a b => "(" ++ showTy a ++ " -> " ++ showTy b ++ ")"
  | Ty.gen g => "'" ++ g
  | Ty.mv k => "?" ++ natToStr k

partial def showArgs (l : TyL) : String :=
  match l with
  | TyL.nil => ""
  | TyL.cons h r => " " ++ showTy h ++ showArgs r
end

-- 替换表
partial def subGetK (s : SubL) (k : Nat) (id : Nat) : Ty :=
  match s with
  | SubL.nil => Ty.mv id
  | SubL.node has t l r =>
    if natEq k 0 then (if has then t else Ty.mv id)
    else if natEq (k % 2) 1 then subGetK l ((k - 1) / 2) id
    else subGetK r ((k - 2) / 2) id

def subGet (s : SubL) (id : Nat) : Ty := subGetK s id id

partial def subPut (s : SubL) (k : Nat) (v : Ty) : SubL :=
  match s with
  | SubL.nil =>
    if natEq k 0 then SubL.node true v SubL.nil SubL.nil
    else if natEq (k % 2) 1 then SubL.node false v (subPut SubL.nil ((k - 1) / 2) v) SubL.nil
    else SubL.node false v SubL.nil (subPut SubL.nil ((k - 2) / 2) v)
  | SubL.node has t l r =>
    if natEq k 0 then SubL.node true v l r
    else if natEq (k % 2) 1 then SubL.node has t (subPut l ((k - 1) / 2) v) r
    else SubL.node has t l (subPut r ((k - 2) / 2) v)

partial def resolveHead (s : SubL) (t : Ty) : Ty :=
  match t with
  | Ty.mv id => (match subGet s id with
    | Ty.mv j => if natEq j id then t else resolveHead s (Ty.mv j)
    | r => resolveHead s r)
  | _ => t

mutual
partial def resolveDeep (s : SubL) (t : Ty) : Ty :=
  match resolveHead s t with
  | Ty.con n args => Ty.con n (resolveArgs s args)
  | Ty.fn a b => Ty.fn (resolveDeep s a) (resolveDeep s b)
  | r => r

partial def resolveArgs (s : SubL) (xs : TyL) : TyL :=
  match xs with
  | TyL.nil => TyL.nil
  | TyL.cons h r => TyL.cons (resolveDeep s h) (resolveArgs s r)
end

mutual
partial def occursIn (s : SubL) (id : Nat) (t : Ty) : Bool :=
  match resolveHead s t with
  | Ty.mv j => natEq j id
  | Ty.con _ args => occursArgs s id args
  | Ty.fn a b => occursIn s id a || occursIn s id b
  | Ty.gen _ => false

partial def occursArgs (s : SubL) (id : Nat) (xs : TyL) : Bool :=
  match xs with
  | TyL.nil => false
  | TyL.cons h r => occursIn s id h || occursArgs s id r
end

-- 统一化
mutual
partial def unifyR (s : SubL) (a : Ty) (b : Ty) : UR :=
  match resolveHead s a with
  | Ty.mv i => unifyVar s i (resolveHead s b)
  | a1 => unifyNonVar s a1 (resolveHead s b)

partial def unifyVar (s : SubL) (i : Nat) (b : Ty) : UR :=
  match b with
  | Ty.mv j => if natEq i j then UR.mk s true else UR.mk (subPut s i b) true
  | _ => if occursIn s i b then UR.mk s false else UR.mk (subPut s i b) true

partial def unifyNonVar (s : SubL) (a : Ty) (b : Ty) : UR :=
  if isAny a || isAny b then UR.mk s true
  else (match b with
    | Ty.mv j => unifyVar s j a
    | _ => unifyStruct s a b)

partial def unifyStruct (s : SubL) (a : Ty) (b : Ty) : UR :=
  match a with
  | Ty.con n xs => (match b with
    | Ty.con m ys => if strEq n m then unifyArgs s xs ys else UR.mk s false
    | _ => UR.mk s false)
  | Ty.fn a1 a2 => (match b with
    | Ty.fn b1 b2 => unifyPair s a1 a2 b1 b2
    | _ => UR.mk s false)
  | Ty.gen n => (match b with
    | Ty.gen m => UR.mk s (strEq n m)
    | _ => UR.mk s false)
  | Ty.mv _ => UR.mk s false

partial def unifyPair (s : SubL) (a1 : Ty) (a2 : Ty) (b1 : Ty) (b2 : Ty) : UR :=
  match unifyR s a1 b1 with
  | UR.mk s1 ok1 => if ok1 then unifyR s1 a2 b2 else UR.mk s1 false

partial def unifyArgs (s : SubL) (xs : TyL) (ys : TyL) : UR :=
  match xs with
  | TyL.nil => (match ys with
    | TyL.nil => UR.mk s true
    | TyL.cons _ _ => UR.mk s false)
  | TyL.cons x r => (match ys with
    | TyL.nil => UR.mk s false
    | TyL.cons y r2 => (match unifyR s x y with
      | UR.mk s1 ok1 => if ok1 then unifyArgs s1 r r2 else UR.mk s1 false))
end

partial def unifySt (st : TSt) (a : Ty) (b : Ty) : TSt :=
  match st with
  | TSt.mk s n e c => if strEq e "" then (match unifyR s a b with
    | UR.mk s2 ok => if ok then TSt.mk s2 n "" c else TSt.mk s n ("类型不匹配: " ++ showTy (resolveDeep s a) ++ " 与 " ++ showTy (resolveDeep s b)) c)
    else st

partial def resolveDeepSt (st : TSt) (t : Ty) : Ty :=
  match st with
  | TSt.mk s _ _ _ => resolveDeep s t

-- 环境与全局符号
partial def envGet (env : TEnv) (x : String) : Ty :=
  match env with
  | TEnv.nil => anyTy
  | TEnv.cons y t r => if strEq y x then t else envGet r x

partial def envHas (env : TEnv) (x : String) : Bool :=
  match env with
  | TEnv.nil => false
  | TEnv.cons y _ r => strEq y x || envHas r x

partial def bindIf (env : TEnv) (v : String) (t : Ty) : TEnv :=
  if strEq v "_" then env else TEnv.cons v t env

partial def bindParams (env : TEnv) (ps : SL) (ptys : TyL) : TEnv :=
  match ps with
  | SL.nil => env
  | SL.cons v r => (match ptys with
    | TyL.nil => env
    | TyL.cons t tr => bindParams (bindIf env v t) r tr)

mutual
partial def collectGens (t : Ty) (acc : SL) : SL :=
  match t with
  | Ty.gen n => if slHas acc n then acc else SL.cons n acc
  | Ty.con _ args => collectGensArgs args acc
  | Ty.fn a b => collectGens b (collectGens a acc)
  | Ty.mv _ => acc

partial def collectGensArgs (xs : TyL) (acc : SL) : SL :=
  match xs with
  | TyL.nil => acc
  | TyL.cons h r => collectGensArgs r (collectGens h acc)
end

mutual
partial def instTy (m : TEnv) (t : Ty) : Ty :=
  match t with
  | Ty.gen n => if envHas m n then envGet m n else t
  | Ty.con c args => Ty.con c (instArgs m args)
  | Ty.fn a b => Ty.fn (instTy m a) (instTy m b)
  | Ty.mv _ => t

partial def instArgs (m : TEnv) (xs : TyL) : TyL :=
  match xs with
  | TyL.nil => TyL.nil
  | TyL.cons h r => TyL.cons (instTy m h) (instArgs m r)
end

partial def mkGenMap (names : SL) (st : TSt) : GM :=
  match names with
  | SL.nil => GM.mk TEnv.nil st
  | SL.cons n r => (match freshTy st with
    | TyS.mk m s1 => (match mkGenMap r s1 with
      | GM.mk m2 s2 => GM.mk (TEnv.cons n m m2) s2))

partial def instScheme (t : Ty) (st : TSt) : TyS :=
  match mkGenMap (collectGens t SL.nil) st with
  | GM.mk m s2 => TyS.mk (instTy m t) s2

partial def paramsTy (ps : SL) : TyL :=
  match ps with
  | SL.nil => TyL.nil
  | SL.cons p r => TyL.cons (Ty.gen p) (paramsTy r)

partial def clCtorTy (tn : String) (ps : SL) (cl : CL) (name : String) : Ty :=
  match cl with
  | CL.nil => anyTy
  | CL.cons cn _ tys _ rest => if strEq (tn ++ "." ++ cn) name then fnChain tys (Ty.con tn (paramsTy ps)) else clCtorTy tn ps rest name

partial def fieldAt (fs : SL) (tys : TyL) (f : String) : Ty :=
  match fs with
  | SL.nil => anyTy
  | SL.cons g fr => (match tys with
    | TyL.nil => anyTy
    | TyL.cons t tr => if strEq g f then t else fieldAt fr tr f)

partial def structFieldTy (ds : DL) (sn : String) (f : String) : Ty :=
  match ds with
  | DL.nil => anyTy
  | DL.cons d r => (match d with
    | Decl.structD n fs tys _ => if strEq n sn then fieldAt fs tys f else structFieldTy r sn f
    | _ => structFieldTy r sn f)

-- v2.6 帶型別參數的 structure：欄位型別中的參數換成實際型別引數
partial def structParams (ds : DL) (sn : String) : SL :=
  match ds with
  | DL.nil => SL.nil
  | DL.cons d r => (match d with
    | Decl.structD n _ _ ps => if strEq n sn then ps else structParams r sn
    | _ => structParams r sn)

partial def zipEnv (ps : SL) (args : TyL) : TEnv :=
  match ps with
  | SL.nil => TEnv.nil
  | SL.cons p r => (match args with
    | TyL.cons a ar => TEnv.cons p a (zipEnv r ar)
    | TyL.nil => TEnv.nil)

partial def fieldTyAt (ds : DL) (t : Ty) (f : String) : Ty :=
  match t with
  | Ty.con sn args => (match structParams ds sn with
    | SL.nil => structFieldTy ds sn f
    | ps => instTy (zipEnv ps args) (structFieldTy ds sn f))
  | _ => anyTy

def tArr : Ty := Ty.con "Array" (TyL.cons (Ty.gen "a") TyL.nil)

partial def numBuiltinTy (name : String) : Ty :=
  let ga := Ty.gen "a"
  if strEq name "uOfNat" then fnChain (TyL.cons tNat (TyL.cons tNat TyL.nil)) ga
  else if strEq name "uArith" then fnChain (TyL.cons tNat (TyL.cons tNat (TyL.cons ga (TyL.cons ga TyL.nil)))) ga
  else if strEq name "uCast" || strEq name "fToU64" then fnChain (TyL.cons ga TyL.nil) (Ty.gen "b")
  else if strEq name "fArith" || strEq name "iArith" then fnChain (TyL.cons tNat (TyL.cons ga (TyL.cons ga TyL.nil))) ga
  else if strEq name "fCmp" || strEq name "iCmp" then fnChain (TyL.cons tNat (TyL.cons ga (TyL.cons ga TyL.nil))) tBool
  else if strEq name "fPow" then fnChain (TyL.cons ga (TyL.cons ga TyL.nil)) ga
  else if strEq name "fOfNat" || strEq name "iOfNat" then fnChain (TyL.cons tNat TyL.nil) ga
  else if strEq name "iToNat" || strEq name "iNatAbs" then fnChain (TyL.cons ga TyL.nil) tNat
  else if strEq name "fToStr" || strEq name "iToStr" then fnChain (TyL.cons ga TyL.nil) tStr
  else if strEq name "strLt" then fnChain (TyL.cons tStr (TyL.cons tStr TyL.nil)) tBool
  else if strEq name "eqD" then fnChain (TyL.cons tStr (TyL.cons ga (TyL.cons ga TyL.nil))) tBool
  else if strEq name "showD" then fnChain (TyL.cons tStr (TyL.cons ga TyL.nil)) tStr
  else fnChain (TyL.cons ga TyL.nil) ga

partial def builtinTy (name : String) : Ty :=
  if strEq name "natEq" then fnChain (TyL.cons tNat (TyL.cons tNat TyL.nil)) tBool
  else if strEq name "strEq" then fnChain (TyL.cons tStr (TyL.cons tStr TyL.nil)) tBool
  else if strEq name "strLen" then fnChain (TyL.cons tStr TyL.nil) tNat
  else if strEq name "hsKey" then fnChain (TyL.cons tStr TyL.nil) tNat
  else if strEq name "layoutPos" then fnChain (TyL.cons tStr (TyL.cons tNat TyL.nil)) tNat
  else if strEq name "strByte" then fnChain (TyL.cons tStr (TyL.cons tNat TyL.nil)) tNat
  else if strEq name "strSub" then fnChain (TyL.cons tStr (TyL.cons tNat (TyL.cons tNat TyL.nil))) tStr
  else if strEq name "natToStr" then fnChain (TyL.cons tNat TyL.nil) tStr
  else if strEq name "byteStr" || strEq name "utf8Str" then fnChain (TyL.cons tNat TyL.nil) tStr
  else if strEq name "strConcat" then fnChain (TyL.cons (Ty.con "List" (TyL.cons tStr TyL.nil)) TyL.nil) tStr
  else if strEq name "Char.toNat" then fnChain (TyL.cons tChar TyL.nil) tNat
  else if strEq name "Char.ofNat" then fnChain (TyL.cons tNat TyL.nil) tChar
  else if strEq name "Bool.true" || strEq name "Bool.false" then tBool
  else if strEq name "IO.println" then fnChain (TyL.cons tStr TyL.nil) (Ty.con "Unit" TyL.nil)
  else if strEq name "IO.print" || strEq name "IO.eprint" || strEq name "IO.eprintln" then fnChain (TyL.cons tStr TyL.nil) (Ty.con "Unit" TyL.nil)
  else if strEq name "IO.FS.readFile" then fnChain (TyL.cons tStr TyL.nil) tStr
  else if strEq name "toString" then fnChain (TyL.cons tNat TyL.nil) tStr
  else if strEq name "pure" then fnChain (TyL.cons (Ty.gen "a") TyL.nil) (Ty.gen "a")
  else if strEq name "forInL" then fnChain (TyL.cons (Ty.gen "a") TyL.nil) (Ty.gen "b")
  else if strEq name "arrEmpty" then tArr
  else if strEq name "arrPush" then fnChain (TyL.cons tArr (TyL.cons (Ty.gen "a") TyL.nil)) tArr
  else if strEq name "arrGet" then fnChain (TyL.cons tArr (TyL.cons tNat TyL.nil)) (Ty.gen "a")
  else if strEq name "arrSet" then fnChain (TyL.cons tArr (TyL.cons tNat (TyL.cons (Ty.gen "a") TyL.nil))) tArr
  else if strEq name "arrSize" then fnChain (TyL.cons tArr TyL.nil) tNat
  else if strEq name "arrPop" then fnChain (TyL.cons tArr TyL.nil) tArr
  else if strEq name "arrToList" then fnChain (TyL.cons tArr TyL.nil) (Ty.con "List" (TyL.cons (Ty.gen "a") TyL.nil))
  else if strEq name "Unit.unit" then Ty.con "Unit" TyL.nil
  else if strEq name "baEmpty" then tBA
  else if strEq name "baPush" then fnChain (TyL.cons tBA (TyL.cons tU8 TyL.nil)) tBA
  else if strEq name "baSize" then fnChain (TyL.cons tBA TyL.nil) tNat
  else if strEq name "baGet" then fnChain (TyL.cons tBA (TyL.cons tNat TyL.nil)) tU8
  else if strEq name "baSet" then fnChain (TyL.cons tBA (TyL.cons tNat (TyL.cons tU8 TyL.nil))) tBA
  else if strEq name "baAppend" then fnChain (TyL.cons tBA (TyL.cons tBA TyL.nil)) tBA
  else if strEq name "baExtract" then fnChain (TyL.cons tBA (TyL.cons tNat (TyL.cons tNat TyL.nil))) tBA
  else if strEq name "baOfStr" || strEq name "baRead" then fnChain (TyL.cons tStr TyL.nil) tBA
  else if strEq name "baToStr" then fnChain (TyL.cons tBA TyL.nil) tStr
  else if strEq name "baEq" then fnChain (TyL.cons tBA (TyL.cons tBA TyL.nil)) tBool
  else if strEq name "baWrite" then fnChain (TyL.cons tStr (TyL.cons tBA TyL.nil)) (Ty.con "Unit" TyL.nil)
  else if strEq name "strWrite" then fnChain (TyL.cons tStr (TyL.cons tStr TyL.nil)) (Ty.con "Unit" TyL.nil)
  else if strEq name "sysEnvHas" then fnChain (TyL.cons tStr TyL.nil) tBool
  else if strEq name "sysEnvStr" then fnChain (TyL.cons tStr TyL.nil) tStr
  else if strEq name "sysMonoNs" then fnChain (TyL.cons (Ty.con "Unit" TyL.nil) TyL.nil) tNat
  else if isNumBuiltin name then numBuiltinTy name
  else anyTy

partial def methodSig (ms : SL) (tys : TyL) (m : String) : Ty :=
  match ms with
  | SL.nil => anyTy
  | SL.cons g fr => (match tys with
    | TyL.nil => anyTy
    | TyL.cons t tr => if strEq g m then t else methodSig fr tr m)

partial def methodClassOf (ds : DL) (m : String) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => (match d with
    | Decl.classD cn _ ms _ => if slHas ms m then cn else methodClassOf r m
    | Decl.idxD bk => methodClassOf (bk[hsKey m]!) m
    | _ => methodClassOf r m)

partial def classParamOf (ds : DL) (cn : String) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => (match d with
    | Decl.classD n p _ _ => if strEq n cn then p else classParamOf r cn
    | Decl.idxD bk => classParamOf (bk[hsKey cn]!) cn
    | _ => classParamOf r cn)

partial def isMethod (ds : DL) (m : String) : Bool := !(strEq (methodClassOf ds m) "")

partial def instNameFor (cn : String) (tn : String) (m : String) : String := "i_" ++ cn ++ "_" ++ tn ++ "_" ++ m

partial def instExists (ds : DL) (nm : String) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => strEq n nm || instExists r nm
    | Decl.idxD bk => instExists (bk[hsKey nm]!) nm
    | _ => instExists r nm)

structure MI where
  mit : Ty
  mcv : Ty
  mst : TSt
  deriving Inhabited

partial def instMeth (t : Ty) (pname : String) (st : TSt) : MI :=
  match mkGenMap (collectGens t SL.nil) st with
  | GM.mk m s2 => MI.mk (instTy m t) (envGet m pname) s2

partial def recC (st : TSt) (m : String) (cv : Ty) : TSt :=
  match st with
  | TSt.mk s n e c => TSt.mk s n e (CsL.cons m cv c)

partial def declTyOf (d : Decl) (name : String) : Ty :=
  match d with
  | Decl.funcD n _ ptys ret _ => if strEq n name then fnChain ptys ret else anyTy
  | Decl.inductiveD tn ps cl => clCtorTy tn ps cl name
  | Decl.structD sn _ tys sps => if strEq (sn ++ ".mk") name then fnChain tys (Ty.con sn (paramsTy sps)) else anyTy
  | Decl.classD _ _ ms tys => methodSig ms tys name
  | _ => anyTy

partial def globalTy (ds : DL) (name : String) : Ty :=
  match ds with
  | DL.nil => builtinTy name
  | DL.cons d r => (match d with
    | Decl.idxD bk => globalTy (bk[hsKey name]!) name
    | _ => (match declTyOf d name with
      | t => if isAny t then globalTy r name else t))

partial def headOf (x : String) : String :=
  match splitDot x 0 0 with
  | SL.cons h _ => h
  | SL.nil => ""

partial def hasDotLocal (env : TEnv) (x : String) : Bool :=
  hasDot x && envHas env (headOf x)

-- v2.3 欄位記法（generalized field notation）：x.f args，x 是區域變數。
-- 依 x 的型別 T 決定：T 是有欄位 f 的結構 → 投影；否則若有全域函式 T.f → 改寫成 T.f x args。
-- 推導時記一筆約束 "#fldE:x=目標"（型別已知）或 "#fldP:x"（型別未定，延後到約束解析時決定），
-- rwE 依同樣的走訪順序消費 "#fld:x=目標" 並改寫 AST。
partial def isFld2 (env : TEnv) (x : String) : Bool :=
  hasDotLocal env x && (match splitDot x 0 0 with
    | SL.cons _ r => (match r with
      | SL.cons _ r2 => (match r2 with
        | SL.nil => true
        | _ => false)
      | _ => false)
    | _ => false)

partial def fldField (x : String) : String :=
  match splitDot x 0 0 with
  | SL.cons _ r => (match r with
    | SL.cons f _ => f
    | _ => "")
  | _ => ""

-- v3.0 結構投影依型別找欄位位置（"#I:k"，k 從 1 起）；不同 structure 可以有同名欄位
partial def structFieldsOf (ds : DL) (sn : String) : SL :=
  match ds with
  | DL.nil => SL.nil
  | DL.cons d r => (match d with
    | Decl.structD n fs _ _ => if strEq n sn then fs else structFieldsOf r sn
    | _ => structFieldsOf r sn)

partial def projTag (ds : DL) (t : Ty) (f : String) : String :=
  match t with
  | Ty.con sn _ => (match slIndex (structFieldsOf ds sn) f 0 with
    | k => if natEq k 0 then "" else "#I:" ++ natToStr k)
  | _ => ""

-- 回傳 ""（結構投影）、"T.f"（函式）、"!"（型別未定）、"?"（找不到）
partial def fldTarget (ds : DL) (t : Ty) (f : String) : String :=
  match t with
  | Ty.con sn _ => if !(isAny (structFieldTy ds sn f)) then ""
    else if isAny t then "?"
    else if !(isAny (globalTy ds (sn ++ "." ++ f))) then sn ++ "." ++ f
    else "?"
  | Ty.mv _ => "!"
  | _ => "?"

structure TyLS where
  tlv : TyL
  tls : TSt
  deriving Inhabited

partial def freshN (n : Nat) (st : TSt) : TyLS :=
  if natEq n 0 then TyLS.mk TyL.nil st
  else (match freshTy st with
    | TyS.mk t s1 => (match freshN (n - 1) s1 with
      | TyLS.mk r s2 => TyLS.mk (TyL.cons t r) s2))

-- 去掉型別前面的字典參數（#C a -> ...）
partial def dropDicts (ft : Ty) : Ty :=
  match ft with
  | Ty.fn a b => (match a with
    | Ty.con c _ => if 0 < strLen c && natEq (strByte c 0) 35 then dropDicts b else ft
    | _ => ft)
  | _ => ft

partial def tyHead (t : Ty) : String :=
  match t with
  | Ty.con n _ => n
  | _ => ""

-- 欄位記法的接收者放在目標函式第一個型別為 T 的顯式參數位置（同 Lean）
partial def recvIdx (ft : Ty) (tn : String) (i : Nat) : Nat :=
  match ft with
  | Ty.fn a b => if strEq (tyHead a) tn then i else recvIdx b tn (i + 1)
  | _ => 0

partial def insertEL (xs : EL) (k : Nat) (e : Expr) : EL :=
  if natEq k 0 then EL.cons e xs
  else (match xs with
    | EL.nil => EL.cons e EL.nil
    | EL.cons h r => EL.cons h (insertEL r (k - 1) e))

partial def insertTy (xs : TyL) (k : Nat) (t : Ty) : TyL :=
  if natEq k 0 then TyL.cons t xs
  else (match xs with
    | TyL.nil => TyL.cons t TyL.nil
    | TyL.cons h r => TyL.cons h (insertTy r (k - 1) t))

partial def lastTy (xs : TyL) : Ty :=
  match xs with
  | TyL.nil => anyTy
  | TyL.cons h r => (match r with
    | TyL.nil => h
    | _ => lastTy r)

partial def initTys (xs : TyL) : TyL :=
  match xs with
  | TyL.nil => TyL.nil
  | TyL.cons h r => (match r with
    | TyL.nil => TyL.nil
    | _ => TyL.cons h (initTys r))

-- 推导
-- v2.4 structure 字面值的輔助：欄位名稱以逗號串起、每個欄位一個新型別變數
structure TLS where
  tl : TyL
  ts : TSt
  deriving Inhabited

partial def pairNames (xs : EL) : String :=
  match xs with
  | EL.cons (Expr.str n) (EL.cons _ r) => (match r with
    | EL.nil => n
    | _ => n ++ "," ++ pairNames r)
  | _ => ""

partial def freshPairs (xs : EL) (st : TSt) : TLS :=
  match xs with
  | EL.cons _ (EL.cons _ r) => (match freshTy st with
    | TyS.mk t s1 => (match freshPairs r s1 with
      | TLS.mk ts s2 => TLS.mk (TyL.cons t ts) s2))
  | _ => TLS.mk TyL.nil st

partial def clOne (tn : String) (cl : CL) : String :=
  match cl with
  | CL.cons cn _ _ _ CL.nil => tn ++ "." ++ cn
  | _ => ""

partial def anonCtor (ds : DL) (tn : String) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => (match d with
    | Decl.structD m _ _ _ => if strEq m tn then tn ++ ".mk" else anonCtor r tn
    | Decl.inductiveD m _ cl => if strEq m tn then clOne tn cl else anonCtor r tn
    | _ => anonCtor r tn)

-- v2.9 單子：← 的立即型別傳遞（Option／Except）
partial def bindPre (st : TSt) (te : Ty) (a : Ty) : TSt :=
  match resolveDeepSt st te with
  | Ty.con h args => if strEq h "Option" then (match args with
      | TyL.cons t _ => unifySt st t a
      | _ => st)
    else if strEq h "Except" then (match args with
      | TyL.cons _ (TyL.cons t _) => unifySt st t a
      | _ => st)
    else st
  | _ => st

partial def funcPtysOf (cur : DL) (f : String) : TyL :=
  match cur with
  | DL.nil => TyL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n _ ptys _ _ => if strEq n f then ptys else funcPtysOf r f
    | Decl.idxD bk => funcPtysOf (bk[hsKey f]!) f
    | _ => funcPtysOf r f)

partial def dictCountTys (ptys : TyL) : Nat :=
  match ptys with
  | TyL.nil => 0
  | TyL.cons t r => (match t with
    | Ty.con c _ => if startsWith c "#" then 1 + dictCountTys r else 0
    | _ => 0)

mutual
partial def inferE (env : TEnv) (ds : DL) (e : Expr) (st : TSt) : TyS :=
  match e with
  | Expr.nat _ => (match freshTy st with
    | TyS.mk tv s0 => TyS.mk tv (recC s0 "#lit" tv))
  | Expr.str _ => TyS.mk tStr st
  | Expr.var x => inferVar env ds x st
  | Expr.call f xs => inferCall env ds f xs st
  | Expr.bin op a b => inferBin env ds op a b st
  | Expr.bnot a => (match inferE env ds a st with
    | TyS.mk ta s1 => TyS.mk tBool (unifySt s1 ta tBool))
  | Expr.ifE c t f => (match inferE env ds c st with
    | TyS.mk tc s1 => (match inferE env ds t (unifySt s1 tc tBool) with
      | TyS.mk tt s2 => (match inferE env ds f s2 with
        | TyS.mk tf s3 => TyS.mk tt (unifySt s3 tt tf))))
  | Expr.mat s arms => (match inferE env ds s st with
    | TyS.mk ts s1 => (match freshTy s1 with
      | TyS.mk rv s2 => inferArms env ds ts rv arms s2))
  | Expr.letE x v b => (match inferE env ds v st with
    | TyS.mk tv s1 => inferE (TEnv.cons x tv env) ds b s1)
  | Expr.lam ps b => inferLam env ds ps b st
  | Expr.clo _ _ _ => TyS.mk anyTy (errSt st "内部错误：闭包在提升之前出现")
  | Expr.dob _ => TyS.mk anyTy (errSt st "内部错误：do 块未展开")

-- v2.9 型別類別方法的限定名稱 C.m → m；方法型別不含類別參數時（name : String），
-- 第一個引數是明確的型別（Shape.name α）
partial def classQM (ds : DL) (f : String) : String :=
  match splitDot f 0 0 with
  | SL.cons c (SL.cons m SL.nil) => if strEq (methodClassOf ds m) c then m else ""
  | _ => ""

partial def tyMentions (t : Ty) (g : String) : Bool :=
  match t with
  | Ty.gen h => strEq h g
  | Ty.fn a b => tyMentions a g || tyMentions b g
  | Ty.con _ args => tylMentions args g
  | _ => false

partial def tylMentions (ts : TyL) (g : String) : Bool :=
  match ts with
  | TyL.nil => false
  | TyL.cons t r => tyMentions t g || tylMentions r g

partial def methTyArg (ds : DL) (f : String) : Bool :=
  !(tyMentions (globalTy ds f) (classParamOf ds (methodClassOf ds f)))

partial def tyOfTyE (ds : DL) (e : Expr) : Ty :=
  match e with
  | Expr.var n => if strEq n "Nat" || strEq n "Int" || strEq n "String" || strEq n "Bool" || strEq n "Float" || strEq n "Char"
      || !(isAny (globalTy ds (n ++ ".mk"))) then Ty.con n TyL.nil
    else if natEq (strLen n) 0 then anyTy
    else if isLower (strByte n 0) || 128 <= strByte n 0 then Ty.gen n else Ty.con n TyL.nil
  | Expr.call n EL.nil => tyOfTyE ds (Expr.var n)
  | _ => anyTy

partial def inferVar (env : TEnv) (ds : DL) (x : String) (st : TSt) : TyS :=
  if envHas env x then TyS.mk (envGet env x) st
  else if isFld2 env x then inferFld env ds x EL.nil st
  else if hasDotLocal env x then inferField env ds x st
  else if isAny (globalTy ds x) && !(strEq (classQM ds x) "") then inferVar env ds (classQM ds x) st
  else if isAny (globalTy ds x) then TyS.mk anyTy (errSt st ("未定义的名称 " ++ x))
  else if isMethod ds x then (match instMeth (globalTy ds x) (classParamOf ds (methodClassOf ds x)) st with
    | MI.mk ft cv s1 => TyS.mk ft (recC s1 x cv))
  else if 0 < dictCountTys (funcPtysOf ds x) then inferCall env ds x EL.nil (recC st "#gdv" anyTy)
  else instScheme (globalTy ds x) st

-- v2.10 預設引數的簡化版：f 的參數個數和呼叫不符、而 prelude 有 f_<n> 時改用它（例如 xs.mergeSort）
partial def fldDefault (ds : DL) (tgt : String) (n : Nat) : String :=
  if strEq tgt "" || strEq tgt "!" || strEq tgt "?" then tgt
  else if !(natEq (tyArity (globalTy ds tgt)) n) && !(isAny (globalTy ds (tgt ++ "_" ++ natToStr n))) then tgt ++ "_" ++ natToStr n
  else tgt

partial def inferField (env : TEnv) (ds : DL) (x : String) (st : TSt) : TyS :=
  match splitDot x 0 0 with
  | SL.cons h rest => (match rest with
    | SL.cons f _ => fieldOfTy ds (resolveDeepSt st (envGet env h)) f st
    | SL.nil => TyS.mk anyTy st)
  | SL.nil => TyS.mk anyTy st

partial def fieldOfTy (ds : DL) (t : Ty) (f : String) (st : TSt) : TyS :=
  match t with
  | Ty.con sn _ => (match fieldTyAt ds t f with
    | ft => if isAny ft then TyS.mk anyTy (errSt st ("结构体 " ++ sn ++ " 没有字段 " ++ f)) else TyS.mk ft st)
  | _ => TyS.mk anyTy (errSt st ("字段访问需要已知的结构体类型: " ++ f))

partial def inferFld (env : TEnv) (ds : DL) (x : String) (xs : EL) (st : TSt) : TyS :=
  match resolveDeepSt st (envGet env (headOf x)) with
  | ht => (match fldDefault ds (fldTarget ds ht (fldField x)) (elLen xs + 1) with
    | tgt => if strEq tgt "?" then TyS.mk anyTy (errSt st ("無法解析欄位記法 " ++ x ++ "（型別 " ++ showTy ht ++ "）"))
        else if strEq tgt "!" then (match freshN (elLen xs + 1) st with
          | TyLS.mk mvs s0 => inferArgsTo env ds xs mvs (recC s0 ("#fldP:" ++ x) (Ty.con "#fld" (TyL.cons ht mvs))))
        else if strEq tgt "" then (match freshTy st with
          | TyS.mk rv s0 => (match ht with
            | Ty.con _ _ => inferArgs env ds rv xs (unifySt (recC s0 ("#fldE:" ++ x ++ "=" ++ projTag ds ht (fldField x)) anyTy) rv (fieldTyAt ds ht (fldField x)))
            | _ => TyS.mk anyTy s0))
        else (match recvIdx (dropDicts (globalTy ds tgt)) (tyHead ht) 0 with
          | k => if elLen xs < k then TyS.mk anyTy (errSt st ("欄位記法 " ++ x ++ " 的參數不足"))
            else inferCall env ds tgt (insertEL xs k (Expr.var (headOf x))) (recC st ("#fldE:" ++ x ++ "=" ++ tgt ++ "@" ++ natToStr k) anyTy)))

-- 依序推導引數，並與給定的型別變數一一統一；回傳最後一個型別變數（結果型別）
partial def inferArgsTo (env : TEnv) (ds : DL) (xs : EL) (mvs : TyL) (st : TSt) : TyS :=
  match mvs with
  | TyL.nil => TyS.mk anyTy st
  | TyL.cons m mr => (match xs with
    | EL.nil => TyS.mk m st
    | EL.cons e r => (match inferE env ds e st with
      | TyS.mk ta s1 => inferArgsTo env ds r mr (unifySt s1 ta m)))

partial def inferCall (env : TEnv) (ds : DL) (f : String) (xs : EL) (st : TSt) : TyS :=
  if strEq f "#syn" then TyS.mk anyTy (errSt st "do 區塊內有無法解析的語句（語法錯誤）")
  else if isPrintFn f && needTsWrap xs then inferCall env ds f (wrapTs xs) st
  else if envHas env f then inferArgs env ds (envGet env f) xs st
  else if isAny (globalTy ds f) && !(strEq (classQM ds f) "") then inferCall env ds (classQM ds f) xs st
  else if strEq f "throw" && isAny (globalTy ds f) then inferCall env ds "Except.error" xs st
  else if strEq f "#bindM" then (match xs with
    | EL.cons e (EL.cons (Expr.lam (SL.cons x SL.nil) b) EL.nil) => (match freshTy st with
      | TyS.mk a s0 => (match freshTy s0 with
        | TyS.mk te0 s0b => (match inferE env ds e (recC s0b "#bindM" (Ty.con "#bm" (TyL.cons te0 (TyL.cons a TyL.nil)))) with
          | TyS.mk te s1 => inferE (TEnv.cons x a env) ds b (bindPre (unifySt s1 te te0) te a))))
    | _ => TyS.mk anyTy (errSt st "#bindM"))
  else if strEq f "pure" && natEq (elLen xs) 1 then (match freshTy st with
    | TyS.mk r s0 => (match freshTy s0 with
      | TyS.mk tx0 s0b => (match xs with
        | EL.cons x0 _ => (match inferE env ds x0 (recC s0b "#pure" (Ty.con "#pu" (TyL.cons r (TyL.cons tx0 TyL.nil)))) with
          | TyS.mk tx s1 => TyS.mk r (unifySt s1 tx tx0))
        | EL.nil => TyS.mk r s0b)))
  else if startsWith f "#F:" then TyS.mk tFloat st
  else if startsWith f "#C:" then TyS.mk tChar st
  else if startsWith f "#ext:" then (match freshTy st with
    | TyS.mk r s0 => (match freshN (elLen xs) s0 with
      | TyLS.mk mvs s1 => TyS.mk r (inferEach env ds xs mvs s1)))
  else if strEq f "#mk" then (match freshTy st with
    | TyS.mk r s0 => (match freshPairs xs s0 with
      | TLS.mk mvs s1 => (match inferPairs env ds xs mvs (recC s1 ("#mk:" ++ pairNames xs) (Ty.con "#mk" (TyL.cons r mvs))) with
        | s2 => TyS.mk r s2)))
  else if strEq f "#with" then (match xs with
    | EL.cons b rest => (match freshTy st with
      | TyS.mk r s0 => (match freshPairs rest s0 with
        | TLS.mk mvs s1 => (match inferE env ds b (recC s1 ("#with:" ++ pairNames rest) (Ty.con "#mk" (TyL.cons r mvs))) with
          | TyS.mk tb s2 => TyS.mk r (inferPairs env ds rest mvs (unifySt s2 tb r)))))
    | EL.nil => TyS.mk anyTy (errSt st "內部錯誤：#with"))
  else if strEq f "#anon" then (match freshTy st with
    | TyS.mk r s0 => (match freshN (elLen xs) s0 with
      | TyLS.mk mvs s1 => TyS.mk r (inferEach env ds xs mvs (recC s1 "#anon" (Ty.con "#mk" (TyL.cons r mvs))))))
  else if startsWith f "#tyd:" then (match xs with
    | EL.cons a (EL.cons b EL.nil) => (match freshTy st with
      | TyS.mk fl s0 => (match inferE env ds a (recC s0 f fl) with
        | TyS.mk ta s1 => (match inferE env ds b (unifySt s1 fl ta) with
          | TyS.mk tb s2 => TyS.mk ta (unifySt s2 tb ta))))
    | _ => TyS.mk anyTy (errSt st "內部錯誤：#tyd"))
  else if strEq f "#pow" then (match xs with
    | EL.cons a (EL.cons b EL.nil) => (match freshTy st with
      | TyS.mk fl s0 => (match inferE env ds a (recC s0 "#pow" fl) with
        | TyS.mk ta s1 => (match tyHead (resolveDeepSt s1 ta) with
          | h => if strEq h "Int" then (match inferE env ds b (unifySt s1 fl (Ty.con "I" TyL.nil)) with
              | TyS.mk tb s2 => TyS.mk ta (unifySt s2 tb tNat))
            else if strEq h "Float" then (match inferE env ds b (unifySt s1 fl (Ty.con "F" TyL.nil)) with
              | TyS.mk tb s2 => TyS.mk ta (unifySt s2 tb ta))
            else (match inferE env ds b (unifySt (unifySt s1 fl (Ty.con "N" TyL.nil)) ta tNat) with
              | TyS.mk tb s2 => TyS.mk tNat (unifySt s2 tb tNat)))))
    | _ => TyS.mk anyTy (errSt st "內部錯誤：#pow"))
  else if strEq f "#idx" then (match xs with
    | EL.cons e (EL.cons i EL.nil) => (match freshTy st with
      | TyS.mk fl s0 => (match inferE env ds e (recC s0 "#idx" fl) with
        | TyS.mk te s1 => (match resolveDeepSt s1 te with
          | Ty.con n targs => if strEq n "ByteArray" then (match inferE env ds i (unifySt s1 fl (Ty.con "B" TyL.nil)) with
              | TyS.mk ti s2 => TyS.mk tU8 (unifySt s2 ti tNat))
            else if strEq n "List" then (match targs with
              | TyL.cons a _ => (match inferE env ds i (unifySt s1 fl (Ty.con "L" TyL.nil)) with
                | TyS.mk ti s2 => TyS.mk a (unifySt s2 ti tNat))
              | TyL.nil => idxArr env ds te i fl s1)
            else idxArr env ds te i fl s1
          | _ => idxArr env ds te i fl s1)))
    | _ => TyS.mk anyTy (errSt st "內部錯誤：#idx"))
  else if startsWith f "#dotc:" then (match freshTy st with
    | TyS.mk r s0 => (match freshN (elLen xs) s0 with
      | TyLS.mk mvs s1 => TyS.mk r (inferEach env ds xs mvs (recC s1 f (Ty.con "#mk" (TyL.cons r mvs))))))
  else if strEq f "#neg" then (match xs with
    | EL.cons e EL.nil => (match freshTy st with
      | TyS.mk tv s0 => (match inferE env ds e (recC s0 "#neg" tv) with
        | TyS.mk te s1 => TyS.mk tv (unifySt s1 te tv)))
    | _ => TyS.mk anyTy (errSt st "內部錯誤：#neg"))
  else if strEq f "#asc" && ascInt xs then (match xs with
    | EL.cons e _ => (match freshTy st with
      | TyS.mk tv s0 => (match inferE env ds e (recC s0 "#coeI" tv) with
        | TyS.mk te s1 => TyS.mk tInt (unifySt s1 te tv)))
    | _ => TyS.mk anyTy st)
  else if strEq f "#asc" then (match xs with
    | EL.cons e (EL.cons te EL.nil) => (match inferE env ds e st with
      | TyS.mk t1 s1 => (match tyOfE te with
        | ta => TyS.mk ta (unifySt s1 t1 ta)))
    | _ => TyS.mk anyTy (errSt st "內部錯誤：#asc"))
  else if isFld2 env f then inferFld env ds f xs st
  else if strEq f "forInL" then (match xs with
    | EL.cons e EL.nil => (match inferE env ds e st with
      | TyS.mk te s1 => (match resolveDeepSt s1 te with
        | Ty.con n args => if strEq n "Array" || strEq n "List" then TyS.mk (Ty.con "List" args) s1 else freshTy s1
        | _ => freshTy s1))
    | _ => freshTy st)
  else if strEq f "toString" && !(isMethod ds f) then (match freshTy st with
    | TyS.mk tv s0 => inferArgs env ds (Ty.fn tv tStr) xs (recC s0 "#ts" tv))
  else if isAny (globalTy ds f) then TyS.mk anyTy (errSt st ("未定义的函数 " ++ f))
  else if isMethod ds f then (match instMeth (globalTy ds f) (classParamOf ds (methodClassOf ds f)) st with
    | MI.mk ft cv s1 => (match xs with
      | EL.cons ta rest => if methTyArg ds f then (match freshTy s1 with
          | TyS.mk cv2 s2 => inferArgs env ds ft rest (unifySt (recC s2 f cv2) cv2 (tyOfTyE ds ta)))
        else inferArgs env ds ft xs (recC s1 f cv)
      | EL.nil => inferArgs env ds ft xs (recC s1 f cv)))
  else (match instScheme (globalTy ds f) st with
    | TyS.mk ft s1 => (match peelDicts ft s1 with
      | TyS.mk ft2 s2 => inferArgs env ds ft2 xs (preUni env ft2 xs s2)))

-- v2.9 先把「區域變數」引數的型別和參數型別統一（不記約束、不改推導順序），
-- 讓排在前面的 lambda 能知道參數型別：`(s.splitOn ",").filterMap (fun t => t.length)`
partial def preUni (env : TEnv) (ft : Ty) (xs : EL) (st : TSt) : TSt :=
  match xs with
  | EL.nil => st
  | EL.cons e r => (match resolveDeepSt st ft with
    | Ty.fn a b => (match e with
      | Expr.var x => if envHas env x then preUni env b r (unifySt st a (envGet env x)) else preUni env b r st
      | _ => preUni env b r st)
    | _ => st)

partial def headIs (e : String) (c : String) : Bool :=
  if strLen e < 1 then false else natEq (strByte e 0) (strByte c 0)

partial def dictName (cn : String) (tn : String) : String := "dict_" ++ cn ++ "_" ++ tn

-- 字典参数（类型 #C a）不由调用者传递：记录约束 (#dict:C, a)，并从函数类型中去掉
partial def peelDicts (ft : Ty) (st : TSt) : TyS :=
  match ft with
  | Ty.fn a b => (match a with
    | Ty.con c args => if headIs c "#" then (match args with
        | TyL.cons cv _ => peelDicts b (recC st ("#dict:" ++ strSub c 1 (strLen c)) cv)
        | TyL.nil => TyS.mk ft st)
      else TyS.mk ft st
    | _ => TyS.mk ft st)
  | _ => TyS.mk ft st

partial def inferArgs (env : TEnv) (ds : DL) (fty : Ty) (xs : EL) (st : TSt) : TyS :=
  match xs with
  | EL.nil => TyS.mk fty st
  | EL.cons e r => (match inferArgE env ds fty e st with
    | TyS.mk ta s1 => (match freshTy s1 with
      | TyS.mk rv s2 => inferArgs env ds rv r (unifySt s2 fty (Ty.fn ta rv))))

-- v2.9 lambda 引數：若參數型別已知是函式型別，先把 lambda 參數綁上預期型別再推導本體
partial def inferArgE (env : TEnv) (ds : DL) (fty : Ty) (e : Expr) (st : TSt) : TyS :=
  match e with
  | Expr.lam ps b => (match resolveDeepSt st fty with
    | Ty.fn a _ => (match resolveDeepSt st a with
      | Ty.fn _ _ => (match lamBind env ps st with
        | LamB.mk e2 tys s1 => (match freshTy s1 with
          | TyS.mk rv s2 => (match inferE e2 ds b (unifySt s2 (fnChain tys rv) a) with
            | TyS.mk tb s3 => TyS.mk (fnChain tys tb) (unifySt s3 tb rv))))
      | _ => inferE env ds e st)
    | _ => inferE env ds e st)
  | _ => inferE env ds e st

-- v2.4 二元運算依運算元型別派送：記錄約束 #op:<op>（在運算元之前），解完後改寫
partial def coeSide (st : TSt) (ta : Ty) (tb : Ty) : Nat :=
  match resolveDeepSt st ta with
  | Ty.con x _ => (match resolveDeepSt st tb with
    | Ty.con y _ => if strEq x "Nat" && strEq y "Int" then 1 else if strEq x "Int" && strEq y "Nat" then 2 else 0
    | _ => 0)
  | _ => 0

partial def inferBin (env : TEnv) (ds : DL) (op : String) (a : Expr) (b : Expr) (st : TSt) : TyS :=
  if strEq op "&&" || strEq op "||" then inferBinAs env ds a b tBool tBool tBool st
  else if coeOp op then (match freshTy st with
    | TyS.mk tv s0 => (match inferE env ds a (recC s0 ("#op:" ++ op) tv) with
      | TyS.mk ta s1 => (match freshTy s1 with
        | TyS.mk fl s1b => (match inferE env ds b (recC s1b "#bco" fl) with
          | TyS.mk tb s2 => (match coeSide s2 ta tb with
            | k => TyS.mk (if isCmp op || strEq op "==" || strEq op "!=" then tBool else tv)
                (if k == 0 then unifySt (unifySt (unifySt s2 ta tv) tb tv) fl (Ty.con "N" TyL.nil)
                 else unifySt (unifySt s2 tv tInt) fl (Ty.con (if k == 1 then "L" else "R") TyL.nil)))))))
  else (match freshTy st with
    | TyS.mk tv s0 => (match inferE env ds a (recC s0 ("#op:" ++ op) tv) with
      | TyS.mk ta s1 => (match inferE env ds b (unifySt s1 ta tv) with
        | TyS.mk tb s2 => TyS.mk (if isCmp op || strEq op "==" || strEq op "!=" then tBool else tv) (unifySt s2 tb tv))))

-- v2.7 a[i]!：Array → arrGet；ByteArray → baGet（約束 #idx 的旗標 A/B）
partial def idxArr (env : TEnv) (ds : DL) (te : Ty) (i : Expr) (fl : Ty) (st : TSt) : TyS :=
  match freshTy (unifySt st fl (Ty.con "A" TyL.nil)) with
  | TyS.mk a s1 => (match inferE env ds i (unifySt s1 te (Ty.con "Array" (TyL.cons a TyL.nil))) with
    | TyS.mk ti s2 => TyS.mk a (unifySt s2 ti tNat))

partial def inferPairs (env : TEnv) (ds : DL) (xs : EL) (mvs : TyL) (st : TSt) : TSt :=
  match xs with
  | EL.cons _ (EL.cons v r) => (match mvs with
    | TyL.cons m mr => (match inferE env ds v st with
      | TyS.mk tv s1 => inferPairs env ds r mr (unifySt s1 tv m))
    | TyL.nil => st)
  | _ => st

partial def inferEach (env : TEnv) (ds : DL) (xs : EL) (mvs : TyL) (st : TSt) : TSt :=
  match xs with
  | EL.cons e r => (match mvs with
    | TyL.cons m mr => (match inferE env ds e st with
      | TyS.mk te s1 => inferEach env ds r mr (unifySt s1 te m))
    | TyL.nil => st)
  | EL.nil => st

partial def inferBinAs (env : TEnv) (ds : DL) (a : Expr) (b : Expr) (ta : Ty) (tb : Ty) (tr : Ty) (st : TSt) : TyS :=
  match inferE env ds a st with
  | TyS.mk x s1 => (match inferE env ds b (unifySt s1 x ta) with
    | TyS.mk y s2 => TyS.mk tr (unifySt s2 y tb))

partial def inferArms (env : TEnv) (ds : DL) (ts : Ty) (rv : Ty) (arms : AL) (st : TSt) : TyS :=
  match arms with
  | AL.nil => TyS.mk rv st
  | AL.cons cn vs body rest => (match inferArm env ds ts rv cn vs body st with
    | TyS.mk _ s1 => inferArms env ds ts rv rest s1)

partial def bindScrut (env : TEnv) (vs : SL) (ts : Ty) : TEnv :=
  match vs with
  | SL.nil => env
  | SL.cons v _ => bindIf env v ts

partial def inferArm (env : TEnv) (ds : DL) (ts : Ty) (rv : Ty) (cn : String) (vs : SL) (body : Expr) (st : TSt) : TyS :=
  if strEq cn "#anon" then (match resolveDeepSt st ts with
    | Ty.con tn _ => (match anonCtor ds tn with
      | c => if strEq c "" then TyS.mk rv (errSt st ("型別 " ++ tn ++ " 不能用匿名建構子樣式 ⟨…⟩"))
        else inferArm env ds ts rv c vs body (recC st ("#anonP:" ++ c) anyTy))
    | _ => TyS.mk rv (errSt st "匿名建構子樣式 ⟨…⟩ 需要已知的型別"))
  else if startsWith cn "#dotc:" then (match resolveDeepSt st ts with
    | Ty.con tn _ => (match tn ++ "." ++ strSub cn 6 (strLen cn) with
      | c => if isAny (globalTy ds c) then TyS.mk rv (errSt st ("型別 " ++ tn ++ " 沒有建構子 " ++ strSub cn 6 (strLen cn)))
        else inferArm env ds ts rv c vs body (recC st ("#dotcP:" ++ c) anyTy))
    | _ => TyS.mk rv (errSt st ("前置點樣式 ." ++ strSub cn 6 (strLen cn) ++ " 需要已知的型別")))
  else if strEq cn "_" then (match inferE (bindScrut env vs ts) ds body st with
    | TyS.mk tb s1 => TyS.mk rv (unifySt s1 tb rv))
  else if isAny (globalTy ds cn) then TyS.mk rv (errSt st ("未知的构造子 " ++ cn))
  else (match instScheme (globalTy ds cn) st with
    | TyS.mk ct s1 => (match patBind env ct vs s1 with
      | PBind.mk env2 rt s2 => (match inferE env2 ds body (unifySt s2 rt ts) with
        | TyS.mk tb s3 => TyS.mk rv (unifySt s3 tb rv))))

partial def patBind (env : TEnv) (cty : Ty) (vs : SL) (st : TSt) : PBind :=
  match vs with
  | SL.nil => PBind.mk env cty st
  | SL.cons v r => (match freshTy st with
    | TyS.mk m s1 => (match freshTy s1 with
      | TyS.mk res s2 => (match patBind (bindIf env v m) res r (unifySt s2 cty (Ty.fn m res)) with
        | PBind.mk e3 t3 s3 => PBind.mk e3 t3 s3)))

partial def lamBind (env : TEnv) (ps : SL) (st : TSt) : LamB :=
  match ps with
  | SL.nil => LamB.mk env TyL.nil st
  | SL.cons v r => (match freshTy st with
    | TyS.mk m s1 => (match lamBind (bindIf env v m) r s1 with
      | LamB.mk e2 ts2 s2 => LamB.mk e2 (TyL.cons m ts2) s2))

partial def inferLam (env : TEnv) (ds : DL) (ps : SL) (b : Expr) (st : TSt) : TyS :=
  match lamBind env ps st with
  | LamB.mk e2 tys s1 => (match inferE e2 ds b s1 with
    | TyS.mk tb s2 => TyS.mk (fnChain tys tb) s2)
end

-- 声明检查
partial def finishFn (n : String) (e0 : String) (st : TSt) : TSt :=
  match st with
  | TSt.mk s k e c => if strEq e0 "" then (if strEq e "" then st else TSt.mk s k ("在 " ++ n ++ " 中: " ++ e) c) else st

partial def firstErr (a : String) (b : String) : String := if strEq a "" then b else a

partial def dupSL (l : SL) : Bool :=
  match l with
  | SL.nil => false
  | SL.cons h r => slHas r h || dupSL r

partial def checkFn (ds : DL) (n : String) (ps : SL) (ptys : TyL) (ret : Ty) (body : Expr) (st : TSt) : TSt :=
  match st with
  | TSt.mk s k e0 c =>
    (if dupSL ps then TSt.mk s k (firstErr e0 ("在 " ++ n ++ " 中: 重複的參數")) c
     else (match (if isAny ret then freshTy st else TyS.mk ret st) with
      | TyS.mk rt s1 => (match inferE (bindParams TEnv.nil ps ptys) ds body s1 with
        | TyS.mk tb s2 => finishFn n e0 (unifySt s2 tb rt))))

partial def checkDecls (ds : DL) (cur : DL) (st : TSt) : TSt :=
  match cur with
  | DL.nil => st
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret body => checkDecls ds r (checkFn ds n ps ptys ret body st)
    | _ => checkDecls ds r st)

partial def errOf (st : TSt) : String :=
  match st with
  | TSt.mk _ _ e _ => e

def checkProgram (ds : DL) : String := errOf (checkDecls ds ds (TSt.mk SubL.nil 0 "" CsL.nil))


-- ============ 6d. 类型类的 elaboration ============
-- 1) 展开实例：instD 变成普通的顶层函数 i_<类>_<类型>_<方法>。
-- 2) 检查每个函数时记录方法调用的约束（方法名, 类别变量的类型）。
-- 3) 函数检查完后，用最终替换表解出实例名（按记录的遍历顺序），
--    再按同样的顺序改写 AST：方法名换成实例函数名。
-- 限制：约束的类型必须在该函数内确定；不支持带约束的多态函数（需要字典参数）。

structure RN where
  rst : TSt
  rnm : String
  deriving Inhabited

structure ResAll where
  ast : TSt
  anm : SL
  deriving Inhabited

structure SplitF where
  spt : TyL
  spr : Ty
  deriving Inhabited

structure ED where
  edd : Decl
  eds : TSt
  deriving Inhabited

structure SD where
  sst : TSt
  sdl : DL
  deriving Inhabited

structure RE where
  re : Expr
  rn : SL
  deriving Inhabited

structure RLs where
  rxs : EL
  rns : SL
  deriving Inhabited

structure RAs where
  ras : AL
  rna : SL
  deriving Inhabited

partial def isDictRec (m : String) : Bool := strEq (strSub m 0 6) "#dict:"

partial def genArgIs (args : TyL) (g : String) : Bool :=
  match args with
  | TyL.nil => false
  | TyL.cons h _ => (match h with
    | Ty.gen x => strEq x g
    | _ => false)

-- 在参数列表中找类型为 #cls g 的字典参数名
partial def findDictVar (ps : SL) (ptys : TyL) (cls : String) (g : String) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p pr => (match ptys with
    | TyL.nil => ""
    | TyL.cons t tr => (match t with
      | Ty.con c args => if strEq c ("#" ++ cls) && genArgIs args g then p else findDictVar pr tr cls g
      | _ => findDictVar pr tr cls g))

partial def dictTagOf (cur : DL) (cls : String) (tn : String) : Nat :=
  match cur with
  | DL.nil => 0
  | DL.cons d r => (match d with
    | Decl.funcD nm _ _ _ body => if strEq nm (dictName cls tn) then (match body with
        | Expr.nat v => v
        | _ => 0)
      else dictTagOf r cls tn
    | _ => dictTagOf r cls tn)

-- v2.4 數值型別：UIntN 的位元數（0 表示不是）、與 Nat 同表示的型別
partial def uBits (n : String) : Nat :=
  if strEq n "UInt8" then 8 else if strEq n "UInt16" then 16 else if strEq n "UInt32" then 32
  else if strEq n "UInt64" || strEq n "USize" then 64 else 0

partial def natLike (n : String) : Bool := strEq n "Nat" || strEq n "?"

-- 型別描述字串（runtime 的 eqD/showD 用）；"" 表示不支援
partial def descOf (t : Ty) : String :=
  match t with
  | Ty.con n args => if natLike n || 0 < uBits n then "N"
    else if strEq n "String" then "S" else if strEq n "Bool" then "B" else if strEq n "Float" then "F"
    else if strEq n "Int" then "I" else if strEq n "Char" then "C"
    else if strEq n "Unit" then "U"
    else if strEq n "ByteArray" then "Y"
    else if strEq n "Prod" then (match args with
      | TyL.cons a (TyL.cons b TyL.nil) => (match descOf a with
        | da => (match descOf b with
          | db => if strEq da "" || strEq db "" then "" else "P" ++ da ++ db))
      | _ => "")
    else if strEq n "List" || strEq n "Array" || strEq n "Option" then (match args with
      | TyL.cons a TyL.nil => (match descOf a with
        | d => if strEq d "" then "" else strSub n 0 1 ++ d)
      | _ => "")
    else ""
  | Ty.mv _ => "N"
  | _ => ""

-- v2.9 BEq 字典：值是一個「兩參數比較函式」的閉包（$F:函式名 或 $D:型別描述給 eqD）
partial def beqEntry (ds : DL) (t : Ty) : String :=
  match t with
  | Ty.con tn _ => if instExists ds (instNameFor "BEq" tn "beq") then "$F:" ++ instNameFor "BEq" tn "beq"
    else if !(isAny (globalTy ds (tn ++ ".beq"))) then "$F:" ++ tn ++ ".beq"
    else if !(strEq (descOf t) "") then "$D:" ++ descOf t
    else if strEq tn "List" || strEq tn "Array" || strEq tn "Option" then (match t with
      | Ty.con _ (TyL.cons a TyL.nil) => (match beqEntry ds a with
        | en => if strEq en "" then "" else "$" ++ strSub tn 0 1 ++ ":" ++ en)
      | _ => "")
    else ""
  | _ => ""

-- v2.9 由 beqEntry 的描述產生比較式：$F:函式、$D:描述子、$L:/$A:/$O: 容器（元素比較遞迴產生）
mutual
partial def beqApply (e : String) (a : Expr) (b : Expr) : Expr :=
  if startsWith e "$F:" then Expr.call (strSub e 3 (strLen e)) (EL.cons a (EL.cons b EL.nil))
  else if startsWith e "$D:" then Expr.call "eqD" (EL.cons (Expr.str (strSub e 3 (strLen e))) (EL.cons a (EL.cons b EL.nil)))
  else (match (if startsWith e "$L:" then "List.beqBy" else if startsWith e "$A:" then "Array.beqBy" else "Option.beqBy") with
    | fn => Expr.call fn (EL.cons (beqLam (strSub e 3 (strLen e))) (EL.cons a (EL.cons b EL.nil))))

partial def beqLam (e : String) : Expr :=
  Expr.lam (SL.cons "_bq_x" (SL.cons "_bq_y" SL.nil)) (beqApply e (Expr.var "_bq_x") (Expr.var "_bq_y"))
end

-- v2.10 內建型別的 Ord 字典：一個「小於」比較函式（prelude 的 [Ord a] 函式用，例如 xs.mergeSort）
partial def ordEntry (tn : String) : String :=
  if natLike tn || 0 < uBits tn || strEq tn "Char" then "$F:ordLtN"
  else if strEq tn "String" then "$F:strLt"
  else if strEq tn "Int" then "$F:ordLtI"
  else if strEq tn "Float" then "$F:ordLtF"
  else ""

partial def resolveDictRec (ds : DL) (ps : SL) (ptys : TyL) (st : TSt) (cls : String) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con tn targs => if strEq cls "Ord" && !(strEq (ordEntry tn) "") then RN.mk st (ordEntry tn)
    else if strEq cls "BEq" && natEq (dictTagOf ds cls tn) 0 then (match beqEntry ds (Ty.con tn targs) with
      | en => if strEq en "" then RN.mk (errSt st ("没有实例: BEq " ++ tn)) "" else RN.mk st en)
    else (match dictTagOf ds cls tn with
    | v => if natEq v 0 then RN.mk (errSt st ("没有实例: " ++ cls ++ " " ++ tn)) "" else RN.mk st ("#" ++ natToStr v))
  | Ty.gen g => (match findDictVar ps ptys cls g with
    | v => if strEq v "" then RN.mk (errSt st ("需要约束 " ++ cls ++ " " ++ g)) "" else RN.mk st ("@" ++ v))
  | Ty.mv _ => RN.mk (errSt st ("无法确定约束 " ++ cls ++ " 的类型")) ""
  | _ => RN.mk (errSt st ("约束类型错误: " ++ cls)) ""

-- v2.4 structure 字面值：由期望型別決定結構；不知道時找欄位集合完全相同的唯一結構
partial def splitComma (s : String) (i : Nat) (st : Nat) : SL :=
  if !(i < strLen s) then (if st < i then SL.cons (strSub s st i) SL.nil else SL.nil)
  else if natEq (strByte s i) 44 then SL.cons (strSub s st i) (splitComma s (i + 1) (i + 1))
  else splitComma s (i + 1) st

partial def slSubset (a : SL) (b : SL) : Bool :=
  match a with
  | SL.nil => true
  | SL.cons h r => slHas b h && slSubset r b

partial def endsWithS (s : String) (p : String) : Bool :=
  strLen p <= strLen s && strEq (strSub s (strLen s - strLen p) (strLen s)) p

-- v2.11 沒給值的欄位都有預設值
partial def dfltCover (ds : DL) (sn : String) (fs : SL) (names : SL) : Bool :=
  match fs with
  | SL.nil => true
  | SL.cons f r => (slHas names f || !(isAny (globalTy ds (sn ++ "." ++ f ++ "._dflt")))) && dfltCover ds sn r names

partial def structByFields (ds : DL) (names : SL) (acc : SL) : SL :=
  match ds with
  | DL.nil => acc
  | DL.cons d r => (match d with
    | Decl.structD n fs _ _ => if !(endsWithS n "_st") && slSubset names fs && (slSubset fs names || dfltCover ds n fs names) then structByFields r names (SL.cons n acc) else structByFields r names acc
    | _ => structByFields r names acc)

partial def structFields (ds : DL) (n : String) : SL :=
  match ds with
  | DL.nil => SL.nil
  | DL.cons d r => (match d with
    | Decl.structD m fs _ _ => if strEq m n then fs else structFields r n
    | _ => structFields r n)

partial def isStructName (ds : DL) (n : String) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.structD m _ _ _ => strEq m n || isStructName r n
    | _ => isStructName r n)

partial def unifyFields (ds : DL) (t : Ty) (names : SL) (mvs : TyL) (st : TSt) : TSt :=
  match names with
  | SL.nil => st
  | SL.cons f fr => (match mvs with
    | TyL.cons m mr => unifyFields ds t fr mr (unifySt st m (fieldTyAt ds t f))
    | TyL.nil => st)

partial def mkCheck (ds : DL) (st : TSt) (isWith : Bool) (t : Ty) (names : SL) (mvs : TyL) : RN :=
  match tyHead t with
  | sn => if !(slSubset names (structFields ds sn)) then RN.mk (errSt st ("結構 " ++ sn ++ " 沒有這些欄位")) ""
    else if !isWith && !(slSubset (structFields ds sn) names) && !(dfltCover ds sn (structFields ds sn) names) then RN.mk (errSt st ("結構 " ++ sn ++ " 的欄位沒有全部給值")) ""
    else RN.mk (unifyFields ds t names mvs st) ((if isWith then "#with:" else "#mk:") ++ sn)

partial def resolveMk (ds : DL) (st : TSt) (isWith : Bool) (nmS : String) (cv : Ty) : RN :=
  match cv with
  | Ty.con _ (TyL.cons r mvs) => (match resolveDeepSt st r with
    | Ty.con sn sargs => if isStructName ds sn then mkCheck ds st isWith (Ty.con sn sargs) (splitComma nmS 0 0) mvs
      else RN.mk (errSt st ("型別 " ++ sn ++ " 不是 structure")) ""
    | Ty.mv _ => if isWith then RN.mk (errSt st "{ .. with .. } 需要已知的結構型別") ""
      else (match structByFields ds (splitComma nmS 0 0) SL.nil with
        | SL.cons sn SL.nil => (match instScheme (Ty.con sn (paramsTy (structParams ds sn))) st with
          | TyS.mk tsn s1 => mkCheck ds (unifySt s1 r tsn) false tsn (splitComma nmS 0 0) mvs)
        | _ => RN.mk (errSt st "無法確定 structure 字面值的型別，請加上型別標註") "")
    | t => RN.mk (errSt st ("型別 " ++ showTy t ++ " 不是 structure")) "")
  | _ => RN.mk st ""

partial def resolveLit (st : TSt) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con n _ => if natLike n then RN.mk st "#lit:N"
    else if 0 < uBits n then RN.mk st ("#lit:U" ++ natToStr (uBits n))
    else if strEq n "Float" then RN.mk st "#lit:F"
    else if strEq n "Int" then RN.mk st "#lit:I"
    else RN.mk (errSt st ("數字字面值的型別不能是 " ++ n)) ""
  | Ty.mv _ => RN.mk st "#lit:N"
  | t => RN.mk (errSt st ("數字字面值的型別不能是 " ++ showTy t)) ""

partial def arithCode (op : String) : String :=
  if strEq op "+" then "0" else if strEq op "-" then "1" else if strEq op "*" then "2" else if strEq op "/" then "3"
  else if strEq op "%" then "4" else if strEq op "&&&" then "5" else if strEq op "|||" then "6" else if strEq op "^^^" then "7"
  else if strEq op "<<<" then "8" else "9"

partial def arithCodeC (op : String) : String :=
  if strEq op "&&&" then "5" else if strEq op "|||" then "6" else if strEq op "^^^" then "7" else if strEq op "<<<" then "8" else "9"

partial def isBitOp (op : String) : Bool :=
  strEq op "&&&" || strEq op "|||" || strEq op "^^^" || strEq op "<<<" || strEq op ">>>"

partial def opErr (st : TSt) (op : String) (n : String) : RN := RN.mk (errSt st ("運算 " ++ op ++ " 不支援型別 " ++ n)) ""

-- 目標編碼："" 保留原運算；"!" 開頭取反、"~" 交換運算元；名稱後接 "|n|n"（Nat 前置參數）或 "$s"（字串前置參數）
-- v2.9 使用者 instance（Add／Sub／Mul／Div／Mod）提供的算術運算子
partial def opClass (op : String) : String :=
  if strEq op "+" then "Add" else if strEq op "-" then "Sub" else if strEq op "*" then "Mul"
  else if strEq op "/" then "Div" else if strEq op "%" then "Mod" else ""

partial def opMeth (op : String) : String :=
  if strEq op "+" then "add" else if strEq op "-" then "sub" else if strEq op "*" then "mul"
  else if strEq op "/" then "div" else if strEq op "%" then "mod" else ""

partial def opFor (ds : DL) (st : TSt) (op : String) (n : String) (t : Ty) : RN :=
  if strEq op "++" then (if strEq n "String" || natLike n then RN.mk st "#op:"
    else if strEq n "List" then RN.mk st "#op:List.append"
    else if strEq n "Array" then RN.mk st "#op:Array.append"
    else if strEq n "ByteArray" then RN.mk st "#op:baAppend"
    else if instExists ds (instNameFor "Append" n "append") then RN.mk st ("#op:" ++ instNameFor "Append" n "append")
    else opErr st op n)
  else if strEq op "==" || strEq op "!=" then (match (if strEq op "!=" then "!" else "") with
    | ng => if natLike n || 0 < uBits n || strEq n "Bool" then RN.mk st "#op:"
      else if strEq n "String" then RN.mk st ("#op:" ++ ng ++ "strEq")
      else if strEq n "Int" then RN.mk st ("#op:" ++ ng ++ "iCmp|2")
      else if strEq n "Char" then RN.mk st "#op:"
      else if strEq n "Float" then RN.mk st ("#op:" ++ ng ++ "fCmp|2")
      else if instExists ds (instNameFor "BEq" n "beq") then RN.mk st ("#op:" ++ ng ++ instNameFor "BEq" n "beq")
      else if !(isAny (globalTy ds (n ++ ".beq"))) then RN.mk st ("#op:" ++ ng ++ n ++ ".beq")
      else if !(strEq (descOf t) "") then RN.mk st ("#op:" ++ ng ++ "eqD$" ++ descOf t)
      else if !(strEq (beqEntry ds t) "") then RN.mk st ("#op:" ++ ng ++ "%" ++ beqEntry ds t)
      else opErr st op n)
  else if isCmp op then (if natLike n || 0 < uBits n then RN.mk st "#op:"
    else if strEq n "Float" then RN.mk st (if strEq op "<" then "#op:fCmp|0" else if strEq op "<=" then "#op:fCmp|1" else if strEq op ">" then "#op:~fCmp|0" else "#op:~fCmp|1")
    else if strEq n "Int" then RN.mk st (if strEq op "<" then "#op:iCmp|0" else if strEq op "<=" then "#op:iCmp|1" else if strEq op ">" then "#op:~iCmp|0" else "#op:~iCmp|1")
    else if strEq n "Char" then RN.mk st "#op:"
    else if strEq n "String" then RN.mk st (if strEq op "<" then "#op:strLt" else if strEq op ">" then "#op:~strLt" else if strEq op "<=" then "#op:!~strLt" else "#op:!strLt")
    else opErr st op n)
  else if natLike n then RN.mk st "#op:"
  else if 0 < uBits n then RN.mk st ("#op:uArith|" ++ arithCode op ++ "|" ++ natToStr (uBits n))
  else if strEq n "Float" && !(strEq op "%") && !(isBitOp op) then RN.mk st ("#op:fArith|" ++ arithCode op)
  else if strEq n "Int" && !(isBitOp op) then RN.mk st ("#op:iArith|" ++ arithCode op)
  else if !(strEq (opClass op) "") && instExists ds (instNameFor (opClass op) n (opMeth op)) then RN.mk st ("#op:" ++ instNameFor (opClass op) n (opMeth op))
  else opErr st op n

partial def resolveOp (ds : DL) (ps : SL) (ptys : TyL) (st : TSt) (op : String) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con n args => opFor ds st op n (Ty.con n args)
  | Ty.gen g => if strEq op "==" || strEq op "!=" then (match findDictVar ps ptys "BEq" g with
      | v => if strEq v "" then RN.mk st "#op:" else RN.mk st ("#op:" ++ (if strEq op "!=" then "!" else "") ++ "@" ++ v))
    else if isCmp op then (match findDictVar ps ptys "Ord" g with
      | v => if strEq v "" then RN.mk st "#op:" else RN.mk st ("#op:" ++ (if strEq op "<" then "" else if strEq op ">" then "~" else if strEq op "<=" then "!~" else "!") ++ "@" ++ v))
    else RN.mk st "#op:"
  | Ty.fn _ _ => opErr st op "函數"
  | _ => RN.mk st "#op:"

-- 預設化：未定型的數字字面值與算術運算 → Nat，`++` → String（在解約束之前、依記錄順序）
-- v2.5 負號與 (e : Int) 的未定型變數先預設成 Int（要在 #lit → Nat 之前）
partial def defaultNeg (st : TSt) (cs : CsL) : TSt :=
  match cs with
  | CsL.nil => st
  | CsL.cons m cv r => (match defaultNeg st r with
    | s1 => if strEq m "#neg" || strEq m "#coeI" then (match resolveDeepSt s1 cv with
        | Ty.mv _ => unifySt s1 cv tInt
        | _ => s1)
      else s1)

partial def defaultCs0 (st : TSt) (cs : CsL) : TSt :=
  match cs with
  | CsL.nil => st
  | CsL.cons m cv r => (match defaultCs0 st r with
    | s1 => if strEq m "#lit" || (startsWith m "#op:" && !(strEq m "#op:++")) then (match resolveDeepSt s1 cv with
        | Ty.mv _ => unifySt s1 cv tNat
        | _ => s1)
      else if strEq m "#op:++" then (match resolveDeepSt s1 cv with
        | Ty.mv _ => unifySt s1 cv tStr
        | _ => s1)
      else s1)


-- v2.3 toString 依引數型別分派：Nat → rt_natToStr、String → 原值、Bool → Bool.toString
partial def resolveTs (ds : DL) (st : TSt) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con n args => if natLike n || 0 < uBits n then RN.mk st "#ts:toString"
    else if strEq n "String" then RN.mk st "#ts:#id"
    else if strEq n "Bool" then RN.mk st "#ts:Bool.toString"
    else if strEq n "Float" then RN.mk st "#ts:Float.toString"
    else if strEq n "Int" then RN.mk st "#ts:Int.toString"
    else if strEq n "Char" then RN.mk st "#ts:Char.toString"
    else if instExists ds (instNameFor "ToString" n "toString") then RN.mk st ("#ts:" ++ instNameFor "ToString" n "toString")
    else if !(isAny (globalTy ds (n ++ ".toString"))) then RN.mk st ("#ts:" ++ n ++ ".toString")
    else if !(strEq (descOf (Ty.con n args)) "") then RN.mk st ("#ts:showD$" ++ descOf (Ty.con n args))
    else RN.mk (errSt st ("toString 尚不支援型別 " ++ n)) ""
  | Ty.mv _ => RN.mk st "#ts:toString"
  | t => RN.mk (errSt st ("toString 尚不支援型別 " ++ showTy t)) ""

-- v2.5 匿名建構子：structure 的 T.mk，或只有一個建構子的 inductive
partial def tylLen (ts : TyL) : Nat :=
  match ts with
  | TyL.nil => 0
  | TyL.cons _ r => 1 + tylLen r

partial def resolveAnon (ds : DL) (st : TSt) (cv : Ty) : RN :=
  match cv with
  | Ty.con _ (TyL.cons r mvs) => (match resolveDeepSt st r with
    | Ty.con tn _ => (match anonCtor ds tn with
      | c => if strEq c "" then RN.mk (errSt st ("型別 " ++ tn ++ " 不能用匿名建構子 ⟨…⟩")) ""
        else (match instScheme (globalTy ds c) st with
          | TyS.mk ft s1 => if natEq (tyArity ft) (tylLen mvs) then RN.mk (unifySt s1 ft (fnChain mvs r)) ("#anon:" ++ c)
            else RN.mk (errSt st ("匿名建構子 ⟨…⟩ 的引數個數不符：" ++ c ++ " 需要 " ++ natToStr (tyArity ft) ++ " 個")) ""))
    | _ => RN.mk (errSt st "匿名建構子 ⟨…⟩ 需要已知的型別，請加上型別標註") "")
  | _ => RN.mk st ""

-- v2.6 前置點 .c args：依預期型別 T 換成 T.c（名稱前綴 "#dotc:"，長度 6）
partial def resolveDotc (ds : DL) (st : TSt) (nm : String) (cv : Ty) : RN :=
  match cv with
  | Ty.con _ (TyL.cons r mvs) => (match resolveDeepSt st r with
    | Ty.con tn _ => (match tn ++ "." ++ nm with
      | c => if isAny (globalTy ds c) then RN.mk (errSt st ("型別 " ++ tn ++ " 沒有 ." ++ nm)) ""
        else (match instScheme (globalTy ds c) st with
          | TyS.mk ft s1 => if natEq (tyArity ft) (tylLen mvs) then RN.mk (unifySt s1 ft (fnChain mvs r)) ("#dotc:" ++ c)
            else if !(isAny (globalTy ds (c ++ "_" ++ natToStr (tylLen mvs)))) then resolveDotc ds st (nm ++ "_" ++ natToStr (tylLen mvs)) cv
            else RN.mk (errSt st ("." ++ nm ++ " 的引數個數不符：" ++ c ++ " 需要 " ++ natToStr (tyArity ft) ++ " 個")) ""))
    | _ => RN.mk (errSt st ("前置點 ." ++ nm ++ " 需要已知的型別，請加上型別標註")) "")
  | _ => RN.mk st ""

-- v2.5 負號：Float → Float.neg、Int → Int.neg（名稱前綴 "#neg:"，長度 5）
partial def resolveNeg (st : TSt) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con n _ => if strEq n "Float" then RN.mk st "#neg:Float.neg"
    else if strEq n "Int" then RN.mk st "#neg:Int.neg"
    else RN.mk (errSt st ("負號 - 不支援型別 " ++ n)) ""
  | Ty.mv _ => RN.mk (unifySt st cv tInt) "#neg:Int.neg"
  | t => RN.mk (errSt st ("負號 - 不支援型別 " ++ showTy t)) ""

-- v2.5 (e : Int)：Nat 自動轉成 Int（名稱前綴 "#coe:"，長度 5）
partial def resolveCoeI (st : TSt) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con n _ => if strEq n "Nat" then RN.mk st "#coe:Int.ofNat"
    else if strEq n "Int" then RN.mk st "#coe:"
    else RN.mk (errSt st ("型別 " ++ n ++ " 無法轉成 Int")) ""
  | Ty.mv _ => RN.mk (unifySt st cv tInt) "#coe:"
  | t => RN.mk (errSt st ("型別 " ++ showTy t ++ " 無法轉成 Int")) ""

partial def resolveFldP (ds : DL) (st : TSt) (x : String) (cv : Ty) : RN :=
  match resolveDeepSt st cv with
  | Ty.con _ tl => (match tl with
    | TyL.cons ht rest => (match fldDefault ds (fldTarget ds ht (fldField x)) (tylLen rest) with
      | tgt => if strEq tgt "!" then RN.mk (errSt st ("欄位記法 " ++ x ++ " 需要已知的型別")) ""
        else if strEq tgt "?" then RN.mk (errSt st ("無法解析欄位記法 " ++ x ++ "（型別 " ++ showTy ht ++ "）")) ""
        else if strEq tgt "" then RN.mk (unifySt st (fieldTyAt ds ht (fldField x)) (fnChain (initTys rest) (lastTy rest))) ("#fld:" ++ x ++ "=" ++ projTag ds ht (fldField x))
        else if 0 < dictCountTys (funcPtysOf ds tgt) then RN.mk (errSt st ("欄位記法 " ++ x ++ " 的目標需要型別類別實例，請標註 " ++ headOf x ++ " 的型別")) ""
        else (match instScheme (globalTy ds tgt) st with
          | TyS.mk ft s1 => (match recvIdx ft (tyHead ht) 0 with
            | k => RN.mk (unifySt s1 ft (fnChain (insertTy (initTys rest) k ht) (lastTy rest))) ("#fld:" ++ x ++ "=" ++ tgt ++ "@" ++ natToStr k))))
    | TyL.nil => RN.mk st "")
  | _ => RN.mk st ""


partial def tstErr (st : TSt) : String :=
  match st with
  | TSt.mk _ _ e _ => e

-- v2.5 型別已知的匿名建構子先統一欄位型別（讓 ⟨1, 2⟩ 的字面值取得欄位型別，而不是預設成 Nat）
partial def preAnon (ds : DL) (st : TSt) (cs : CsL) : TSt :=
  match cs with
  | CsL.nil => st
  | CsL.cons m cv r => (match preAnon ds st r with
    | s1 => if strEq m "#anon" || startsWith m "#dotc:" then (match cv with
        | Ty.con _ (TyL.cons rt _) => (match resolveDeepSt s1 rt with
          | Ty.con _ _ => (match (if strEq m "#anon" then resolveAnon ds s1 cv else resolveDotc ds s1 (strSub m 6 (strLen m)) cv) with
            | RN.mk s2 _ => s2)
          | _ => s1)
        | _ => s1)
      else if startsWith m "#mk:" || startsWith m "#with:" then (match resolveMk ds s1 (startsWith m "#with:") (strSub m (if startsWith m "#mk:" then 4 else 6) (strLen m)) cv with
        | RN.mk s2 _ => if strEq (tstErr s2) (tstErr s1) then s2 else s1)
      else s1)

partial def defaultCs (ds : DL) (st : TSt) (cs : CsL) : TSt := defaultCs0 (preAnon ds (defaultNeg st cs) cs) cs

partial def resolvePure (st : TSt) (cv : Ty) : RN :=
  match cv with
  | Ty.con _ (TyL.cons r (TyL.cons tx TyL.nil)) => (match resolveDeepSt st r with
    | Ty.con h args => (match tyHead (resolveDeepSt st tx) with
      | hx => if strEq h "Option" && !(strEq hx "Option") then (match args with
          | TyL.cons t _ => RN.mk (unifySt st t tx) "#pure:Option.some"
          | _ => RN.mk st "#pure:")
        else if strEq h "Except" && !(strEq hx "Except") then (match args with
          | TyL.cons _ (TyL.cons t _) => RN.mk (unifySt st t tx) "#pure:Except.ok"
          | _ => RN.mk st "#pure:")
        else RN.mk (unifySt st r tx) "#pure:")
    | _ => RN.mk (unifySt st r tx) "#pure:")
  | _ => RN.mk st "#pure:"

partial def resolveBindM (st : TSt) (cv : Ty) : RN :=
  match cv with
  | Ty.con _ (TyL.cons te (TyL.cons a TyL.nil)) => (match resolveDeepSt st te with
    | Ty.con h args => if strEq h "Option" then RN.mk (unifySt st te (Ty.con "Option" (TyL.cons a TyL.nil))) "#bindM:O"
      else if strEq h "Except" then (match args with
        | TyL.cons ee _ => RN.mk (unifySt st te (Ty.con "Except" (TyL.cons ee (TyL.cons a TyL.nil)))) "#bindM:E"
        | _ => RN.mk (errSt st "← 的 Except 型別不完整") "")
      else RN.mk (errSt st ("← 不支援型別 " ++ h ++ "（只支援 Option、Except）")) ""
    | _ => RN.mk (errSt st "無法確定 ← 的單子型別") "")
  | _ => RN.mk st ""

partial def resolveOne (ds : DL) (ps : SL) (ptys : TyL) (st : TSt) (m : String) (cv : Ty) : RN :=
  if strEq m "#gdv" then RN.mk st m
  else if strEq m "#ts" then resolveTs ds st cv
  else if strEq m "#pure" then resolvePure st cv
  else if strEq m "#bindM" then resolveBindM st cv
  else if strEq m "#bco" then RN.mk st ("#bco:" ++ tyHead (resolveDeepSt st cv))
  else if startsWith m "#tyd:" then RN.mk st (match tyHead (resolveDeepSt st cv) with
    | h => "#tyd:" ++ (if strEq h "Int" then "Int." else if strEq h "Float" then "Float." else "Nat.") ++ strSub m 5 (strLen m))
  else if strEq m "#pow" then RN.mk st (match tyHead (resolveDeepSt st cv) with
    | h => if strEq h "I" then "#pow:Int.pow" else if strEq h "F" then "#pow:Float.pow" else "#pow:Nat.pow")
  else if strEq m "#idx" then RN.mk st (match tyHead (resolveDeepSt st cv) with
    | h => if strEq h "B" then "#idx:baGet" else if strEq h "L" then "#idx:List.get!" else "#idx:arrGet")
  else if strEq m "#lit" then resolveLit st cv
  else if strEq m "#neg" then resolveNeg st cv
  else if strEq m "#anon" then resolveAnon ds st cv
  else if startsWith m "#anonP:" || startsWith m "#dotcP:" then RN.mk st m
  else if startsWith m "#dotc:" then resolveDotc ds st (strSub m 6 (strLen m)) cv
  else if strEq m "#coeI" then resolveCoeI st cv
  else if startsWith m "#mk:" then resolveMk ds st false (strSub m 4 (strLen m)) cv
  else if startsWith m "#with:" then resolveMk ds st true (strSub m 6 (strLen m)) cv
  else if startsWith m "#op:" then resolveOp ds ps ptys st (strSub m 4 (strLen m)) cv
  else if startsWith m "#fldE:" then RN.mk st ("#fld:" ++ strSub m 6 (strLen m))
  else if startsWith m "#fldP:" then resolveFldP ds st (strSub m 6 (strLen m)) cv
  else if isDictRec m then resolveDictRec ds ps ptys st (strSub m 6 (strLen m)) cv
  else (match resolveDeepSt st cv with
    | Ty.con tn _ => (match instNameFor (methodClassOf ds m) tn m with
      | nm => if instExists ds nm then RN.mk st nm else RN.mk (errSt st ("没有实例: " ++ methodClassOf ds m ++ " " ++ tn)) "")
    | Ty.mv _ => RN.mk (errSt st ("无法确定方法 " ++ m ++ " 所需实例的类型")) ""
    | Ty.gen g => (match findDictVar ps ptys (methodClassOf ds m) g with
      | v => if strEq v "" then RN.mk (errSt st ("需要约束 " ++ methodClassOf ds m ++ " " ++ g)) "" else RN.mk st ("@" ++ v))
    | Ty.fn _ _ => RN.mk (errSt st ("函数类型没有实例: " ++ m)) "")

-- 约束列表是"最新在前"，逐个消费并 cons 到 acc 上，得到"最旧在前"的名字列表
-- v2.11 約束解析順序：CsL 是新記錄的在前，所以 x.f 常常比決定 x 型別的約束先解析
-- （例如 let q := acc.map (fun p => p.1) 中，p.1 比 acc.map 先解析）。
-- 型別還未知的欄位記法先延後（名稱位置放 "#dfr:k"），整輪做完再依記錄順序重試，直到沒有進展。
partial def fldPending (ds : DL) (st : TSt) (m : String) (cv : Ty) : Bool :=
  startsWith m "#fldP:" && (match resolveDeepSt st cv with
    | Ty.con _ (TyL.cons ht _) => strEq (fldTarget ds (resolveDeepSt st ht) (fldField (strSub m 6 (strLen m)))) "!"
    | _ => false)

structure DfR where
  dst : TSt
  dn : SL
  lf : CsL
  pg : Bool
  deriving Inhabited

partial def barIdx (s : String) (i : Nat) : Nat :=
  if i < strLen s then (if natEq (strByte s i) 124 then i else barIdx s (i + 1)) else i

partial def dfrKey (m : String) : String := "#dfr:" ++ strSub m 0 (barIdx m 0)

partial def dfrM (m : String) : String := strSub m (barIdx m 0 + 1) (strLen m)

partial def revCs (cs : CsL) (acc : CsL) : CsL :=
  match cs with
  | CsL.nil => acc
  | CsL.cons m cv r => revCs r (CsL.cons m cv acc)

partial def dfrPass (ds : DL) (ps : SL) (ptys : TyL) (force : Bool) (dfr : CsL) (r : DfR) : DfR :=
  match dfr with
  | CsL.nil => r
  | CsL.cons m cv rest => (match r with
    | DfR.mk st dn lf pg => if !force && fldPending ds st (dfrM m) cv then dfrPass ds ps ptys force rest (DfR.mk st dn (CsL.cons m cv lf) pg)
        else (match resolveOne ds ps ptys st (dfrM m) cv with
          | RN.mk st2 nm => dfrPass ds ps ptys force rest (DfR.mk st2 (SL.cons (dfrKey m) (SL.cons nm dn)) lf true)))

partial def dfrLoop (ds : DL) (ps : SL) (ptys : TyL) (dfr : CsL) (r : DfR) : DfR :=
  match dfr with
  | CsL.nil => r
  | _ => (match r with
    | DfR.mk st0 done0 _ _ => (match dfrPass ds ps ptys false dfr (DfR.mk st0 done0 CsL.nil false) with
      | DfR.mk st dn lf pg => if pg then dfrLoop ds ps ptys (revCs lf CsL.nil) (DfR.mk st dn CsL.nil false)
        else dfrPass ds ps ptys true (revCs lf CsL.nil) (DfR.mk st dn CsL.nil false)))

partial def dfrLook (dn : SL) (k : String) : String :=
  match dn with
  | SL.cons a (SL.cons b r) => if strEq a k then b else dfrLook r k
  | _ => k

partial def dfrSubst (dn : SL) (ns : SL) : SL :=
  match ns with
  | SL.nil => SL.nil
  | SL.cons h r => SL.cons (if startsWith h "#dfr:" then dfrLook dn h else h) (dfrSubst dn r)

partial def resolveCsD (ds : DL) (ps : SL) (ptys : TyL) (st : TSt) (cs : CsL) (acc : SL) (dfr : CsL) (k : Nat) : ResAll :=
  match cs with
  | CsL.nil => (match dfr with
    | CsL.nil => ResAll.mk st acc
    | _ => (match dfrLoop ds ps ptys dfr (DfR.mk st SL.nil CsL.nil false) with
      | DfR.mk st2 dn _ _ => ResAll.mk st2 (dfrSubst dn acc)))
  | CsL.cons m cv r => if fldPending ds st m cv then resolveCsD ds ps ptys st r (SL.cons ("#dfr:" ++ natToStr k) acc) (CsL.cons (natToStr k ++ "|" ++ m) cv dfr) (k + 1)
      else (match resolveOne ds ps ptys st m cv with
        | RN.mk st2 nm => resolveCsD ds ps ptys st2 r (SL.cons nm acc) dfr k)

partial def resolveCs (ds : DL) (ps : SL) (ptys : TyL) (st : TSt) (cs : CsL) (acc : SL) : ResAll :=
  resolveCsD ds ps ptys st cs acc CsL.nil 0

partial def natOfStr0 (s : String) (i : Nat) (acc : Nat) : Nat :=
  if i < strLen s then natOfStr0 s (i + 1) (acc * 10 + (strByte s i - 48)) else acc

partial def appendEL0 (a : EL) (b : EL) : EL :=
  match a with
  | EL.nil => b
  | EL.cons h r => EL.cons h (appendEL0 r b)

partial def pow2 (n : Nat) : Nat := if natEq n 0 then 1 else 2 * pow2 (n - 1)

partial def litAs (k : Nat) (kind : String) : Expr :=
  if strEq kind "F" then Expr.call ("#F:" ++ natToStr k ++ ".0") EL.nil
  else if headIs kind "U" then Expr.nat (k % pow2 (natOfStr0 (strSub kind 1 (strLen kind)) 0 0))
  else if strEq kind "I" && !(k < 2147483648) then Expr.call "iOfNat" (EL.cons (Expr.nat k) EL.nil)
  else Expr.nat k

partial def scanTo (s : String) (i : Nat) : Nat :=
  if !(i < strLen s) then i
  else if natEq (strByte s i) 124 || natEq (strByte s i) 36 then i
  else scanTo s (i + 1)

-- "|3|8" → [3, 8]
partial def natArgs (s : String) (i : Nat) : EL :=
  if !(i < strLen s) then EL.nil
  else (match scanTo s (i + 1) with
    | j => EL.cons (Expr.nat (natOfStr0 (strSub s (i + 1) j) 0 0)) (natArgs s j))

partial def buildOp (op : String) (tgt : String) (a : Expr) (b : Expr) : Expr :=
  if strEq tgt "" then Expr.bin op a b
  else if headIs tgt "!" then Expr.bnot (buildOp op (strSub tgt 1 (strLen tgt)) a b)
  else if headIs tgt "~" then buildOp op (strSub tgt 1 (strLen tgt)) b a
  else if headIs tgt "@" then Expr.call (strSub tgt 1 (strLen tgt)) (EL.cons a (EL.cons b EL.nil))
  else if headIs tgt "%" then beqApply (strSub tgt 1 (strLen tgt)) a b
  else (match scanTo tgt 0 with
    | j => (match (if j < strLen tgt && natEq (strByte tgt j) 36 then EL.cons (Expr.str (strSub tgt (j + 1) (strLen tgt))) EL.nil else natArgs tgt j) with
      | pre => Expr.call (strSub tgt 0 j) (appendEL0 pre (EL.cons a (EL.cons b EL.nil)))))

partial def pairGet (xs : EL) (f : String) : EL :=
  match xs with
  | EL.cons (Expr.str n) (EL.cons v r) => if strEq n f then EL.cons v EL.nil else pairGet r f
  | _ => EL.nil

partial def mkArgs (fs : SL) (xs : EL) : EL :=
  match fs with
  | SL.nil => EL.nil
  | SL.cons f r => (match pairGet xs f with
    | EL.cons v _ => EL.cons v (mkArgs r xs)
    | EL.nil => EL.cons (Expr.var ("_wf_" ++ f)) (mkArgs r xs))

partial def mkArgsD (sn : String) (fs : SL) (xs : EL) : EL :=
  match fs with
  | SL.nil => EL.nil
  | SL.cons f r => (match pairGet xs f with
    | EL.cons v _ => EL.cons v (mkArgsD sn r xs)
    | EL.nil => EL.cons (Expr.var (sn ++ "." ++ f ++ "._dflt")) (mkArgsD sn r xs))

partial def wfVars (fs : SL) : SL :=
  match fs with
  | SL.nil => SL.nil
  | SL.cons f r => SL.cons ("_wf_" ++ f) (wfVars r)

partial def buildMk (ds : DL) (f : String) (sn : String) (xs : EL) : Expr :=
  if strEq f "#mk" then Expr.call (sn ++ ".mk") (mkArgsD sn (structFields ds sn) xs)
  else (match xs with
    | EL.cons b rest => Expr.mat b (AL.cons (sn ++ ".mk") (wfVars (structFields ds sn)) (Expr.call (sn ++ ".mk") (mkArgs (structFields ds sn) rest)) AL.nil)
    | EL.nil => Expr.nat 0)

structure DA where
  dxs : EL
  dns : SL
  deriving Inhabited

mutual
partial def rwE (ds : DL) (e : Expr) (ns : SL) : RE :=
  match e with
  | Expr.var m => if nsGdv ns then rwCall ds m EL.nil (slTail ns)
    else if nsFld ns m then rwFld ds m EL.nil ns
    else if isAny (globalTy ds m) && !(strEq (classQM ds m) "") then rwE ds (Expr.var (classQM ds m)) ns
    else if isMethod ds m then (match ns with
    | SL.cons nm rest => if headIs nm "@"
        then RE.mk (Expr.call (dispName ds m) (EL.cons (Expr.var (strSub nm 1 (strLen nm))) EL.nil)) rest
        else RE.mk (Expr.var nm) rest
    | SL.nil => RE.mk e SL.nil)
    else RE.mk e ns
  | Expr.call f xs => rwCall ds f xs ns
  | Expr.nat k => (match ns with
    | SL.cons nm rest => if startsWith nm "#lit:" then RE.mk (litAs k (strSub nm 5 (strLen nm))) rest else RE.mk e ns
    | SL.nil => RE.mk e ns)
  | Expr.bin op a b => (match ns with
    | SL.cons nm rest => if startsWith nm "#op:" && !(strEq op "&&" || strEq op "||") then (match rwE ds a rest with
        | RE.mk ea n1 => if coeOp op then (match n1 with
            | SL.cons cn n1b => (match rwE ds b n1b with
              | RE.mk eb n2 => RE.mk (buildOp op (strSub nm 4 (strLen nm)) (if strEq cn "#bco:L" then Expr.call "Int.ofNat" (EL.cons ea EL.nil) else ea) (if strEq cn "#bco:R" then Expr.call "Int.ofNat" (EL.cons eb EL.nil) else eb)) n2)
            | SL.nil => RE.mk ea SL.nil)
          else (match rwE ds b n1 with
          | RE.mk eb n2 => RE.mk (buildOp op (strSub nm 4 (strLen nm)) ea eb) n2))
      else rwBin ds op a b ns
    | SL.nil => rwBin ds op a b ns)
  | Expr.bnot a => (match rwE ds a ns with
    | RE.mk ea n1 => RE.mk (Expr.bnot ea) n1)
  | Expr.ifE c t f => (match rwE ds c ns with
    | RE.mk ec n1 => (match rwE ds t n1 with
      | RE.mk et n2 => (match rwE ds f n2 with
        | RE.mk ef n3 => RE.mk (Expr.ifE ec et ef) n3)))
  | Expr.mat s arms => (match rwE ds s ns with
    | RE.mk es n1 => (match rwA ds arms n1 with
      | RAs.mk as2 n2 => RE.mk (Expr.mat es as2) n2))
  | Expr.letE x v b => (match rwE ds v ns with
    | RE.mk ev n1 => (match rwE ds b n1 with
      | RE.mk eb n2 => RE.mk (Expr.letE x ev eb) n2))
  | Expr.lam ps b => (match rwE ds b ns with
    | RE.mk eb n2 => RE.mk (Expr.lam ps eb) n2)
  | _ => RE.mk e ns

partial def rwBin (ds : DL) (op : String) (a : Expr) (b : Expr) (ns : SL) : RE :=
  match rwE ds a ns with
  | RE.mk ea n1 => (match rwE ds b n1 with
    | RE.mk eb n2 => RE.mk (Expr.bin op ea eb) n2)

partial def dispName (ds : DL) (m : String) : String := "disp_" ++ methodClassOf ds m ++ "_" ++ m

partial def entryE (e : String) : Expr :=
  if startsWith e "$L:" || startsWith e "$A:" || startsWith e "$O:" then beqLam e
  else if startsWith e "$F:" then Expr.lam (SL.cons "_bq_x" (SL.cons "_bq_y" SL.nil)) (Expr.call (strSub e 3 (strLen e)) (EL.cons (Expr.var "_bq_x") (EL.cons (Expr.var "_bq_y") EL.nil)))
  else if startsWith e "$D:" then Expr.lam (SL.cons "_bq_x" (SL.cons "_bq_y" SL.nil)) (Expr.call "eqD" (EL.cons (Expr.str (strSub e 3 (strLen e))) (EL.cons (Expr.var "_bq_x") (EL.cons (Expr.var "_bq_y") EL.nil))))
  else if headIs e "#" then Expr.nat (natOfStr (strSub e 1 (strLen e)) 0 0) else Expr.var (strSub e 1 (strLen e))

partial def natOfStr (s : String) (i : Nat) (acc : Nat) : Nat :=
  if i < strLen s then natOfStr s (i + 1) (acc * 10 + (strByte s i - 48)) else acc

partial def takeDicts (ns : SL) (k : Nat) : DA :=
  if natEq k 0 then DA.mk EL.nil ns
  else (match ns with
    | SL.nil => DA.mk EL.nil SL.nil
    | SL.cons e rest => (match takeDicts rest (k - 1) with
      | DA.mk xs r2 => DA.mk (EL.cons (entryE e) xs) r2))

partial def appendEL (a : EL) (b : EL) : EL :=
  match a with
  | EL.nil => b
  | EL.cons h r => EL.cons h (appendEL r b)

-- v2.11 帶型別類別參數的全域函式當值（xs.foldl max 0）：推導時記 "#gdv"，改寫成只帶字典的呼叫，提升階段再 η 展開
partial def nsGdv (ns : SL) : Bool :=
  match ns with
  | SL.cons nm _ => strEq nm "#gdv"
  | SL.nil => false

partial def slTail (ns : SL) : SL :=
  match ns with
  | SL.cons _ r => r
  | SL.nil => SL.nil

partial def nsFld (ns : SL) (x : String) : Bool :=
  hasDot x && (match ns with
    | SL.cons nm _ => startsWith nm ("#fld:" ++ x ++ "=")
    | SL.nil => false)

partial def lastAt (s : String) (i : Nat) : Nat :=
  if natEq i 0 then strLen s
  else if natEq (strByte s (i - 1)) 64 then i - 1
  else lastAt s (i - 1)

partial def rwFld (ds : DL) (x : String) (xs : EL) (ns : SL) : RE :=
  match ns with
  | SL.cons nm rest => (match strSub nm (6 + strLen x) (strLen nm) with
    | tk => if strEq tk "" || startsWith tk "#I:" then (match rwEL ds xs rest with
        | RLs.mk xs2 n2 => (let x2 := if strEq tk "" then x else headOf x ++ ".#" ++ strSub tk 3 (strLen tk);
            RE.mk (if elNil xs2 then Expr.var x2 else Expr.call x2 xs2) n2))
      else (match lastAt tk (strLen tk) with
        | ai => rwCall ds (strSub tk 0 ai) (insertEL xs (natOfStr (strSub tk (ai + 1) (strLen tk)) 0 0) (Expr.var (headOf x))) rest))
  | SL.nil => RE.mk (Expr.call x xs) SL.nil

partial def nsTs (ns : SL) : Bool :=
  match ns with
  | SL.cons nm _ => startsWith nm "#ts:"
  | SL.nil => false

partial def rwTs (ds : DL) (xs : EL) (ns : SL) : RE :=
  match ns with
  | SL.cons nm rest => (match strSub nm 4 (strLen nm) with
    | tgt => (match rwEL ds xs rest with
      | RLs.mk xs2 n2 => if strEq tgt "#id" then (match xs2 with
          | EL.cons a EL.nil => RE.mk a n2
          | _ => RE.mk (Expr.call "toString" xs2) n2)
        else if startsWith tgt "showD$" then RE.mk (Expr.call "showD" (EL.cons (Expr.str (strSub tgt 6 (strLen tgt))) xs2)) n2
        else RE.mk (Expr.call tgt xs2) n2))
  | SL.nil => RE.mk (Expr.call "toString" xs) SL.nil

partial def rwCall (ds : DL) (f : String) (xs : EL) (ns : SL) : RE :=
  if isPrintFn f && needTsWrap xs then rwCall ds f (wrapTs xs) ns
  else if startsWith f "#C:" then RE.mk (Expr.nat (strToNat (strSub f 3 (strLen f)) 0 0)) ns
  else if (strEq f "#mk" || strEq f "#with") then (match ns with
    | SL.cons nm rest => (match rwEL ds xs rest with
      | RLs.mk xs2 n2 => RE.mk (buildMk ds f (strSub nm (strLen f + 1) (strLen nm)) xs2) n2)
    | SL.nil => RE.mk (Expr.nat 0) SL.nil)
  else if strEq f "#anon" || startsWith f "#dotc:" then (match ns with
    | SL.cons nm rest => (match rwEL ds xs rest with
      | RLs.mk xs2 n2 => RE.mk (Expr.call (strSub nm 6 (strLen nm)) xs2) n2)
    | SL.nil => RE.mk (Expr.nat 0) SL.nil)
  else if strEq f "#idx" || strEq f "#pow" || startsWith f "#tyd:" then (match ns with
    | SL.cons nm rest => (match rwEL ds xs rest with
      | RLs.mk xs2 n2 => RE.mk (Expr.call (strSub nm 5 (strLen nm)) xs2) n2)
    | SL.nil => RE.mk (Expr.nat 0) SL.nil)
  else if strEq f "#neg" || (strEq f "#asc" && ascInt xs) then (match ns with
    | SL.cons nm rest => (match xs with
      | EL.cons e _ => (match rwE ds e rest with
        | RE.mk e2 n2 => (match strSub nm 5 (strLen nm) with
          | tgt => RE.mk (if strEq tgt "" then e2 else Expr.call tgt (EL.cons e2 EL.nil)) n2))
      | EL.nil => RE.mk (Expr.nat 0) rest)
    | SL.nil => RE.mk (Expr.nat 0) SL.nil)
  else if strEq f "#asc" then (match xs with
    | EL.cons e _ => rwE ds e ns
    | EL.nil => RE.mk (Expr.nat 0) ns)
  else if nsFld ns f then rwFld ds f xs ns
  else if strEq f "toString" && nsTs ns && !(isMethod ds f) then rwTs ds xs ns
  else if isAny (globalTy ds f) && !(strEq (classQM ds f) "") then rwCall ds (classQM ds f) xs ns
  else if strEq f "throw" && isAny (globalTy ds f) then rwCall ds "Except.error" xs ns
  else if strEq f "#bindM" then (match ns with
    | SL.cons nm rest => (match xs with
      | EL.cons e (EL.cons (Expr.lam (SL.cons x SL.nil) b) EL.nil) => (match rwE ds e rest with
        | RE.mk e2 n1 => (match rwE ds b n1 with
          | RE.mk b2 n2 => RE.mk (if strEq nm "#bindM:E" then Expr.mat e2 (AL.cons "Except.ok" (SL.cons x SL.nil) b2 (AL.cons "Except.error" (SL.cons "_bmerr" SL.nil) (Expr.call "Except.error" (EL.cons (Expr.var "_bmerr") EL.nil)) AL.nil))
              else Expr.mat e2 (AL.cons "Option.some" (SL.cons x SL.nil) b2 (AL.cons "_" SL.nil (Expr.call "Option.none" EL.nil) AL.nil))) n2))
      | _ => RE.mk (Expr.nat 0) rest)
    | SL.nil => RE.mk (Expr.nat 0) SL.nil)
  else if strEq f "pure" && natEq (elLen xs) 1 then (match ns with
    | SL.cons nm rest => (match rwEL ds xs rest with
      | RLs.mk xs2 n2 => RE.mk (if strEq nm "#pure:" then (match xs2 with
          | EL.cons a _ => a
          | EL.nil => Expr.nat 0) else Expr.call (strSub nm 6 (strLen nm)) xs2) n2)
    | SL.nil => RE.mk (Expr.call f xs) SL.nil)
  else if isMethod ds f then (match ns with
    | SL.cons nm rest => (match rwEL ds (match xs with
        | EL.cons _ xr => if methTyArg ds f then xr else xs
        | EL.nil => xs) rest with
      | RLs.mk xs2 n2 => if headIs nm "@"
        then RE.mk (Expr.call (dispName ds f) (EL.cons (Expr.var (strSub nm 1 (strLen nm))) xs2)) n2
        else RE.mk (Expr.call nm xs2) n2)
    | SL.nil => RE.mk (Expr.call f xs) SL.nil)
  else (match takeDicts ns (dictCountTys (funcPtysOf ds f)) with
    | DA.mk dxs ns2 => (match rwEL ds xs ns2 with
      | RLs.mk xs2 n2 => RE.mk (Expr.call f (appendEL dxs xs2)) n2))

partial def rwEL (ds : DL) (xs : EL) (ns : SL) : RLs :=
  match xs with
  | EL.nil => RLs.mk EL.nil ns
  | EL.cons e r => (match rwE ds e ns with
    | RE.mk e2 n1 => (match rwEL ds r n1 with
      | RLs.mk r2 n2 => RLs.mk (EL.cons e2 r2) n2))

partial def rwA (ds : DL) (arms : AL) (ns : SL) : RAs :=
  match arms with
  | AL.nil => RAs.mk AL.nil ns
  | AL.cons cn vs body rest => if strEq cn "#anon" || startsWith cn "#dotc:" then (match ns with
      | SL.cons nm ns1 => (match rwE ds body ns1 with
        | RE.mk b2 n1 => (match rwA ds rest n1 with
          | RAs.mk r2 n2 => RAs.mk (AL.cons (strSub nm 7 (strLen nm)) vs b2 r2) n2))
      | SL.nil => RAs.mk arms SL.nil)
    else (match rwE ds body ns with
    | RE.mk b2 n1 => (match rwA ds rest n1 with
      | RAs.mk r2 n2 => RAs.mk (AL.cons cn vs b2 r2) n2))
end

partial def elabFn (ds : DL) (n : String) (ps : SL) (ptys : TyL) (ret : Ty) (body : Expr) (st : TSt) : ED :=
  match st with
  | TSt.mk s k e _ => (match checkFn ds n ps ptys ret body (TSt.mk s k e CsL.nil) with
    | TSt.mk s1 k1 e1 cs1 => if strEq e1 "" then (match resolveCs ds ps ptys (defaultCs ds (TSt.mk s1 k1 e1 CsL.nil) cs1) cs1 SL.nil with
      | ResAll.mk st2 names => if strEq (errOf st2) "" then (match rwE ds body names with
        | RE.mk body2 _ => ED.mk (Decl.funcD n ps ptys ret body2) st2)
        else ED.mk (Decl.funcD n ps ptys ret body) st2)
      else ED.mk (Decl.funcD n ps ptys ret body) (TSt.mk s1 k1 e1 CsL.nil))

-- v2.3 迴圈群組推導：do 區塊展開出的迴圈函式（f_for_*、f_while*）與其結構，
-- 參數／欄位原本是 ?，改成與父函式共用的型別變數，整組一起推導，再逐一解析約束與改寫。
-- 這樣迴圈內外的可變變數都有真正的型別（欄位記法、型別導向的運算才用得上）。
partial def isHelperOf (n : String) (d : Decl) : Bool :=
  match d with
  | Decl.funcD m _ _ _ _ => startsWith m (n ++ "_for_") || startsWith m (n ++ "_while")
  | Decl.structD m _ _ _ => startsWith m (n ++ "_for_") || startsWith m (n ++ "_while")
  | _ => false

partial def takeGroup (n : String) (cur : DL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => if isHelperOf n d then DL.cons d (takeGroup n r) else DL.nil

partial def dropGroup (n : String) (cur : DL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => if isHelperOf n d then dropGroup n r else cur

partial def mvAnyL (ts : TyL) (st : TSt) : TyLS :=
  match ts with
  | TyL.nil => TyLS.mk TyL.nil st
  | TyL.cons t r => (match (if isAny t then freshTy st else TyS.mk t st) with
    | TyS.mk t2 s1 => (match mvAnyL r s1 with
      | TyLS.mk r2 s2 => TyLS.mk (TyL.cons t2 r2) s2))

partial def resolveDeepL (st : TSt) (ts : TyL) : TyL :=
  match ts with
  | TyL.nil => TyL.nil
  | TyL.cons t r => TyL.cons (resolveDeepSt st t) (resolveDeepL st r)

partial def mvGroup (grp : DL) (st : TSt) : SD :=
  match grp with
  | DL.nil => SD.mk st DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret body => (match mvAnyL (TyL.cons ret ptys) st with
      | TyLS.mk tl s1 => (match tl with
        | TyL.cons ret2 ptys2 => (match mvGroup r s1 with
          | SD.mk s2 rest => SD.mk s2 (DL.cons (Decl.funcD n ps ptys2 ret2 body) rest))
        | TyL.nil => SD.mk s1 DL.nil))
    | Decl.structD n fs tys sps => (match mvAnyL tys st with
      | TyLS.mk tys2 s1 => (match mvGroup r s1 with
        | SD.mk s2 rest => SD.mk s2 (DL.cons (Decl.structD n fs tys2 sps) rest)))
    | _ => (match mvGroup r st with
      | SD.mk s2 rest => SD.mk s2 (DL.cons d rest)))

inductive CsLL where
  | nil
  | cons (c : CsL) (r : CsLL)
  deriving Inhabited

structure GI where
  gst : TSt
  gcs : CsLL
  deriving Inhabited

partial def inferGroup (ds2 : DL) (cur : DL) (st : TSt) : GI :=
  match cur with
  | DL.nil => GI.mk st CsLL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret body => (match st with
      | TSt.mk s k e _ => (match checkFn ds2 n ps ptys ret body (TSt.mk s k e CsL.nil) with
        | TSt.mk s1 k1 e1 cs1 => (match inferGroup ds2 r (TSt.mk s1 k1 e1 CsL.nil) with
          | GI.mk st3 rest => GI.mk st3 (CsLL.cons cs1 rest))))
    | _ => inferGroup ds2 r st)

partial def resolveGroup (ds : DL) (ds2 : DL) (orig : DL) (mvd : DL) (csl : CsLL) (st : TSt) : SD :=
  match orig with
  | DL.nil => SD.mk st DL.nil
  | DL.cons d r => (match mvd with
    | DL.nil => SD.mk st orig
    | DL.cons dm rm => (match d with
      | Decl.funcD n ps ptys ret body => (match csl with
        | CsLL.nil => SD.mk st orig
        | CsLL.cons cs crest => (match dm with
          | Decl.funcD _ _ ptysM _ _ => if strEq (errOf st) "" then
              (match resolveCs ds2 ps (resolveDeepL st ptysM) st cs SL.nil with
              | ResAll.mk st2 names => if strEq (errOf st2) "" then (match rwE ds body names with
                  | RE.mk body2 _ => (match resolveGroup ds ds2 r rm crest st2 with
                    | SD.mk st3 rest => SD.mk st3 (DL.cons (Decl.funcD n ps ptys ret body2) rest)))
                else SD.mk st2 orig)
            else SD.mk st orig
          | _ => SD.mk st orig))
      | _ => (match resolveGroup ds ds2 r rm csl st with
        | SD.mk st3 rest => SD.mk st3 (DL.cons d rest))))

partial def defaultCsL (ds : DL) (st : TSt) (csl : CsLL) : TSt :=
  match csl with
  | CsLL.nil => st
  | CsLL.cons cs r => defaultCsL ds (defaultCs ds st cs) r

partial def elabGroup (ds : DL) (grp : DL) (st : TSt) : SD :=
  match mvGroup grp st with
  | SD.mk s1 mvd => (match appendDL mvd ds with
    | ds2 => (match inferGroup ds2 mvd s1 with
      | GI.mk s2 csl => resolveGroup ds ds2 grp mvd csl (defaultCsL ds2 s2 csl)))

partial def elabDecls (ds : DL) (cur : DL) (st : TSt) : SD :=
  match cur with
  | DL.nil => SD.mk st DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret body => (match takeGroup n r with
      | DL.nil => (match elabFn ds n ps ptys ret body st with
        | ED.mk d2 st2 => (match elabDecls ds r st2 with
          | SD.mk st3 rest => SD.mk st3 (DL.cons d2 rest)))
      | grpH => (match elabGroup ds (DL.cons d grpH) st with
        | SD.mk st2 outs => (match elabDecls ds (dropGroup n r) st2 with
          | SD.mk st3 rest => SD.mk st3 (appendDL outs rest))))
    | _ => (match elabDecls ds r st with
      | SD.mk st3 rest => SD.mk st3 (DL.cons d rest)))

partial def classMethodTy (ds : DL) (cn : String) (m : String) : Ty :=
  match ds with
  | DL.nil => anyTy
  | DL.cons d r => (match d with
    | Decl.classD n _ ms tys => if strEq n cn then methodSig ms tys m else classMethodTy r cn m
    | _ => classMethodTy r cn m)

partial def splitFnN (t : Ty) (n : Nat) : SplitF :=
  if natEq n 0 then SplitF.mk TyL.nil t
  else (match t with
    | Ty.fn a b => (match splitFnN b (n - 1) with
      | SplitF.mk ts r => SplitF.mk (TyL.cons a ts) r)
    | _ => SplitF.mk TyL.nil anyTy)

partial def tyKey (t : Ty) : String :=
  match t with
  | Ty.con n _ => n
  | _ => "?"

-- v2.9 內建型別類別（ToString、BEq、Add…）的方法簽名，讓 instance 方法的參數不必標型別
partial def builtinClassMethodTy (cn : String) (m : String) : Ty :=
  if strEq cn "ToString" && strEq m "toString" then Ty.fn (Ty.gen "#self") (Ty.con "String" TyL.nil)
  else if strEq cn "BEq" && strEq m "beq" then Ty.fn (Ty.gen "#self") (Ty.fn (Ty.gen "#self") (Ty.con "Bool" TyL.nil))
  else if strEq cn "Ord" && strEq m "compare" then Ty.fn (Ty.gen "#self") (Ty.fn (Ty.gen "#self") (Ty.con "Ordering" TyL.nil))
  else if strEq cn "Neg" && strEq m "neg" then Ty.fn (Ty.gen "#self") (Ty.gen "#self")
  else if (strEq cn "Add" && strEq m "add") || (strEq cn "Sub" && strEq m "sub") || (strEq cn "Mul" && strEq m "mul")
    || (strEq cn "Div" && strEq m "div") || (strEq cn "Mod" && strEq m "mod") || (strEq cn "Append" && strEq m "append")
    then Ty.fn (Ty.gen "#self") (Ty.fn (Ty.gen "#self") (Ty.gen "#self"))
  else if strEq cn "Inhabited" && strEq m "default" then Ty.gen "#self"
  else anyTy

-- v2.9 方法以函式值給出（add := P.add）時補上參數
partial def etaPs (i : Nat) (n : Nat) : SL :=
  if i < n then SL.cons ("_ip" ++ natToStr i) (etaPs (i + 1) n) else SL.nil

partial def etaArgs (ps : SL) : EL :=
  match ps with
  | SL.nil => EL.nil
  | SL.cons p r => EL.cons (Expr.var p) (etaArgs r)

partial def etaBody (body : Expr) (extra : SL) : Expr :=
  match extra with
  | SL.nil => body
  | _ => (match body with
    | Expr.var f => Expr.call f (etaArgs extra)
    | Expr.call f xs => Expr.call f (appendEL0 xs (etaArgs extra))
    | _ => Expr.letE "_ih" body (Expr.call "_ih" (etaArgs extra)))

partial def instFunc (ds : DL) (cn : String) (ity : Ty) (m : String) (ps : SL) (body : Expr) : Decl :=
  match (if isAny (classMethodTy ds cn m) then instTy (TEnv.cons "#self" ity TEnv.nil) (builtinClassMethodTy cn m)
    else instTy (TEnv.cons (classParamOf ds cn) ity TEnv.nil) (classMethodTy ds cn m)) with
  | mt => (match (if slLen ps < tyArity mt then etaPs (slLen ps) (tyArity mt) else SL.nil) with
    | extra => (match slAppend ps extra with
      | ps2 => (match splitFnN mt (slLen ps2) with
        | SplitF.mk pts ret => Decl.funcD (instNameFor cn (tyKey ity) m) ps2 pts ret (etaBody body extra))))

partial def builtinClassMethods (cn : String) : SL :=
  if strEq cn "ToString" then SL.cons "toString" SL.nil
  else if strEq cn "BEq" then SL.cons "beq" SL.nil
  else if strEq cn "Ord" then SL.cons "compare" SL.nil
  else if strEq cn "Neg" then SL.cons "neg" SL.nil
  else if strEq cn "Add" then SL.cons "add" SL.nil
  else if strEq cn "Sub" then SL.cons "sub" SL.nil
  else if strEq cn "Mul" then SL.cons "mul" SL.nil
  else if strEq cn "Div" then SL.cons "div" SL.nil
  else if strEq cn "Mod" then SL.cons "mod" SL.nil
  else if strEq cn "Append" then SL.cons "append" SL.nil
  else if strEq cn "Inhabited" then SL.cons "default" SL.nil
  else SL.nil

partial def classMethodsOf (ds : DL) (cn : String) : SL :=
  match ds with
  | DL.nil => builtinClassMethods cn
  | DL.cons d r => (match d with
    | Decl.classD n _ ms _ => if strEq n cn then ms else classMethodsOf r cn
    | _ => classMethodsOf r cn)

partial def slNthD (l : SL) (i : Nat) : String :=
  match l with
  | SL.nil => ""
  | SL.cons h r => if natEq i 0 then h else slNthD r (i - 1)

partial def instMName (ds : DL) (cn : String) (m : String) : String :=
  if startsWith m "#pos:" then slNthD (classMethodsOf ds cn) (strToNat (strSub m 5 (strLen m)) 0 0) else m

partial def expandInst (ds : DL) (cn : String) (ity : Ty) (ms : DL) : DL :=
  match ms with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD m ps _ _ body => DL.cons (instFunc ds cn ity (instMName ds cn m) ps body) (expandInst ds cn ity r)
    | _ => expandInst ds cn ity r)

def elabProgram (ds : DL) : SD := elabDecls (withIdx ds) ds (TSt.mk SubL.nil 0 "" CsL.nil)


-- ============ 6e. do 块展开：纯 do、IO、可变变量、for 与 while ============
-- 循环（for/while）展开成生成的递归顶层函数。循环携带的可变变量 vs：
--   0 个：返回 0；1 个：返回该变量；2 个及以上：返回生成的结构体 <循环名>_st.mk(vs...)。
-- 循环结束后，用 letE（1 个）或模式匹配（多个）把可变变量重新绑定。
-- 循环体中的 x := e 是普通的重新绑定，递归调用时使用最新的值。

structure DE where
  de : Expr
  dx : DL
  deriving Inhabited

structure DEL where
  dlx : EL
  dld : DL
  deriving Inhabited

structure DEA where
  daa : AL
  dad : DL
  deriving Inhabited

partial def bindOpt (o : Bool) (e : Expr) (x : String) (body : Expr) : Expr :=
  if o then Expr.call "#bindM" (EL.cons e (EL.cons (Expr.lam (SL.cons x SL.nil) body) EL.nil))
  else Expr.letE x e body

partial def anyTysL (ps : SL) : TyL :=
  match ps with
  | SL.nil => TyL.nil
  | SL.cons _ r => TyL.cons anyTy (anyTysL r)

partial def dedupSL (l : SL) (acc : SL) : SL :=
  match l with
  | SL.nil => acc
  | SL.cons v r => if strEq v "_" || slHas acc v then dedupSL r acc else dedupSL r (SL.cons v acc)

-- 循环体中被重新赋值、且在作用域中的变量（去重）
mutual
partial def carriedAcc (ss : StL) (sc : SL) (acc : SL) : SL :=
  match ss with
  | StL.nil => acc
  | StL.cons st r => (match st with
    | St.sset x _ => if slHas sc x && !(slHas acc x) then carriedAcc r sc (SL.cons x acc) else carriedAcc r sc acc
    | St.sfor _ _ _ body => carriedAcc r sc (carriedAcc body sc acc)
    | St.sforl _ _ body => carriedAcc r sc (carriedAcc body sc acc)
    | St.swhile _ body => carriedAcc r sc (carriedAcc body sc acc)
    | St.sexp e => carriedAcc r sc (eCarried e sc acc)
    | _ => carriedAcc r sc acc)

-- v2.9 分支式語句（if／match／if let）的尾端 do 區塊
partial def eCarried (e : Expr) (sc : SL) (acc : SL) : SL :=
  match e with
  | Expr.dob ss => carriedAcc ss sc acc
  | Expr.ifE _ t f => eCarried f sc (eCarried t sc acc)
  | Expr.mat _ arms => aCarried arms sc acc
  | Expr.letE _ _ b => eCarried b sc acc
  | _ => acc

partial def aCarried (arms : AL) (sc : SL) (acc : SL) : SL :=
  match arms with
  | AL.nil => acc
  | AL.cons _ _ b r => aCarried r sc (eCarried b sc acc)
end

mutual
partial def eHasDob (e : Expr) : Bool :=
  match e with
  | Expr.dob _ => true
  | Expr.ifE _ t f => eHasDob t || eHasDob f
  | Expr.mat _ arms => aHasDob arms
  | Expr.letE _ _ b => eHasDob b
  | _ => false

partial def aHasDob (arms : AL) : Bool :=
  match arms with
  | AL.nil => false
  | AL.cons _ _ b r => eHasDob b || aHasDob r
end

-- 語句串中（含巢狀 if 分支）是否有 return
mutual
partial def stlHasRet (ss : StL) : Bool :=
  match ss with
  | StL.nil => false
  | StL.cons st r => (match st with
    | St.sret _ => true
    | St.sexp e => eHasRet e || stlHasRet r
    | _ => stlHasRet r)

partial def eHasRet (e : Expr) : Bool :=
  match e with
  | Expr.dob ss => stlHasRet ss
  | Expr.ifE _ t f => eHasRet t || eHasRet f
  | Expr.mat _ arms => aHasRet arms
  | Expr.letE _ _ b => eHasRet b
  | _ => false

partial def aHasRet (arms : AL) : Bool :=
  match arms with
  | AL.nil => false
  | AL.cons _ _ b r => eHasRet b || aHasRet r
end

partial def carriedL (ss : StL) (sc : SL) : SL := carriedAcc ss sc SL.nil

partial def joinVars (vs : SL) : String :=
  match vs with
  | SL.nil => "_none"
  | SL.cons v r => "_" ++ v ++ joinVars r

partial def argsRec (ps : SL) (x : String) : EL :=
  match ps with
  | SL.nil => EL.nil
  | SL.cons p r => EL.cons (if strEq p x then Expr.bin "+" (Expr.var x) (Expr.nat 1)
    else if strEq p "_stop" then Expr.var "_stop" else Expr.var p) (argsRec r x)

partial def argsInit (ps : SL) (x : String) (a : Expr) (b : Expr) : EL :=
  match ps with
  | SL.nil => EL.nil
  | SL.cons p r => EL.cons (if strEq p x then a else if strEq p "_stop" then b else Expr.var p) (argsInit r x a b)

partial def argsRecL (ps : SL) (x : String) : EL :=
  match ps with
  | SL.nil => EL.nil
  | SL.cons p r => EL.cons (if strEq p x then Expr.var "_tl" else Expr.var p) (argsRecL r x)

partial def argsInitL (ps : SL) (x : String) (e : Expr) : EL :=
  match ps with
  | SL.nil => EL.nil
  | SL.cons p r => EL.cons (if strEq p x then e else Expr.var p) (argsInitL r x e)

-- 循环退出时的返回值
partial def ctorVal (vs : SL) (sname : String) : Expr :=
  match vs with
  | SL.nil => Expr.nat 0
  | SL.cons v r => (match r with
    | SL.nil => Expr.var v
    | SL.cons _ _ => Expr.call (sname ++ ".mk") (varsEL vs))

-- 循环结束后，把返回值重新绑定到可变变量
partial def letLoopK (vs : SL) (sname : String) (callE : Expr) (rd : Expr) : Expr :=
  match vs with
  | SL.nil => Expr.letE "_" callE rd
  | SL.cons v r => (match r with
    | SL.nil => Expr.letE v callE rd
    | SL.cons _ _ => Expr.mat callE (AL.cons (sname ++ ".mk") vs rd AL.nil))

-- 多个可变变量时，需要一个结构体来承载返回值
partial def loopStructs (vs : SL) (sname : String) : DL :=
  match vs with
  | SL.nil => DL.nil
  | SL.cons _ r => (match r with
    | SL.nil => DL.nil
    | SL.cons _ _ => DL.cons (Decl.structD sname vs (anyTysL vs) SL.nil) DL.nil)

structure DE2 where
  dc : Expr
  dv : SL
  dd : DL
  deriving Inhabited

-- v2.3 迴圈內的 return：迴圈函式回傳 DoR.ret v（提早返回）或 DoR.cont 狀態（正常結束）
mutual
partial def stlHasRetDeep (ss : StL) : Bool :=
  match ss with
  | StL.nil => false
  | StL.cons st r => (match st with
    | St.sret _ => true
    | St.sfor _ _ _ body => stlHasRetDeep body || stlHasRetDeep r
    | St.sforl _ _ body => stlHasRetDeep body || stlHasRetDeep r
    | St.swhile _ body => stlHasRetDeep body || stlHasRetDeep r
    | St.sexp e => eHasRetDeep e || stlHasRetDeep r
    | _ => stlHasRetDeep r)

partial def eHasRetDeep (e : Expr) : Bool :=
  match e with
  | Expr.dob ss => stlHasRetDeep ss
  | Expr.ifE _ t f => eHasRetDeep t || eHasRetDeep f
  | Expr.mat _ arms => aHasRetDeep arms
  | Expr.letE _ _ b => eHasRetDeep b
  | _ => false

partial def aHasRetDeep (arms : AL) : Bool :=
  match arms with
  | AL.nil => false
  | AL.cons _ _ b r => eHasRetDeep b || aHasRetDeep r
end

mutual
partial def stlHasBindDeep (ss : StL) : Bool :=
  match ss with
  | StL.nil => false
  | StL.cons st r => (match st with
    | St.sbind _ _ => true
    | St.sfor _ _ _ body => stlHasBindDeep body || stlHasBindDeep r
    | St.sforl _ _ body => stlHasBindDeep body || stlHasBindDeep r
    | St.swhile _ body => stlHasBindDeep body || stlHasBindDeep r
    | St.sexp e => eHasBindDeep e || stlHasBindDeep r
    | _ => stlHasBindDeep r)

partial def eHasBindDeep (e : Expr) : Bool :=
  match e with
  | Expr.dob ss => stlHasBindDeep ss
  | Expr.ifE _ t f => eHasBindDeep t || eHasBindDeep f
  | Expr.mat _ arms => aHasBindDeep arms
  | Expr.letE _ _ b => eHasBindDeep b
  | _ => false

partial def aHasBindDeep (arms : AL) : Bool :=
  match arms with
  | AL.nil => false
  | AL.cons _ _ b r => eHasBindDeep b || aHasBindDeep r
end

-- 迴圈本體的 return e 改成 return DoR.ret e（巢狀迴圈的本體由它自己處理）
mutual
partial def retToDoR (ss : StL) : StL :=
  match ss with
  | StL.nil => StL.nil
  | StL.cons st r => (match st with
    | St.sret e => StL.cons (St.sret (Expr.call "DoR.ret" (EL.cons e EL.nil))) (retToDoR r)
    | St.sexp e => StL.cons (St.sexp (eRetToDoR e)) (retToDoR r)
    | _ => StL.cons st (retToDoR r))

partial def eRetToDoR (e : Expr) : Expr :=
  match e with
  | Expr.dob ss => Expr.dob (retToDoR ss)
  | Expr.ifE c t f => Expr.ifE c (eRetToDoR t) (eRetToDoR f)
  | Expr.mat s arms => Expr.mat s (aRetToDoR arms)
  | Expr.letE x v b => Expr.letE x v (eRetToDoR b)
  | _ => e

partial def aRetToDoR (arms : AL) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons cn vs b r => AL.cons cn vs (eRetToDoR b) (aRetToDoR r)
end

-- 內層迴圈提早返回時，外層要「再往外返回」：先寫成 #reraise v，
-- 外層若也是迴圈本體就換成 DoR.ret v，若是函式本體就換成 v
mutual
partial def subRer (e : Expr) (inLoop : Bool) : Expr :=
  match e with
  | Expr.call f xs => if strEq f "#reraise" then (match xs with
      | EL.cons v EL.nil => (if inLoop then Expr.call "DoR.ret" (EL.cons (subRer v inLoop) EL.nil) else subRer v inLoop)
      | _ => e)
    else if strEq f "#reraiseM" then (match xs with
      | EL.cons v EL.nil => Expr.call "pure" (EL.cons (if inLoop then Expr.call "DoR.ret" (EL.cons (subRer v inLoop) EL.nil) else subRer v inLoop) EL.nil)
      | _ => e)
    else Expr.call f (subRerL xs inLoop)
  | Expr.bin op a b => Expr.bin op (subRer a inLoop) (subRer b inLoop)
  | Expr.bnot a => Expr.bnot (subRer a inLoop)
  | Expr.ifE c t f => Expr.ifE (subRer c inLoop) (subRer t inLoop) (subRer f inLoop)
  | Expr.mat sc arms => Expr.mat (subRer sc inLoop) (subRerA arms inLoop)
  | Expr.letE x v b => Expr.letE x (subRer v inLoop) (subRer b inLoop)
  | Expr.lam ps b => Expr.lam ps (subRer b inLoop)
  | _ => e

partial def subRerL (xs : EL) (inLoop : Bool) : EL :=
  match xs with
  | EL.nil => EL.nil
  | EL.cons h r => EL.cons (subRer h inLoop) (subRerL r inLoop)

partial def subRerA (arms : AL) (inLoop : Bool) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons c vs b r => AL.cons c vs (subRer b inLoop) (subRerA r inLoop)
end

-- 迴圈呼叫之後：DoR.ret v → 往外返回；DoR.cont st → 綁回可變變數再接後續
partial def letLoopR (vs : SL) (sname : String) (callE : Expr) (rd : Expr) : Expr :=
  Expr.mat callE (AL.cons "DoR.ret" (SL.cons "_rv" SL.nil) (Expr.call "#reraise" (EL.cons (Expr.var "_rv") EL.nil))
    (AL.cons "DoR.cont" (SL.cons "_lst" SL.nil) (letLoopK vs sname (Expr.var "_lst") rd) AL.nil))

-- v2.10 迴圈本體的 break／continue：換成「從本體函式返回」(#jmp)
-- continue → 遞迴呼叫下一輪；break → 迴圈結束值。不進入巢狀迴圈（它們自己處理）。
def isJmp (e : Expr) : Bool :=
  match e with
  | Expr.call f _ => strEq f "#jmp"
  | _ => false

def jmpArg (e : Expr) : Expr :=
  match e with
  | Expr.call _ xs => (match xs with
    | EL.cons j _ => j
    | EL.nil => e)
  | _ => e

mutual
partial def jmpSts (ss : StL) (cont : Expr) (brk : Expr) : StL :=
  match ss with
  | StL.nil => StL.nil
  | StL.cons st r => (match st with
    | St.sexp e => (match e with
      | Expr.call f xs => if strEq f "#continue" && elNil xs then StL.cons (St.sret (Expr.call "#jmp" (EL.cons cont EL.nil))) (jmpSts r cont brk)
        else if strEq f "#break" && elNil xs then StL.cons (St.sret (Expr.call "#jmp" (EL.cons brk EL.nil))) (jmpSts r cont brk)
        else StL.cons st (jmpSts r cont brk)
      | _ => StL.cons (St.sexp (jmpE e cont brk)) (jmpSts r cont brk))
    | _ => StL.cons st (jmpSts r cont brk))

partial def jmpE (e : Expr) (cont : Expr) (brk : Expr) : Expr :=
  match e with
  | Expr.dob ss => Expr.dob (jmpSts ss cont brk)
  | Expr.ifE c t f => Expr.ifE c (jmpE t cont brk) (jmpE f cont brk)
  | Expr.mat sc arms => Expr.mat sc (jmpA arms cont brk)
  | Expr.letE x v b => Expr.letE x v (jmpE b cont brk)
  | _ => e

partial def jmpA (arms : AL) (cont : Expr) (brk : Expr) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons cn vs b r => AL.cons cn vs (jmpE b cont brk) (jmpA r cont brk)
end

-- v2.11 `pure ()` 後面還有語句時可直接略過（省略 else 的 if 會產生它）
def isPureUnit (e : Expr) : Bool :=
  match e with
  | Expr.call f (EL.cons (Expr.call u EL.nil) EL.nil) => strEq f "pure" && strEq u "Unit.unit"
  | _ => false


mutual
partial def dsE (o : Bool) (fname : String) (sc : SL) (e : Expr) : DE :=
  match e with
  | Expr.dob ss => dsStmts o fname sc ss
  | Expr.call f xs => if strEq f "#idrun" then (match xs with
      | EL.cons b _ => dsE false fname sc b
      | EL.nil => DE.mk e DL.nil) else (match dsEL o fname sc xs with
    | DEL.mk xs2 d => DE.mk (Expr.call f xs2) d)
  | Expr.bin op a b => (match dsE o fname sc a with
    | DE.mk ea d1 => (match dsE o fname sc b with
      | DE.mk eb d2 => DE.mk (Expr.bin op ea eb) (appendDL d1 d2)))
  | Expr.bnot a => (match dsE o fname sc a with
    | DE.mk ea d => DE.mk (Expr.bnot ea) d)
  | Expr.ifE c t f => (match dsE o fname sc c with
    | DE.mk ec d1 => (match dsE o fname sc t with
      | DE.mk et d2 => (match dsE o fname sc f with
        | DE.mk ef d3 => DE.mk (Expr.ifE ec et ef) (appendDL d1 (appendDL d2 d3)))))
  | Expr.mat ms arms => (match dsE o fname sc ms with
    | DE.mk es d1 => (match dsA o fname sc arms with
      | DEA.mk as2 d2 => DE.mk (Expr.mat es as2) (appendDL d1 d2)))
  | Expr.letE x v b => (match dsE o fname sc v with
    | DE.mk ev d1 => (match dsE o fname (SL.cons x sc) b with
      | DE.mk eb d2 => DE.mk (Expr.letE x ev eb) (appendDL d1 d2)))
  | Expr.lam ps b => (match dsE o fname (slAddVars ps sc) b with
    | DE.mk eb d => DE.mk (Expr.lam ps eb) d)
  | Expr.var x => if strEq x "toString" && !(slHas sc x) then DE.mk (Expr.lam (SL.cons "_tsv" SL.nil) (Expr.call "toString" (EL.cons (Expr.var "_tsv") EL.nil))) DL.nil else DE.mk e DL.nil
  | _ => DE.mk e DL.nil

partial def dsEL (o : Bool) (fname : String) (sc : SL) (xs : EL) : DEL :=
  match xs with
  | EL.nil => DEL.mk EL.nil DL.nil
  | EL.cons h r => (match dsE o fname sc h with
    | DE.mk h2 d1 => (match dsEL o fname sc r with
      | DEL.mk r2 d2 => DEL.mk (EL.cons h2 r2) (appendDL d1 d2)))

partial def dsA (o : Bool) (fname : String) (sc : SL) (arms : AL) : DEA :=
  match arms with
  | AL.nil => DEA.mk AL.nil DL.nil
  | AL.cons cn vs b r => (match dsE o fname (slAddVars vs sc) b with
    | DE.mk b2 d1 => (match dsA o fname sc r with
      | DEA.mk r2 d2 => DEA.mk (AL.cons cn vs b2 r2) (appendDL d1 d2)))

partial def dsStmts (o : Bool) (fname : String) (sc : SL) (ss : StL) : DE :=
  match ss with
  | StL.nil => DE.mk (Expr.nat 0) DL.nil
  | StL.cons st rest => dsStmt o fname sc st rest

partial def dsStmt (o : Bool) (fname : String) (sc : SL) (st : St) (rest : StL) : DE :=
  match st with
  | St.sexp e => (match rest with
    | StL.nil => dsE o fname sc e
    | StL.cons _ _ => if isPureUnit e then dsStmts o fname sc rest else if ifNeedsDup e sc then dsIfDup o fname sc e rest else (match dsE o fname sc e with
      | DE.mk e1 d1 => (match dsStmts o fname sc rest with
        | DE.mk rd d2 => DE.mk (bindOpt o e1 "_" rd) (appendDL d1 d2))))
  | St.sret e => if isJmp e then dsE o fname sc (jmpArg e) else (match rest with
      | StL.nil => (match dsE o fname sc e with
        | DE.mk e1 d => DE.mk (if o then Expr.call "pure" (EL.cons e1 EL.nil) else e1) d)
      | StL.cons _ _ => (match dsE o fname sc e with
        | DE.mk e1 d => DE.mk (if o then Expr.call "pure" (EL.cons e1 EL.nil) else e1) d))
  | St.smut x e => dsStmt o fname sc (St.slet x e) rest
  | St.slet x e => (match dsE o fname sc e with
    | DE.mk e1 d1 => (match dsStmts o fname (SL.cons x sc) rest with
      | DE.mk rd d2 => DE.mk (Expr.letE x e1 rd) (appendDL d1 d2)))
  | St.sset x e => (match dsE o fname sc e with
    | DE.mk e1 d1 => (match dsStmts o fname sc rest with
      | DE.mk rd d2 => DE.mk (Expr.letE x e1 rd) (appendDL d1 d2)))
  | St.sbind x e => (match dsE o fname sc e with
    | DE.mk e1 d1 => (match dsStmts o fname (SL.cons x sc) rest with
      | DE.mk rd d2 => DE.mk (bindOpt o e1 x rd) (appendDL d1 d2)))
  | St.sfor x a b body => (match dsForLoop o fname sc x a b body with
    | DE2.mk callE vs dl => (match dsStmts o fname sc rest with
      | DE.mk rd d2 => DE.mk (letLoopO o body vs (loopNameOf fname x vs ++ "_st") callE (loopTail rest rd)) (appendDL dl d2)))
  | St.sforl x e body => (match dsForLoopList o fname sc x e body with
    | DE2.mk callE vs dl => (match dsStmts o fname sc rest with
      | DE.mk rd d2 => DE.mk (letLoopO o body vs (loopNameOf fname x vs ++ "_st") callE (loopTail rest rd)) (appendDL dl d2)))
  | St.swhile c body => (match dsWhileLoop o fname sc c body with
    | DE2.mk callE vs dl => (match dsStmts o fname sc rest with
      | DE.mk rd d2 => DE.mk (letLoopO o body vs (loopNameOfW fname vs ++ "_st") callE (loopTail rest rd)) (appendDL dl d2)))

partial def letLoopX (rb : Bool) (vs : SL) (sname : String) (callE : Expr) (rd : Expr) : Expr :=
  if rb then letLoopR vs sname callE rd else letLoopK vs sname callE rd

partial def slNil (l : SL) : Bool :=
  match l with
  | SL.nil => true
  | _ => false

partial def genName (d : Decl) : String :=
  match d with
  | Decl.funcD n _ _ _ _ => n
  | Decl.structD n _ _ _ => n
  | _ => ""

partial def dlHasName (ds : DL) (n : String) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => strEq (genName d) n || dlHasName r n

-- 兩個分支各自展開同一段後續語句，產生的同名輔助宣告只留一份
partial def mergeDL (a : DL) (b : DL) : DL :=
  match b with
  | DL.nil => a
  | DL.cons d r => if !(strEq (genName d) "") && dlHasName a (genName d) then mergeDL a r else mergeDL (appendDL a (DL.cons d DL.nil)) r

-- if 語句的分支重新賦值了外層 mut 變數或含 return：把後續語句複製到兩個分支末尾（保持尾呼叫）
partial def ifNeedsDup (e : Expr) (sc : SL) : Bool :=
  eHasDob e && (!(slNil (eCarried e sc SL.nil)) || eHasRet e)

partial def dsIfDup (o : Bool) (fname : String) (sc : SL) (e : Expr) (rest : StL) : DE :=
  match e with
  | Expr.dob ss => dsStmts o fname sc (appendStL ss rest)
  | Expr.ifE c t f => (match dsE o fname sc c with
    | DE.mk ec d0 => (match dsIfDup o fname sc t rest with
      | DE.mk et d1 => (match dsIfDup o fname sc f rest with
        | DE.mk ef d2 => DE.mk (Expr.ifE ec et ef) (appendDL d0 (mergeDL d1 d2)))))
  | Expr.mat s arms => (match dsE o fname sc s with
    | DE.mk es d0 => (match dsDupA o fname sc arms rest with
      | DEA.mk a2 d1 => DE.mk (Expr.mat es a2) (appendDL d0 d1)))
  | Expr.letE x v b => (match dsE o fname sc v with
    | DE.mk ev d0 => (match dsIfDup o fname (SL.cons x sc) b rest with
      | DE.mk eb d1 => DE.mk (Expr.letE x ev eb) (appendDL d0 d1)))
  | _ => dsStmt o fname sc (St.sexp e) rest

partial def dsDupA (o : Bool) (fname : String) (sc : SL) (arms : AL) (rest : StL) : DEA :=
  match arms with
  | AL.nil => DEA.mk AL.nil DL.nil
  | AL.cons cn vs b r => (match dsIfDup o fname (slAddVars vs sc) b rest with
    | DE.mk b2 d1 => (match dsDupA o fname sc r rest with
      | DEA.mk r2 d2 => DEA.mk (AL.cons cn vs b2 r2) (mergeDL d1 d2)))

partial def loopRB (o : Bool) (body : StL) : Bool := !o && stlHasRetDeep body

-- v2.11 Option／Except 的 do 裡、本體有 ← 或 return 的迴圈（單子迴圈）：
-- 迴圈函式回傳 M (DoR 回傳值 狀態)：正常結束 pure (DoR.cont 狀態)、return v → pure (DoR.ret v)、
-- ← 失敗直接傳出 none／error。呼叫端用 #bindM 接，DoR.ret 再往外傳（#reraiseM）。
partial def loopMo (o : Bool) (body : StL) : Bool := o && (stlHasRetDeep body || stlHasBindDeep body)

partial def loopExitM (mo : Bool) (rb : Bool) (vs : SL) (sname : String) : Expr :=
  if mo then Expr.call "pure" (EL.cons (loopExit true vs sname) EL.nil) else loopExit rb vs sname

partial def letLoopM (vs : SL) (sname : String) (callE : Expr) (rd : Expr) : Expr :=
  Expr.call "#bindM" (EL.cons callE (EL.cons (Expr.lam (SL.cons "_lmr" SL.nil)
    (Expr.mat (Expr.var "_lmr") (AL.cons "DoR.ret" (SL.cons "_rv" SL.nil) (Expr.call "#reraiseM" (EL.cons (Expr.var "_rv") EL.nil))
      (AL.cons "DoR.cont" (SL.cons "_lst" SL.nil) (letLoopK vs sname (Expr.var "_lst") rd) AL.nil)))) EL.nil))

partial def letLoopO (o : Bool) (body : StL) (vs : SL) (sname : String) (callE : Expr) (rd : Expr) : Expr :=
  if loopMo o body then letLoopM vs sname callE rd else letLoopX (loopRB o body) vs sname callE rd

partial def loopExit (rb : Bool) (vs : SL) (sname : String) : Expr :=
  if rb then Expr.call "DoR.cont" (EL.cons (ctorVal vs sname) EL.nil) else ctorVal vs sname

-- 循环之后没有语句：循环的值是 Unit
partial def loopTail (rest : StL) (rd : Expr) : Expr :=
  match rest with
  | StL.nil => Expr.call "Unit.unit" EL.nil
  | StL.cons _ _ => rd

partial def loopNameOf (fname : String) (x : String) (vs : SL) : String :=
  fname ++ "_for_" ++ x ++ joinVars vs

partial def loopNameOfW (fname : String) (vs : SL) : String :=
  fname ++ "_while" ++ joinVars vs

-- 返回：(调用表达式, 携带的变量, 生成的声明)。调用表达式的类型是循环的返回值。
partial def dsForLoop (o : Bool) (fname : String) (sc : SL) (x : String) (a : Expr) (b : Expr) (body : StL) : DE2 :=
  match dedupSL (slAppend sc (SL.cons x (SL.cons "_stop" SL.nil))) SL.nil with
  | ps => (match carriedL body sc with
    | vs => (match loopNameOf fname x vs with
      | lname0 => (match (if loopMo o body then lname0 ++ "_M" else lname0) with | lname => (match loopRB o body with
        | rb => (match dsStmts o fname ps (appendStL (jmpSts (if rb || loopMo o body then retToDoR body else body) (Expr.call lname (argsRec ps x)) (loopExitM (loopMo o body) rb vs (lname0 ++ "_st"))) (StL.cons (St.sexp (Expr.call lname (argsRec ps x))) StL.nil)) with
        | DE.mk lb d1 => DE2.mk (Expr.call lname (argsInit ps x a b)) vs
          (appendDL (loopStructs vs (lname0 ++ "_st")) (DL.cons (Decl.funcD lname ps (anyTysL ps) anyTy
            (Expr.ifE (Expr.bin "<" (Expr.var x) (Expr.var "_stop")) (subRer lb (rb || loopMo o body)) (loopExitM (loopMo o body) rb vs (lname0 ++ "_st")))) d1)))))))

partial def dsForLoopList (o : Bool) (fname : String) (sc : SL) (x : String) (e : Expr) (body : StL) : DE2 :=
  match dedupSL (slAppend sc (SL.cons x SL.nil)) SL.nil with
  | ps => (match carriedL body sc with
    | vs => (match loopNameOf fname x vs with
      | lname0 => (match (if loopMo o body then lname0 ++ "_M" else lname0) with | lname => (match loopRB o body with
        | rb => (match dsStmts o fname ps (appendStL (jmpSts (if rb || loopMo o body then retToDoR body else body) (Expr.call lname (argsRecL ps x)) (loopExitM (loopMo o body) rb vs (lname0 ++ "_st"))) (StL.cons (St.sexp (Expr.call lname (argsRecL ps x))) StL.nil)) with
        | DE.mk lb d1 => DE2.mk (Expr.call lname (argsInitL ps x (Expr.call "forInL" (EL.cons e EL.nil)))) vs
          (appendDL (loopStructs vs (lname0 ++ "_st")) (DL.cons (Decl.funcD lname ps (anyTysL ps) anyTy
            (Expr.mat (Expr.var x) (AL.cons "List.cons" (SL.cons x (SL.cons "_tl" SL.nil)) (subRer lb (rb || loopMo o body))
              (AL.cons "List.nil" SL.nil (loopExitM (loopMo o body) rb vs (lname0 ++ "_st")) AL.nil)))) d1)))))))

partial def dsWhileLoop (o : Bool) (fname : String) (sc : SL) (c : Expr) (body : StL) : DE2 :=
  match dedupSL sc SL.nil with
  | ps => (match carriedL body sc with
    | vs => (match loopNameOfW fname vs with
      | lname0 => (match (if loopMo o body then lname0 ++ "_M" else lname0) with | lname => (match dsE o fname ps c with
        | DE.mk ce d0 => (match loopRB o body with
          | rb => (match dsStmts o fname ps (appendStL (jmpSts (if rb || loopMo o body then retToDoR body else body) (Expr.call lname (varsEL ps)) (loopExitM (loopMo o body) rb vs (lname0 ++ "_st"))) (StL.cons (St.sexp (Expr.call lname (varsEL ps))) StL.nil)) with
          | DE.mk lb d1 => DE2.mk (Expr.call lname (varsEL ps)) vs (appendDL (loopStructs vs (lname0 ++ "_st")) (appendDL d0 (DL.cons (Decl.funcD lname ps (anyTysL ps) anyTy (Expr.ifE ce (subRer lb (rb || loopMo o body)) (loopExitM (loopMo o body) rb vs (lname0 ++ "_st")))) d1)))))))))
end

partial def isOptTy (t : Ty) : Bool :=
  match t with
  | Ty.con n _ => strEq n "Option" || strEq n "Except"
  | _ => false

partial def monadOf (t : Ty) : Ty :=
  match t with
  | Ty.con n args => if strEq n "Option" then Ty.con "Option" (TyL.cons anyTy TyL.nil)
    else (match args with
      | TyL.cons e _ => Ty.con n (TyL.cons e (TyL.cons anyTy TyL.nil))
      | TyL.nil => t)
  | _ => t

-- v2.11 單子迴圈函式（名稱結尾 _M）的回傳型別：與父函式同一個單子（Option ? 或 Except E ?）
partial def monoLoopRet (ret : Ty) (dx : DL) : DL :=
  match dx with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys _ body => if endsWithS n "_M" then DL.cons (Decl.funcD n ps ptys (monadOf ret) body) (monoLoopRet ret r) else DL.cons d (monoLoopRet ret r)
    | _ => DL.cons d (monoLoopRet ret r))

partial def desugarProg (cur : DL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret body => (match dsE (isOptTy ret) n ps body with
      | DE.mk b2 dx => DL.cons (Decl.funcD n ps ptys ret (subRer b2 false)) (appendDL (monoLoopRet ret dx) (desugarProg r)))
    | _ => DL.cons d (desugarProg r))

partial def expandProg (ds : DL) (cur : DL) (n : Nat) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.instD cn ity ms => DL.cons (Decl.funcD (dictName cn (tyKey ity)) SL.nil TyL.nil tNat (Expr.nat (n + 1)))
        (appendDL (expandInst ds cn ity ms) (expandProg ds r (n + 1)))
    | _ => DL.cons d (expandProg ds r (n + 1)))

partial def arrowCount (t : Ty) : Nat :=
  match t with
  | Ty.fn _ b => 1 + arrowCount b
  | _ => 0

partial def mkArgNames (k : Nat) : SL :=
  if natEq k 0 then SL.nil else SL.cons ("a" ++ natToStr k) (mkArgNames (k - 1))

-- 按字典标签（位置 + 1）分派到实例函数
-- v2.9 最後一個實例不再比對（否則預設分支的 0 會和 String 等回傳型別衝突）
partial def dlHasInst (cn : String) (ds : DL) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.instD c _ _ => strEq c cn || dlHasInst cn r
    | _ => dlHasInst cn r)

partial def dispChain (cn : String) (m : String) (args : SL) (cur : DL) (n : Nat) : Expr :=
  match cur with
  | DL.nil => Expr.nat 0
  | DL.cons d r => (match d with
    | Decl.instD c ity _ => if strEq c cn
        then (if dlHasInst cn r then Expr.ifE (Expr.bin "==" (Expr.var "d") (Expr.nat (n + 1))) (Expr.call (instNameFor cn (tyKey ity) m) (varsEL args)) (dispChain cn m args r (n + 1))
          else Expr.call (instNameFor cn (tyKey ity) m) (varsEL args))
        else dispChain cn m args r (n + 1)
    | _ => dispChain cn m args r (n + 1))

partial def dispDecl (cn : String) (m : String) (t : Ty) (all : DL) : Decl :=
  match mkArgNames (arrowCount t) with
  | args => Decl.funcD ("disp_" ++ cn ++ "_" ++ m) (SL.cons "d" args) (anyTysL (SL.cons "d" args)) anyTy (dispChain cn m args all 0)

partial def dispAll (cn : String) (ms : SL) (mtys : TyL) (all : DL) : DL :=
  match ms with
  | SL.nil => DL.nil
  | SL.cons m mr => (match mtys with
    | TyL.nil => DL.nil
    | TyL.cons t tr => DL.cons (dispDecl cn m t all) (dispAll cn mr tr all))

partial def dispatchAll (cur : DL) (all : DL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.classD cn _ ms mtys => appendDL (dispAll cn ms mtys all) (dispatchAll r all)
    | _ => dispatchAll r all)

partial def expandAll (ds : DL) : DL := appendDL (expandProg ds ds 0) (dispatchAll ds ds)

-- ============ 7. 代码生成：表达式 ============
-- 每个值在 C 中都是 V（intptr_t）。d 是 match 嵌套深度，用于生成不重名的 _s<d>/_r<d>。

def isStrE (e : Expr) : Bool :=
  match e with
  | Expr.str _ => true
  | Expr.bin op _ _ => strEq op "++"
  | Expr.call f _ => strEq f "strSub" || strEq f "natToStr" || strEq f "byteStr" || strEq f "utf8Str" || strEq f "strConcat"
  | _ => false

mutual
partial def genExpr (ds : DL) (d : Nat) (e : Expr) : String :=
  match e with
  | Expr.nat n => if n < 4611686018427387904 then "rt_small(" ++ natToStr n ++ ")" else "rt_bigFromStr(\"" ++ natToStr n ++ "\")"
  | Expr.str s => "RT_LIT(" ++ cstr s ++ ", " ++ natToStr (strLen s) ++ ")"
  | Expr.var x => genVar ds d x
  | Expr.call f xs => genCall ds d f xs
  | Expr.bin op a b => genBin ds d op a b
  | Expr.bnot a => "rt_not(" ++ genExpr ds d a ++ ")"
  | Expr.ifE c t f => "((" ++ genExpr ds d c ++ ") ? (" ++ genExpr ds d t ++ ") : (" ++ genExpr ds d f ++ "))"
  | Expr.mat s arms => genMatch ds d s arms
  | Expr.lam _ _ => "((V)0)"
  | Expr.dob _ => "((V)0)"
  | Expr.clo nm np caps => "rt_clo((void*)clo_" ++ mangle nm ++ ", " ++ natToStr np ++ ", " ++ natToStr (elLen caps) ++ ", " ++ capsArr ds d caps ++ ")"
  | Expr.letE x v b => "({ V _l" ++ natToStr d ++ " = " ++ genExpr ds d v ++ "; V " ++ cvar x ++ " = _l" ++ natToStr d ++ "; " ++ genExpr (DL.cons (Decl.localD x) ds) d b ++ "; })"

partial def genVar (ds : DL) (d : Nat) (x : String) : String :=
  if isLocalIn ds x then cvar x
  else if strEq x "arrEmpty" then "rt_arrEmpty()"
  else if strEq x "baEmpty" then "rt_baEmpty()"
  else if hasDot x then (if isUpperStart x then genCall ds d x EL.nil else genProj ds x)
  else if isUpperStart x then genCall ds d x EL.nil
  else if natEq (fnArity ds x) 1 then genCall ds d x EL.nil
  else cvar x

partial def genCall (ds : DL) (d : Nat) (f : String) (xs : EL) : String :=
  if strEq f "Bool.true" then "rt_small(1)"
  else if startsWith f "#F:" then "rt_fbox(" ++ strSub f 3 (strLen f) ++ ")"
  else if strEq f "Bool.false" then "0"
  else if startsWith f "#ext:" then strSub f 5 (strLen f) ++ "(" ++ genArgs ds d xs ++ ")"
  else if isLocalIn ds f && !(elNil xs) then applyTextS (cvar f) ds d xs
  else if strEq f "IO.println" then "rt_println(" ++ genArgs ds d xs ++ ")"
  else if strEq f "IO.print" then "rt_print(" ++ genArgs ds d xs ++ ")"
  else if strEq f "IO.eprint" then "rt_eprint(" ++ genArgs ds d xs ++ ")"
  else if strEq f "IO.eprintln" then "rt_eprintln(" ++ genArgs ds d xs ++ ")"
  else if strEq f "IO.FS.readFile" then "rt_readfileV(" ++ genArgs ds d xs ++ ")"
  else if strEq f "toString" then "rt_natToStr(" ++ genArgs ds d xs ++ ")"
  else if strEq f "pure" then genIdArg ds d xs
  else if strEq f "Unit.unit" then "((V)0)"
  else if strEq f "Char.toNat" || strEq f "Char.ofNat" then genIdArg ds d xs
  else if isBuiltin f then "rt_" ++ f ++ "(" ++ genArgs ds d xs ++ ")"
  else if 0 < ctorTag ds f then "c_" ++ mangle f ++ "(" ++ genArgs ds d xs ++ ")"
  else if 0 < fnArity ds f then genFnCall ds d f xs (fnArity ds f - 1)
  else "__undefined_" ++ mangle f

partial def genFnCall (ds : DL) (d : Nat) (f : String) (xs : EL) (p : Nat) : String :=
  if elLen xs <= p then "f_" ++ mangle f ++ "(" ++ genArgs ds d xs ++ ")"
  else applyTextS ("f_" ++ mangle f ++ "(" ++ genArgs ds d (takeEL xs p) ++ ")") ds d (dropEL xs p)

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

partial def applyTextS (c : String) (ds : DL) (d : Nat) (xs : EL) : String :=
  match xs with
  | EL.nil => "rt_ap0(" ++ c ++ ")"
  | EL.cons a EL.nil => "rt_ap1(" ++ c ++ ", " ++ genExpr ds d a ++ ")"
  | EL.cons a (EL.cons b EL.nil) => "rt_ap2(" ++ c ++ ", " ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  | EL.cons a (EL.cons b (EL.cons e EL.nil)) => "rt_ap3(" ++ c ++ ", " ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ", " ++ genExpr ds d e ++ ")"
  | _ => "rt_apply(" ++ c ++ ", " ++ natToStr (elLen xs) ++ ", (V[]){" ++ genArgs ds d xs ++ "})"

partial def genStrEq (ds : DL) (d : Nat) (op : String) (a : Expr) (b : Expr) : String :=
  if strEq op "==" then "rt_strEq(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else "(!rt_strEq(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ "))"

partial def genBin (ds : DL) (d : Nat) (op : String) (a : Expr) (b : Expr) : String :=
  if (strEq op "==" || strEq op "!=") && (isStrE a || isStrE b) then genStrEq ds d op a b
  else if strEq op "+" then "rt_nadd(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "-" then "rt_nsub(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "*" then "rt_nmul(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "/" then "rt_ndiv(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "%" then "rt_nmod(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if isBitOp op then "rt_nBit(" ++ arithCodeC op ++ ", " ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "<" then "rt_nlt(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "<=" then "rt_nle(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op ">" then "rt_ngt(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op ">=" then "rt_nge(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "==" then "rt_neq(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else if strEq op "!=" then "(!rt_neq(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ "))"
  else if strEq op "&&" then "((rt_truthy(" ++ genExpr ds d a ++ ")) ? rt_b(" ++ genExpr ds d b ++ ") : 0)"
  else if strEq op "||" then "((rt_truthy(" ++ genExpr ds d a ++ ")) ? rt_small(1) : rt_b(" ++ genExpr ds d b ++ "))"
  else if strEq op "++" then "rt_strCat(" ++ genExpr ds d a ++ ", " ++ genExpr ds d b ++ ")"
  else "(" ++ genExpr ds d a ++ " " ++ op ++ " " ++ genExpr ds d b ++ ")"

partial def genMatch (ds : DL) (d : Nat) (s : Expr) (arms : AL) : String :=
  "({ Node *_s" ++ natToStr d ++ " = (Node*)(" ++ genExpr ds (d + 1) s ++ "); V _r" ++ natToStr d ++ " = 0; switch (_s" ++ natToStr d ++ "->tag) { " ++ genArms ds d arms ++ "} _r" ++ natToStr d ++ "; })"

partial def genArms (ds : DL) (d : Nat) (arms : AL) : String :=
  match arms with
  | AL.nil => ""
  | AL.cons cn vs body rest => genArm ds d cn vs body ++ genArms ds d rest

partial def scrutBind (d : Nat) (vs : SL) : String :=
  match vs with
  | SL.nil => ""
  | SL.cons v _ => "V " ++ cvar v ++ " = (V)_s" ++ natToStr d ++ "; "

partial def genArm (ds : DL) (d : Nat) (cn : String) (vs : SL) (body : Expr) : String :=
  if strEq cn "_" then "default: { " ++ scrutBind d vs ++ "_r" ++ natToStr d ++ " = " ++ genExpr (addLocals vs ds) (d + 1) body ++ "; break; } "
  else "case " ++ caseTag ds cn ++ ": { " ++ bindVars d vs 0 ++ "_r" ++ natToStr d ++ " = " ++ genExpr (addLocals vs ds) (d + 1) body ++ "; break; } "
end

-- ============ 7b. 語句式 IR 降階（v2.1） ============
-- Expr → 語句（明確暫存變數、while/switch/continue）→ C 文字。
-- 不再使用 GNU 語句運算式 ({ ... })；純式仍內聯為 C 運算式。

structure CodeR where
  code : String
  nxt : Nat
  deriving Inhabited

structure CodeA where
  code : String
  nxt : Nat
  temps : List String
  deriving Inhabited

def tmpN (n : Nat) : String := "_t" ++ natToStr n

def declTmp (x : String) : String := "V " ++ x ++ " = 0;\n"

partial def joinL (sep : String) (xs : List String) : String :=
  match xs with
  | [] => ""
  | [a] => a
  | a :: b :: r => a ++ sep ++ joinL sep (b :: r)

partial def listLen (xs : List String) : Nat :=
  match xs with
  | [] => 0
  | _ :: r => 1 + listLen r

partial def takeL (k : Nat) (xs : List String) : List String :=
  match xs with
  | [] => []
  | a :: r => if natEq k 0 then [] else List.cons a (takeL (k - 1) r)

partial def dropL (k : Nat) (xs : List String) : List String :=
  match xs with
  | [] => []
  | _ :: r => if natEq k 0 then xs else dropL (k - 1) r

-- 閉包呼叫：依 arity 選 rt_ap0..3 特化，否則退回泛用 rt_apply
def applyCall (c : String) (as : List String) : String :=
  match as with
  | [] => "rt_ap0(" ++ c ++ ")"
  | [a0] => "rt_ap1(" ++ c ++ ", " ++ a0 ++ ")"
  | [a0, a1] => "rt_ap2(" ++ c ++ ", " ++ a0 ++ ", " ++ a1 ++ ")"
  | [a0, a1, a2] => "rt_ap3(" ++ c ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ")"
  | _ => "rt_apply(" ++ c ++ ", " ++ natToStr (listLen as) ++ ", (V[]){" ++ joinL ", " as ++ "})"

mutual
-- 純式（可安全內聯為 C 運算式、無副作用、不產生語句）
-- v2.10 運算式裡 if 的巢狀層數是否小於 k（太深就改用語句，避免 C 括號過深）
partial def depthLt (e : Expr) (k : Nat) : Bool :=
  if natEq k 0 then false
  else (match e with
    | Expr.ifE c t f => depthLt c (k - 1) && depthLt t (k - 1) && depthLt f (k - 1)
    | Expr.bin _ a b => depthLt a (k - 1) && depthLt b (k - 1)
    | Expr.bnot a => depthLt a (k - 1)
    | Expr.call _ xs => depthLtL xs (k - 1)
    | Expr.letE _ v b => depthLt v (k - 1) && depthLt b (k - 1)
    | Expr.mat sc _ => depthLt sc (k - 1)
    | _ => true)

partial def depthLtL (xs : EL) (k : Nat) : Bool :=
  match xs with
  | EL.nil => true
  | EL.cons h t => depthLt h k && depthLtL t k

-- 可內聯成一行 C 運算式：純、if 不太深、整體巢狀不太深
partial def inlE (e : Expr) : Bool := isPureE e && ifDepthLt e 8 && depthLt e 40

partial def ifDepthLt (e : Expr) (k : Nat) : Bool :=
  if natEq k 0 then false
  else (match e with
    | Expr.ifE c t f => ifDepthLt c (k - 1) && ifDepthLt t (k - 1) && ifDepthLt f (k - 1)
    | Expr.bin _ a b => ifDepthLt a k && ifDepthLt b k
    | Expr.bnot a => ifDepthLt a k
    | Expr.call _ xs => ifDepthLtL xs k
    | _ => true)

partial def ifDepthLtL (xs : EL) (k : Nat) : Bool :=
  match xs with
  | EL.nil => true
  | EL.cons h t => ifDepthLt h k && ifDepthLtL t k

partial def isPureE (e : Expr) : Bool :=
  match e with
  | Expr.nat _ => true
  | Expr.str _ => true
  | Expr.var _ => true
  | Expr.call _ xs => allPureEL xs
  | Expr.bin _ a b => isPureE a && isPureE b
  | Expr.bnot a => isPureE a
  | Expr.ifE c t f => isPureE c && isPureE t && isPureE f
  | Expr.mat _ _ => false
  | Expr.letE _ _ _ => false
  | Expr.lam _ _ => true
  | Expr.clo _ _ caps => allPureEL caps
  | Expr.dob _ => false

partial def allPureEL (xs : EL) : Bool :=
  match xs with
  | EL.nil => true
  | EL.cons h t => isPureE h && allPureEL t
end

def isSimpleE (e : Expr) : Bool :=
  match e with
  | Expr.var _ => true
  | Expr.nat _ => true
  | Expr.str _ => true
  | _ => false

-- 依引數清單（C 文字）生成直接呼叫/建構/內建；與 genCall 的派發一致
def callTextFn (f : String) (as : List String) (p : Nat) : String :=
  if listLen as <= p then "f_" ++ mangle f ++ "(" ++ joinL ", " as ++ ")"
  else applyCall ("f_" ++ mangle f ++ "(" ++ joinL ", " (takeL p as) ++ ")") (dropL p as)

def callTextC (ds : DL) (f : String) (as : List String) (csv : String) : String :=
  if strEq f "Bool.true" then "rt_small(1)"
  else if startsWith f "#F:" then "rt_fbox(" ++ strSub f 3 (strLen f) ++ ")"
  else if strEq f "Bool.false" then "0"
  else if startsWith f "#ext:" then strSub f 5 (strLen f) ++ "(" ++ csv ++ ")"
  else if isLocalIn ds f then applyCall (cvar f) as
  else if strEq f "IO.println" then "rt_println(" ++ csv ++ ")"
  else if strEq f "IO.print" then "rt_print(" ++ csv ++ ")"
  else if strEq f "IO.eprint" then "rt_eprint(" ++ csv ++ ")"
  else if strEq f "IO.eprintln" then "rt_eprintln(" ++ csv ++ ")"
  else if strEq f "IO.FS.readFile" then "rt_readfileV(" ++ csv ++ ")"
  else if strEq f "toString" then "rt_natToStr(" ++ csv ++ ")"
  else if strEq f "pure" then (match as with
    | [a] => a
    | _ => "0")
  else if strEq f "Unit.unit" then "0"
  else if strEq f "Char.toNat" || strEq f "Char.ofNat" then (match as with
    | [a] => a
    | _ => "0")
  else if isBuiltin f then "rt_" ++ f ++ "(" ++ csv ++ ")"
  else if 0 < ctorTag ds f then "c_" ++ mangle f ++ "(" ++ csv ++ ")"
  else if 0 < fnArity ds f then
    callTextFn f as (fnArity ds f - 1)
  else "__undefined_" ++ mangle f

def callText (ds : DL) (f : String) (as : List String) : String :=
  callTextC ds f as (joinL ", " as)

-- 二元運算文字（引數已降階為 C 文字）
def binText (op : String) (strcmp : Bool) (a : String) (b : String) : String :=
  if strcmp && strEq op "==" then "rt_strEq(" ++ a ++ ", " ++ b ++ ")"
  else if strcmp && strEq op "!=" then "(!rt_strEq(" ++ a ++ ", " ++ b ++ "))"
  else if strEq op "+" then "rt_nadd(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "-" then "rt_nsub(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "*" then "rt_nmul(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "/" then "rt_ndiv(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "%" then "rt_nmod(" ++ a ++ ", " ++ b ++ ")"
  else if isBitOp op then "rt_nBit(" ++ arithCodeC op ++ ", " ++ a ++ ", " ++ b ++ ")"
  else if strEq op "<" then "rt_nlt(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "<=" then "rt_nle(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op ">" then "rt_ngt(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op ">=" then "rt_nge(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "==" then "rt_neq(" ++ a ++ ", " ++ b ++ ")"
  else if strEq op "!=" then "(!rt_neq(" ++ a ++ ", " ++ b ++ "))"
  else if strEq op "++" then "rt_strCat(" ++ a ++ ", " ++ b ++ ")"
  else "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"

partial def genArgL (ds : DL) (d : Nat) (xs : EL) : List String :=
  match xs with
  | EL.nil => []
  | EL.cons h t => List.cons (genExpr ds d h) (genArgL ds d t)

partial def bindVarsT (ds : DL) (ts : String) (vs : SL) (i : Nat) : String :=
  match vs with
  | SL.nil => ""
  | SL.cons v rest =>
    (if strEq v "_" then "" else (if isLocalIn ds v then cvar v ++ " = " else "V " ++ cvar v ++ " = ") ++ "((Node*)(" ++ ts ++ "))->f[" ++ natToStr i ++ "];\n") ++ bindVarsT ds ts rest (i + 1)

partial def scrutBindT (ds : DL) (ts : String) (vs : SL) : String :=
  match vs with
  | SL.nil => ""
  | SL.cons v _ => (if strEq v "_" then "" else (if isLocalIn ds v then cvar v ++ " = " else "V " ++ cvar v ++ " = ") ++ "(" ++ ts ++ ");\n")

partial def assignParams (ps : SL) (ts : List String) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p r =>
    (match ts with
    | [] => ""
    | h :: t => cvar p ++ " = " ++ h ++ ";\n" ++ assignParams r t)

mutual
partial def hasSelfTailA (f : String) (arms : AL) : Bool :=
  match arms with
  | AL.nil => false
  | AL.cons _ _ body rest => hasSelfTail f body || hasSelfTailA f rest

partial def hasSelfTail (f : String) (e : Expr) : Bool :=
  match e with
  | Expr.call g _ => strEq g f
  | Expr.ifE _ t f2 => hasSelfTail f t || hasSelfTail f f2
  | Expr.mat _ arms => hasSelfTailA f arms
  | Expr.letE _ _ b => hasSelfTail f b
  | _ => false
end

partial def hasDefaultA (arms : AL) : Bool :=
  match arms with
  | AL.nil => false
  | AL.cons cn _ _ rest => strEq cn "_" || hasDefaultA rest

def dfltCode (dflt : Bool) (n : Nat) : CodeR :=
  if dflt then CodeR.mk "" n else CodeR.mk "default: {\nreturn 0;\n}\n" n

mutual
-- 把引數全部降階為暫存（用於非純呼叫）
partial def lowerArgs (ds : DL) (n : Nat) (xs : EL) : CodeA :=
  match xs with
  | EL.nil => CodeA.mk "" n []
  | EL.cons h t =>
    (let tv := tmpN n;
     let c1 := lowerV ds (n + 1) h tv;
     let c2 := lowerArgs ds c1.nxt t;
     CodeA.mk (declTmp tv ++ c1.code ++ c2.code) c2.nxt (List.cons tv c2.temps))

partial def lowerArms (ds : DL) (n : Nat) (ts : String) (arms : AL) (dst : String) : CodeR :=
  match arms with
  | AL.nil => CodeR.mk "" n
  | AL.cons cn vs body rest =>
    (let c1 := lowerV (addLocals vs ds) n body dst;
     let b := if strEq cn "_" then ("default: {\n" ++ scrutBindT ds ts vs ++ c1.code ++ "}\n")
              else ("case " ++ caseTag ds cn ++ ": {\n" ++ bindVarsT ds ts vs 0 ++ c1.code ++ "break;\n}\n")
     let c2 := lowerArms ds c1.nxt ts rest dst;
     CodeR.mk (b ++ c2.code) c2.nxt)

-- 值模式：讓 dst 持有 e 的值（dst 必須已宣告）
partial def lowerV (ds : DL) (n : Nat) (e : Expr) (dst : String) : CodeR :=
  if inlE e then CodeR.mk (dst ++ " = " ++ genExpr ds 0 e ++ ";\n") n
  else
    (match e with
    | Expr.ifE c t f =>
      (if isPureE c then lowerVIf ds n e dst
       else
         (let tc := tmpN n;
          let c1 := lowerV ds (n + 1) c tc;
          let c2 := lowerV ds c1.nxt t dst;
          let c3 := lowerV ds c2.nxt f dst;
          CodeR.mk (declTmp tc ++ c1.code ++ "if (rt_truthy(" ++ tc ++ ")) {\n" ++ c2.code ++ "} else {\n" ++ c3.code ++ "}\n") c3.nxt))
    | Expr.mat s arms =>
      (if isSimpleE s then
         (let sv := genExpr ds 0 s;
          let c2 := lowerArms ds n sv arms dst;
          CodeR.mk ("switch (((Node*)(" ++ sv ++ "))->tag) {\n" ++ c2.code ++ "}\n") c2.nxt)
       else
         (let ts := tmpN n;
          let c1 := lowerV ds (n + 1) s ts;
          let c2 := lowerArms ds c1.nxt ts arms dst;
          CodeR.mk (declTmp ts ++ c1.code ++ "switch (((Node*)(" ++ ts ++ "))->tag) {\n" ++ c2.code ++ "}\n") c2.nxt))
    | Expr.letE x v b =>
      (let ds2 := addLocals (SL.cons x SL.nil) ds;
       (if isPureE v then
          (let vv := genExpr ds 0 v;
           let c2 := lowerV ds2 n b dst;
           (if isLocalIn ds x then
              CodeR.mk (cvar x ++ " = " ++ vv ++ ";\n" ++ c2.code) c2.nxt
            else
              CodeR.mk ("{\nV " ++ cvar x ++ " = " ++ vv ++ ";\n" ++ c2.code ++ "}\n") c2.nxt))
        else
          (let t := tmpN n;
           let c1 := lowerV ds (n + 1) v t;
           let c2 := lowerV ds2 c1.nxt b dst;
           (if isLocalIn ds x then
              CodeR.mk (declTmp t ++ c1.code ++ cvar x ++ " = " ++ t ++ ";\n" ++ c2.code) c2.nxt
            else
              CodeR.mk (declTmp t ++ c1.code ++ "{\n" ++ declTmp (cvar x) ++ cvar x ++ " = " ++ t ++ ";\n" ++ c2.code ++ "}\n") c2.nxt))))
    | Expr.bin op a b =>
      (let pa := inlE a;
       let ta := if pa then genExpr ds 0 a else tmpN n;
       let c1 := if pa then CodeR.mk "" n else lowerV ds (n + 1) a ta;
       let m1 := c1.nxt;
       let pb := inlE b;
       let tb := if pb then genExpr ds 0 b else tmpN m1;
       let c2 := if pb then CodeR.mk "" m1 else lowerV ds (m1 + 1) b tb;
       let da := if pa then "" else declTmp ta;
       let db := if pb then "" else declTmp tb;
       (if strEq op "&&" then
          CodeR.mk (da ++ c1.code ++ db ++ c2.code ++ dst ++ " = (rt_truthy(" ++ ta ++ ") ? rt_b(" ++ tb ++ ") : 0);\n") c2.nxt
        else if strEq op "||" then
          CodeR.mk (da ++ c1.code ++ db ++ c2.code ++ dst ++ " = (rt_truthy(" ++ ta ++ ") ? rt_small(1) : rt_b(" ++ tb ++ "));\n") c2.nxt
        else
          CodeR.mk (da ++ c1.code ++ db ++ c2.code ++ dst ++ " = " ++ binText op ((strEq op "==" || strEq op "!=") && (isStrE a || isStrE b)) ta tb ++ ";\n") c2.nxt))
    | Expr.bnot a =>
      (if isPureE a then
         CodeR.mk (dst ++ " = rt_not(" ++ genExpr ds 0 a ++ ");\n") n
       else
         (let ta := tmpN n;
          let c1 := lowerV ds (n + 1) a ta;
          CodeR.mk (declTmp ta ++ c1.code ++ dst ++ " = rt_not(" ++ ta ++ ");\n") c1.nxt))
    | Expr.clo nm np caps =>
      (let ca := lowerArgs ds n caps;
       let arr := if natEq (listLen ca.temps) 0 then "(V[]){0}" else "(V[]){" ++ joinL ", " ca.temps ++ ", 0}";
       CodeR.mk (ca.code ++ dst ++ " = rt_clo((void*)clo_" ++ mangle nm ++ ", " ++ natToStr np ++ ", " ++ natToStr (listLen ca.temps) ++ ", " ++ arr ++ ");\n") ca.nxt)
    | Expr.call f xs =>
      (if isLocalIn ds f && !(elNil xs) then
         (let ca := lowerArgs ds n xs;
          CodeR.mk (ca.code ++ dst ++ " = " ++ applyCall (cvar f) ca.temps ++ ";\n") ca.nxt)
       else
         (let ca := lowerArgs ds n xs;
          CodeR.mk (ca.code ++ dst ++ " = " ++ callText ds f ca.temps ++ ";\n") ca.nxt))
    | _ => CodeR.mk (dst ++ " = 0;\n") n)

partial def lowerTArms (ds : DL) (n : Nat) (ts : String) (arms : AL) (dflt : Bool) (fname : String) (ps : SL) : CodeR :=
  match arms with
  | AL.nil => dfltCode dflt n
  | AL.cons cn vs body rest =>
    (let c1 := lowerT (addLocals vs ds) n body fname ps;
     let b := if strEq cn "_" then ("default: {\n" ++ scrutBindT ds ts vs ++ c1.code ++ "}\n")
              else ("case " ++ caseTag ds cn ++ ": {\n" ++ bindVarsT ds ts vs 0 ++ c1.code ++ "}\n")
     let c2 := lowerTArms ds c1.nxt ts rest dflt fname ps;
     CodeR.mk (b ++ c2.code) c2.nxt)

-- v2.10 純條件的 if／else if 鏈攤平成 C 的 else if（不再每層多一組括號）
partial def lowerVIf (ds : DL) (n : Nat) (e : Expr) (dst : String) : CodeR :=
  match e with
  | Expr.ifE c t f =>
    (let c2 := lowerV ds n t dst;
     (match f with
      | Expr.ifE c4 _ _ => if isPureE c4 then
          (let c3 := lowerVIf ds c2.nxt f dst;
           CodeR.mk ("if (rt_truthy(" ++ genExpr ds 0 c ++ ")) {\n" ++ c2.code ++ "} else " ++ c3.code) c3.nxt)
        else
          (let c3 := lowerV ds c2.nxt f dst;
           CodeR.mk ("if (rt_truthy(" ++ genExpr ds 0 c ++ ")) {\n" ++ c2.code ++ "} else {\n" ++ c3.code ++ "}\n") c3.nxt)
      | _ =>
          (let c3 := lowerV ds c2.nxt f dst;
           CodeR.mk ("if (rt_truthy(" ++ genExpr ds 0 c ++ ")) {\n" ++ c2.code ++ "} else {\n" ++ c3.code ++ "}\n") c3.nxt)))
  | _ => lowerV ds n e dst

-- 尾模式：產生以 continue（自尾呼叫）或 return 結尾的語句
partial def lowerT (ds : DL) (n : Nat) (e : Expr) (fname : String) (ps : SL) : CodeR :=
  match e with
  | Expr.call g xs => (if strEq g fname && !(isLocalIn ds fname) && natEq (elLen xs) (slLen ps) then
      (let ca := lowerArgs ds n xs;
       CodeR.mk (ca.code ++ assignParams ps ca.temps ++ "continue;\n") ca.nxt)
    else
      (let t := tmpN n;
       let c1 := lowerV ds (n + 1) e t;
       CodeR.mk (declTmp t ++ c1.code ++ "return " ++ t ++ ";\n") c1.nxt))
  | Expr.ifE c t f =>
    (let tc := tmpN n;
     let c1 := lowerV ds (n + 1) c tc;
     let c2 := lowerT ds c1.nxt t fname ps;
     let c3 := lowerT ds c2.nxt f fname ps;
     CodeR.mk (declTmp tc ++ c1.code ++ "if (rt_truthy(" ++ tc ++ ")) {\n" ++ c2.code ++ "}\n" ++ c3.code) c3.nxt)
  | Expr.mat s arms =>
    (let ts := tmpN n;
     let c1 := lowerV ds (n + 1) s ts;
     let c2 := lowerTArms ds c1.nxt ts arms (hasDefaultA arms) fname ps;
     CodeR.mk (declTmp ts ++ c1.code ++ "switch (((Node*)(" ++ ts ++ "))->tag) {\n" ++ c2.code ++ "}\n") c2.nxt)
  | Expr.letE x v b =>
    (let t := tmpN n;
     let c1 := lowerV ds (n + 1) v t;
     let ds2 := addLocals (SL.cons x SL.nil) ds;
     let c2 := lowerT ds2 c1.nxt b fname ps;
     (if isLocalIn ds x then
        CodeR.mk (declTmp t ++ c1.code ++ cvar x ++ " = " ++ t ++ ";\n" ++ c2.code) c2.nxt
      else
        CodeR.mk (declTmp t ++ c1.code ++ "{\n" ++ declTmp (cvar x) ++ cvar x ++ " = " ++ t ++ ";\n" ++ c2.code ++ "}\n") c2.nxt))
  | _ =>
    (let t := tmpN n;
     let c1 := lowerV ds (n + 1) e t;
     CodeR.mk (declTmp t ++ c1.code ++ "return " ++ t ++ ";\n") c1.nxt)
end

-- v3.12：尾端位置的 a || f x、a && f x 改寫成 if，讓自我遞迴變成迴圈（長串列上不會用完堆疊）
mutual
partial def tailBoolA (arms : AL) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons cn vs body rest => AL.cons cn vs (tailBool body) (tailBoolA rest)

partial def tailBool (e : Expr) : Expr :=
  match e with
  | Expr.bin op a b =>
    if strEq op "||" then Expr.ifE a (Expr.call "Bool.true" EL.nil) (tailBool b)
    else if strEq op "&&" then Expr.ifE a (tailBool b) (Expr.call "Bool.false" EL.nil)
    else e
  | Expr.ifE c t f => Expr.ifE c (tailBool t) (tailBool f)
  | Expr.mat x arms => Expr.mat x (tailBoolA arms)
  | Expr.letE x v b => Expr.letE x v (tailBool b)
  | _ => e
end

-- 函式主體：尾迴圈或直線語句
def genFnBody (ds : DL) (fname : String) (ps : SL) (body0 : Expr) : String :=
  let body := if hasSelfTail fname (tailBool body0) then tailBool body0 else body0;
  let ct := lowerT ds 0 body fname ps;
  let cv := lowerV ds 0 body "_r";
  if hasSelfTail fname body then
    "V _r = 0;\nwhile (1) {\n" ++ ct.code ++ "}\nreturn _r;\n"
  else
    "V _r = 0;\n" ++ cv.code ++ "return _r;\n"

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
  | CL.cons cn ar _ _ rest => genCtorFn (tn ++ "." ++ cn) ar i ++ genCtorList tn rest (i + 1)

def genCtorD (d : Decl) : String :=
  match d with
  | Decl.inductiveD tn _ cl => genCtorList tn cl 0
  | Decl.structD sn sl _ _ => genCtorFn (sn ++ ".mk") (slLen sl) 0
  | _ => ""

partial def genCtorsL (ds : DL) : List String :=
  match ds with
  | DL.nil => List.nil
  | DL.cons d rest => List.cons (genCtorD d) (genCtorsL rest)

partial def genCtorsAll (ds : DL) : String := strConcat (genCtorsL ds)

def extProto (b : Expr) (ps : SL) : String :=
  match b with
  | Expr.call f _ => if startsWith f "#ext:" then "V " ++ strSub f 5 (strLen f) ++ "(" ++ paramsDecl ps ++ ");\n" else ""
  | _ => ""

def genProtoD (d : Decl) : String :=
  match d with
  | Decl.funcD n ps _ _ b => extProto b ps ++ "V f_" ++ mangle n ++ "(" ++ paramsDecl ps ++ ");\n"
  | Decl.lamD nm caps ps _ => "V f_" ++ mangle nm ++ "(" ++ paramsDecl (slAppend caps ps) ++ ");\nstatic V clo_" ++ mangle nm ++ "(V, V *);\n"
  | _ => ""

partial def genProtosL (ds : DL) : List String :=
  match ds with
  | DL.nil => List.nil
  | DL.cons d rest => List.cons (genProtoD d) (genProtosL rest)

partial def genProtosAll (ds : DL) : String := strConcat (genProtosL ds)

-- v2.2：零參數、回傳非 IO 且型別已標註的定義（常數）只求值一次（CAF 快取）。
-- 本體移入 static caf_<名>；f_<名> 第一次呼叫時求值並登記為 GC 根。
def isCafRet (n : String) (ret : Ty) : Bool :=
  if strEq n "main" then false
  else (match ret with
    | Ty.con tn _ => !(strEq tn "IO") && !(strEq tn "?")
    | Ty.fn _ _ => true
    | _ => false)

def genFnD (ds : DL) (d : Decl) : String :=
  match d with
  | Decl.funcD n ps _ ret body =>
    if slLen ps == 0 && isCafRet n ret then
      "static V caf_" ++ mangle n ++ "(void) {\n" ++ genFnBody ds n ps body ++ "}\nV f_" ++ mangle n ++ "(void) { static V c = 0; static int d = 0; if (!d) { c = caf_" ++ mangle n ++ "(); d = 1; rt_root(&c); } return c; }\n"
    else "V f_" ++ mangle n ++ "(" ++ paramsDecl ps ++ ") {\n" ++ genFnBody (addLocals ps ds) n ps body ++ "}\n"
  | Decl.lamD nm caps ps body => "V f_" ++ mangle nm ++ "(" ++ paramsDecl (slAppend caps ps) ++ ") {\n" ++ genFnBody (addLocals (slAppend caps ps) ds) nm (slAppend caps ps) body ++ "}\nstatic V clo_" ++ mangle nm ++ "(V self, V *a) { return f_" ++ mangle nm ++ "(" ++ cloArgsFrom 0 (slLen caps) (slLen ps) ++ "); }\n"
  | Decl.errD => "#error syntax error\n"
  | _ => ""

partial def genFnsL (ds : DL) (cur : DL) : List String :=
  match cur with
  | DL.nil => List.nil
  | DL.cons d rest => List.cons (genFnD ds d) (genFnsL ds rest)

def genFnsAll (ds : DL) : String := strConcat (genFnsL (withIdx ds) ds)

partial def mainUnit (ds : DL) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ ret _ => if strEq n "main" then (match ret with
      | Ty.con un _ => strEq un "Unit"
      | _ => false) else mainUnit r
    | _ => mainUnit r)

partial def mainArgsRet (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => (match d with
    | Decl.funcD n _ ptys ret _ => if strEq n "main" then (match ptys with
      | TyL.cons (Ty.con ln _) _ => if strEq ln "List" then (match ret with
          | Ty.con rn _ => rn
          | _ => "?")
        else ""
      | _ => "") else mainArgsRet r
    | _ => mainArgsRet r)

def argvDriver (rn : String) : String :=
  "int main(int argc, char **argv) { rt_gcinit(__builtin_frame_address(0)); if (getenv(\"LEAN0_MEM\")) atexit(rt_memstat); V a = c_List_nil(); for (int i = argc - 1; i >= 1; i--) a = c_List_cons(rt_mk(argv[i], strlen(argv[i])), a); V r = f_main(a); " ++
  (if strEq rn "Unit" then "(void)r; return 0; }\n" else "return rt_isS(r) ? (int)rt_getS(r) : 1; }\n")

def genDriver (ds : DL) : String :=
  if !(strEq (mainArgsRet ds) "") && natEq (fnArity ds "compile") 0 then argvDriver (mainArgsRet ds)
  else if natEq (fnArity ds "main") 1 then (if mainUnit ds then "int main(void) { rt_gcinit(__builtin_frame_address(0)); if (getenv(\"LEAN0_MEM\")) atexit(rt_memstat); f_main(); return 0; }\n" else "int main(void) { rt_gcinit(__builtin_frame_address(0)); if (getenv(\"LEAN0_MEM\")) atexit(rt_memstat); rt_println(rt_natToStr(f_main())); return 0; }\n")
  else if natEq (fnArity ds "compile") 4 then "int main(int argc, char **argv) { rt_gcinit(__builtin_frame_address(0)); if (getenv(\"LEAN0_MEM\")) atexit(rt_memstat); const char *o = getenv(\"LEAN0_OPTS\"); V opts = rt_mk(o ? o : \"\", o ? strlen(o) : 0); V dep = argc > 2 ? rt_readfile(argv[argc - 2]) : rt_mk(\"\", 0); rt_print(f_compile(rt_readfile(argv[argc - 1]), dep, opts)); return 0; }\n"
  else ""

-- ============ 9. C 运行时（prelude）与入口 ============

-- v2.4 用到 libm 的 Float 函式時在開頭定義 LEAN0_LIBM（runtime 只在此時引用 sqrt/exp 等）
partial def needsLibm (ds : DL) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => strEq n "Float.sqrt" || strEq n "Float.exp" || strEq n "Float.log" || strEq n "Float.sin" || strEq n "Float.cos" || strEq n "Float.pow" || needsLibm r
    | _ => needsLibm r)

def libmDef (ds : DL) : String := if needsLibm ds then "#define LEAN0_LIBM 1\n" else ""

def prelude : String := "#include <stdio.h>\n" ++
"#include <stdlib.h>\n" ++
"#include <string.h>\n" ++
"#include <stdint.h>\n" ++
"#include <setjmp.h>\n" ++
"typedef intptr_t V;\n" ++
"typedef struct { long n; const char *p; } Str;\n" ++
"typedef struct { long tag; V f[]; } Node;\n" ++
"typedef struct { long n; unsigned int d[]; } Big;\n" ++
"#define RT_SEG 65536\n" ++
"#define RT_SMALLMAX 4096\n" ++
"#define RT_NCLS 48\n" ++
"#define RT_HB 16384\n" ++
"#define RT_MINGC 67108864\n" ++
"typedef struct RtChunk { struct RtChunk *next; char *start; char *end; size_t osz; size_t nobj; int cls; int ns; int large; unsigned char lmark; unsigned char *mark; } RtChunk;\n" ++
"typedef struct RtSE { uintptr_t seg; RtChunk *c; struct RtSE *next; } RtSE;\n" ++
"typedef struct { const char *k; Str *s; } RtLit;\n" ++
"typedef struct {\n" ++
"  int init, gcoff, gcfix; char *stackbase;\n" ++
"  RtSE *ht[RT_HB]; RtChunk *chunks; void *freel[2][RT_NCLS]; size_t csz[RT_NCLS];\n" ++
"  char *segp, *sege; void *segfree; uintptr_t lo, hi;\n" ++
"  size_t since, thresh, mingc, live, heap, peak; unsigned long long total, ngc;\n" ++
"  V **roots; size_t nroots, croots; uintptr_t *mstk; size_t msp, mcap;\n" ++
"  RtLit *lits; size_t nlits, clits;\n" ++
"} RtHeap;\n" ++
"RtHeap rt_H __attribute__((weak)) = {0};\n" ++
"static void rt_hinit(void) {\n" ++
"  RtHeap *H = &rt_H; int i;\n" ++
"  static const size_t big[16] = {320, 384, 448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096};\n" ++
"  for (i = 0; i < 32; i++) H->csz[i] = 8 * (i + 1);\n" ++
"  for (i = 0; i < 16; i++) H->csz[32 + i] = big[i];\n" ++
"  H->mingc = RT_MINGC; H->lo = ~(uintptr_t)0; H->hi = 0;\n" ++
"  { const char *g = getenv(\"LEAN0_GC\"); if (g && strcmp(g, \"0\") == 0) H->gcoff = 1; else if (g && atol(g) > 0) { H->mingc = (size_t)atol(g); H->gcfix = 1; } }\n" ++
"  H->thresh = H->mingc;\n" ++
"  H->init = 1;\n" ++
"}\n" ++
"static int rt_clsOf(size_t n) { int i; if (n <= 256) return n == 0 ? 0 : (int)((n - 1) >> 3); for (i = 32; i < RT_NCLS; i++) if (n <= rt_H.csz[i]) return i; return RT_NCLS - 1; }\n" ++
"static void rt_bounds(char *a, char *b) { if ((uintptr_t)a < rt_H.lo) rt_H.lo = (uintptr_t)a; if ((uintptr_t)b > rt_H.hi) rt_H.hi = (uintptr_t)b; }\n" ++
"static void rt_htadd(char *a, char *b, RtChunk *c) { uintptr_t s; for (s = (uintptr_t)a >> 16; s <= ((uintptr_t)b - 1) >> 16; s++) { RtSE *e = (RtSE*)malloc(sizeof(RtSE)); e->seg = s; e->c = c; e->next = rt_H.ht[s & (RT_HB - 1)]; rt_H.ht[s & (RT_HB - 1)] = e; } rt_bounds(a, b); }\n" ++
"static void rt_htdel(char *a, char *b, RtChunk *c) { uintptr_t s; for (s = (uintptr_t)a >> 16; s <= ((uintptr_t)b - 1) >> 16; s++) { RtSE **pp = &rt_H.ht[s & (RT_HB - 1)]; while (*pp) { if ((*pp)->seg == s && (*pp)->c == c) { RtSE *d = *pp; *pp = d->next; free(d); break; } pp = &(*pp)->next; } } }\n" ++
"static RtChunk *rt_find(uintptr_t w, size_t *idx) {\n" ++
"  RtSE *e; if (w < rt_H.lo || w >= rt_H.hi) return 0;\n" ++
"  for (e = rt_H.ht[(w >> 16) & (RT_HB - 1)]; e; e = e->next) if (e->seg == (w >> 16)) { RtChunk *c = e->c; if (w >= (uintptr_t)c->start && w < (uintptr_t)c->end) { *idx = c->large ? 0 : (w - (uintptr_t)c->start) / c->osz; return c; } }\n" ++
"  return 0;\n" ++
"}\n" ++
"static char *rt_newseg(void) {\n" ++
"  char *s; RtHeap *H = &rt_H;\n" ++
"  if (H->segfree) { s = (char*)H->segfree; H->segfree = *(void**)s; return s; }\n" ++
"  if (H->segp == H->sege) { char *r = (char*)malloc(RT_SEG * 65); if (!r) { fputs(\"lean0: out of memory\", stderr); fputc(10, stderr); exit(1); } H->segp = (char*)(((uintptr_t)r + RT_SEG - 1) & ~(uintptr_t)(RT_SEG - 1)); H->sege = H->segp + RT_SEG * 64; }\n" ++
"  s = H->segp; H->segp += RT_SEG; return s;\n" ++
"}\n" ++
"static void rt_gc(void);\n" ++
"static void rt_maybegc(void) { if (!rt_H.gcoff && rt_H.stackbase && rt_H.since >= rt_H.thresh) rt_gc(); }\n" ++
"static void rt_refill(int cls, int ns) {\n" ++
"  RtHeap *H = &rt_H; char *seg; RtChunk *c; size_t osz, n, i; char *p; void *fl;\n" ++
"  rt_maybegc(); if (H->freel[ns][cls]) return;\n" ++
"  seg = rt_newseg(); c = (RtChunk*)seg; osz = H->csz[cls];\n" ++
"  n = (RT_SEG - sizeof(RtChunk) - 16) / (osz + 1);\n" ++
"  for (;;) { char *st = (char*)(((uintptr_t)(seg + sizeof(RtChunk) + n) + 15) & ~(uintptr_t)15); if (st + n * osz <= seg + RT_SEG) { c->start = st; break; } n--; }\n" ++
"  c->mark = (unsigned char*)(seg + sizeof(RtChunk)); memset(c->mark, 0, n);\n" ++
"  c->end = c->start + n * osz; c->osz = osz; c->nobj = n; c->cls = cls; c->ns = ns; c->large = 0;\n" ++
"  c->next = H->chunks; H->chunks = c; rt_htadd(seg, seg + RT_SEG, c); H->heap += RT_SEG; if (H->heap > H->peak) H->peak = H->heap;\n" ++
"  fl = H->freel[ns][cls];\n" ++
"  for (i = n; i > 0; i--) { p = c->start + (i - 1) * osz; *(uintptr_t*)p = ~(uintptr_t)fl; fl = p; }\n" ++
"  H->freel[ns][cls] = fl;\n" ++
"}\n" ++
"static void *rt_allocL(size_t n, int ns) {\n" ++
"  RtHeap *H = &rt_H; RtChunk *c; char *p;\n" ++
"  rt_maybegc();\n" ++
"  c = (RtChunk*)malloc(sizeof(RtChunk)); p = (char*)malloc(n); if (!c || !p) { fputs(\"lean0: out of memory\", stderr); fputc(10, stderr); exit(1); }\n" ++
"  c->start = p; c->end = p + n; c->osz = n; c->nobj = 1; c->cls = -1; c->ns = ns; c->large = 1; c->lmark = 0; c->mark = &c->lmark;\n" ++
"  c->next = H->chunks; H->chunks = c; rt_htadd(p, p + n, c);\n" ++
"  H->since += n; H->total += n; H->heap += n; if (H->heap > H->peak) H->peak = H->heap;\n" ++
"  if (!ns) memset(p, 0, n);\n" ++
"  return p;\n" ++
"}\n" ++
"static void *rt_allocK(size_t n, int ns) {\n" ++
"  RtHeap *H = &rt_H; int cls; void *p; size_t sz;\n" ++
"  if (!H->init) rt_hinit();\n" ++
"  if (n > RT_SMALLMAX) return rt_allocL(n, ns);\n" ++
"  cls = rt_clsOf(n);\n" ++
"  if (!H->freel[ns][cls]) rt_refill(cls, ns);\n" ++
"  p = H->freel[ns][cls]; H->freel[ns][cls] = (void*)~(*(uintptr_t*)p);\n" ++
"  sz = H->csz[cls]; H->since += sz; H->total += sz;\n" ++
"  if (!ns) memset(p, 0, sz);\n" ++
"  return p;\n" ++
"}\n" ++
"static void *rt_alloc(size_t n) { return rt_allocK(n, 0); }\n" ++
"static void rt_root(V *p) {\n" ++
"  RtHeap *H = &rt_H;\n" ++
"  if (H->nroots == H->croots) { H->croots = H->croots ? H->croots * 2 : 64; H->roots = (V**)realloc(H->roots, H->croots * sizeof(V*)); }\n" ++
"  H->roots[H->nroots++] = p;\n" ++
"}\n" ++
"static void rt_markw(uintptr_t w) {\n" ++
"  RtHeap *H = &rt_H; size_t i; RtChunk *c = rt_find(w, &i);\n" ++
"  if (!c || c->mark[i]) return;\n" ++
"  c->mark[i] = 1;\n" ++
"  if (c->ns) return;\n" ++
"  if (H->msp + 2 > H->mcap) { H->mcap = H->mcap ? H->mcap * 2 : 4096; H->mstk = (uintptr_t*)realloc(H->mstk, H->mcap * sizeof(uintptr_t)); }\n" ++
"  H->mstk[H->msp++] = (uintptr_t)(c->start + i * c->osz); H->mstk[H->msp++] = c->osz;\n" ++
"}\n" ++
"static void rt_drain(void) {\n" ++
"  RtHeap *H = &rt_H;\n" ++
"  while (H->msp > 0) { size_t n = H->mstk[--H->msp] / sizeof(uintptr_t); uintptr_t *p = (uintptr_t*)H->mstk[--H->msp]; size_t k; for (k = 0; k < n; k++) rt_markw(p[k]); }\n" ++
"}\n" ++
"static void __attribute__((noinline)) rt_markstack(void) {\n" ++
"  volatile uintptr_t here = 0; uintptr_t *p = (uintptr_t*)(((uintptr_t)&here) & ~(uintptr_t)7); uintptr_t *e = (uintptr_t*)rt_H.stackbase;\n" ++
"  for (; p < e; p++) { rt_markw(*p); rt_drain(); }\n" ++
"}\n" ++
"static void rt_sweep(void) {\n" ++
"  RtHeap *H = &rt_H; RtChunk **pp = &H->chunks; size_t live = 0, i;\n" ++
"  memset(H->freel, 0, sizeof H->freel);\n" ++
"  while (*pp) {\n" ++
"    RtChunk *c = *pp;\n" ++
"    if (c->large) {\n" ++
"      if (c->lmark) { c->lmark = 0; live += c->osz; pp = &c->next; }\n" ++
"      else { *pp = c->next; rt_htdel(c->start, c->end, c); H->heap -= c->osz; free(c->start); free(c); }\n" ++
"    } else {\n" ++
"      size_t used = 0; void *fl = H->freel[c->ns][c->cls]; void *keep = fl;\n" ++
"      for (i = c->nobj; i > 0; i--) { if (c->mark[i - 1]) { c->mark[i - 1] = 0; used++; } else { char *p = c->start + (i - 1) * c->osz; *(uintptr_t*)p = ~(uintptr_t)fl; fl = p; } }\n" ++
"      if (used == 0) { char *seg = (char*)c; *pp = c->next; rt_htdel(seg, seg + RT_SEG, c); H->heap -= RT_SEG; *(void**)seg = H->segfree; H->segfree = seg; H->freel[c->ns][c->cls] = keep; }\n" ++
"      else { H->freel[c->ns][c->cls] = fl; live += used * c->osz; pp = &c->next; }\n" ++
"    }\n" ++
"  }\n" ++
"  H->live = live;\n" ++
"}\n" ++
"static void __attribute__((noinline)) rt_gc(void) {\n" ++
"  RtHeap *H = &rt_H; jmp_buf jb; size_t i;\n" ++
"  setjmp(jb); __builtin_unwind_init();\n" ++
"  rt_markstack();\n" ++
"  for (i = 0; i < H->nroots; i++) { rt_markw((uintptr_t)*H->roots[i]); rt_drain(); }\n" ++
"  rt_sweep();\n" ++
"  H->ngc++; H->since = 0; H->thresh = (H->gcfix || H->live < H->mingc) ? H->mingc : H->live;\n" ++
"}\n" ++
"static void rt_gcinit(void *base) { if (!rt_H.init) rt_hinit(); rt_H.stackbase = (char*)base; }\n" ++
"static void rt_memstat(void) { fprintf(stderr, \"[lean0-mem] total=%llu chunks=%llu gc=%llu live=%llu peak=%llu\", rt_H.total, (unsigned long long)(rt_H.peak / RT_SEG), rt_H.ngc, (unsigned long long)rt_H.live, (unsigned long long)rt_H.peak); fputc(10, stderr); }\n" ++
"typedef struct { long n; const char *p; V l, r; } RtRope;\n" ++
"static void rt_flat(Str *s);\n" ++
"static inline __attribute__((always_inline)) Str *rt_s(V v) { Str *s = (Str *)v; if (__builtin_expect(s->p == 0, 0)) rt_flat(s); return s; }\n" ++
"static inline __attribute__((always_inline)) long rt_sn(V v) { return ((Str *)v)->n; }\n" ++
"static V rt_mkS(long n) { Str *s = (Str*)rt_allocK(sizeof(Str) + n + 1, 1); char *q = (char*)(s + 1); q[n] = 0; s->n = n; s->p = q; return (V)s; }\n" ++
"static void rt_flat(Str *s) {\n" ++
"  long n = s->n, pos = n, sp = 0, cap = 64; V buf = rt_mkS(n); char *q = (char*)((Str*)buf)->p;\n" ++
"  V *stk = (V*)malloc(cap * sizeof(V));\n" ++
"  stk[sp++] = (V)s;\n" ++
"  while (sp > 0) {\n" ++
"    Str *x = (Str*)stk[--sp];\n" ++
"    if (x->p) { pos -= x->n; memcpy(q + pos, x->p, x->n); }\n" ++
"    else { RtRope *r = (RtRope*)x; if (sp + 2 > cap) { cap *= 2; stk = (V*)realloc(stk, cap * sizeof(V)); } stk[sp++] = r->l; stk[sp++] = r->r; }\n" ++
"  }\n" ++
"  free(stk);\n" ++
"  ((RtRope*)s)->l = 0; ((RtRope*)s)->r = 0; s->p = q;\n" ++
"}\n" ++
"static V rt_mk(const char *p, long n) { V v = rt_mkS(n); memcpy((char*)rt_s(v)->p, p, n); return v; }\n" ++
"static V rt_lit(const char *p, long n) {\n" ++
"  RtHeap *H = &rt_H; size_t h, m; Str *s;\n" ++
"  if (H->nlits * 2 >= H->clits) { size_t oc = H->clits, nc = oc ? oc * 2 : 1024, k; RtLit *nt = (RtLit*)calloc(nc, sizeof(RtLit)); for (k = 0; k < oc; k++) if (H->lits[k].k) { h = ((uintptr_t)H->lits[k].k >> 3) & (nc - 1); while (nt[h].k) h = (h + 1) & (nc - 1); nt[h] = H->lits[k]; } free(H->lits); H->lits = nt; H->clits = nc; }\n" ++
"  m = H->clits - 1; h = ((uintptr_t)p >> 3) & m;\n" ++
"  while (H->lits[h].k) { if (H->lits[h].k == p) return (V)H->lits[h].s; h = (h + 1) & m; }\n" ++
"  s = (Str*)malloc(sizeof(Str)); s->n = n; s->p = p; H->lits[h].k = p; H->lits[h].s = s; H->nlits++;\n" ++
"  return (V)s;\n" ++
"}\n" ++
"#define RT_LIT(p, n) ({ static V rt_lc_ = 0; rt_lc_ ? rt_lc_ : (rt_lc_ = rt_lit(p, n)); })\n" ++
"static V rt_node(long tag, long n, V *f) { Node *x = (Node*)rt_allocK(sizeof(Node) + n * sizeof(V), 0); long i; x->tag = tag; for (i = 0; i < n; i++) x->f[i] = f[i]; return (V)x; }\n" ++
"static inline __attribute__((always_inline)) int rt_isS(V v) { return (v & 1) != 0 || v == 0; }\n" ++
"static inline __attribute__((always_inline)) long long rt_getS(V v) { return v == 0 ? 0 : ((long long)v) >> 1; }\n" ++
"static inline __attribute__((always_inline)) V rt_small(long long v) { return v == 0 ? 0 : (V)((((unsigned long long)v) << 1) | 1); }\n" ++
"#define RT_SMAX 4611686018427387903LL\n" ++
"static Big *rt_bigN(long n) { Big *b = (Big*)rt_allocK(sizeof(Big) + (n > 0 ? n : 1) * sizeof(unsigned int), 1); b->n = n > 0 ? n : 1; { long i; for (i = 0; i < b->n; i++) b->d[i] = 0; } return b; }\n" ++
"static Big *rt_trimB(Big *b) { while (b->n > 1 && b->d[b->n - 1] == 0) b->n--; return b; }\n" ++
"static V rt_fromBig(Big *b) { rt_trimB(b); if (b->n == 0 || (b->n == 1 && b->d[0] == 0)) return 0; if (b->n == 1) return rt_small((long long)b->d[0]); if (b->n == 2 && b->d[1] < 1073741824u) { long long v = (long long)b->d[0] + ((long long)b->d[1] << 30); if (v <= RT_SMAX) return rt_small(v); } return (V)b; }\n" ++
"static Big *rt_toBig(V v) { if (rt_isS(v)) { long long x = rt_getS(v); Big *b = rt_bigN(3); b->d[0] = (unsigned int)(x & 0x3FFFFFFF); b->d[1] = (unsigned int)(((unsigned long long)x >> 30) & 0x3FFFFFFF); b->d[2] = (unsigned int)((unsigned long long)x >> 60); return rt_trimB(b); } return (Big*)v; }\n" ++
"static V rt_fromLL(long long v) { if (v <= RT_SMAX) return rt_small(v); Big *b = rt_bigN(3); unsigned long long u = (unsigned long long)v; b->d[0] = (unsigned int)(u & 0x3FFFFFFF); b->d[1] = (unsigned int)((u >> 30) & 0x3FFFFFFF); b->d[2] = (unsigned int)(u >> 60); return rt_fromBig(b); }\n" ++
"static int rt_bigcmp(Big *a, Big *b) { if (a->n != b->n) return a->n < b->n ? -1 : 1; long i; for (i = a->n - 1; i >= 0; i--) if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1; return 0; }\n" ++
"static __attribute__((noinline)) int rt_cmpVslow(V a, V b) { return rt_bigcmp(rt_toBig(a), rt_toBig(b)); }\n" ++
"static inline __attribute__((always_inline)) int rt_cmpV(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); return x < y ? -1 : (x > y ? 1 : 0); } return rt_cmpVslow(a, b); }\n" ++
"static V rt_bigadd(Big *a, Big *b) { long n = (a->n > b->n ? a->n : b->n) + 1; Big *r = rt_bigN(n); unsigned int c = 0; long i; for (i = 0; i < n; i++) { unsigned int t = c; if (i < a->n) t += a->d[i]; if (i < b->n) t += b->d[i]; r->d[i] = t & 0x3FFFFFFFu; c = t >> 30; } return rt_fromBig(r); }\n" ++
"static Big *rt_bigsubB(Big *a, Big *b) { Big *r = rt_bigN(a->n); long i; unsigned int br = 0; for (i = 0; i < a->n; i++) { long long t = (long long)a->d[i] - br - (i < b->n ? (long long)b->d[i] : 0); if (t < 0) { t += 1073741824LL; br = 1; } else br = 0; r->d[i] = (unsigned int)t; } return rt_trimB(r); }\n" ++
"static V rt_bigmul(Big *a, Big *b) { long n = a->n + b->n; Big *r = rt_bigN(n); long i, j; for (i = 0; i < n; i++) r->d[i] = 0; for (i = 0; i < a->n; i++) { unsigned long long c = 0; for (j = 0; j < b->n; j++) { unsigned long long t = (unsigned long long)a->d[i] * b->d[j] + r->d[i + j] + c; r->d[i + j] = (unsigned int)(t & 0x3FFFFFFFull); c = t >> 30; } long k = i + b->n; while (c && k < n) { unsigned long long t = r->d[k] + c; r->d[k] = (unsigned int)(t & 0x3FFFFFFFull); c = t >> 30; k++; } } return rt_fromBig(r); }\n" ++
"static Big *rt_shl1(Big *b, unsigned int bit) { Big *r = rt_bigN(b->n + 1); long i; unsigned int c = bit; for (i = 0; i < b->n; i++) { unsigned int nv = ((b->d[i] << 1) | c) & 0x3FFFFFFFu; c = (b->d[i] >> 29) & 1u; r->d[i] = nv; } r->d[b->n] = c; return rt_trimB(r); }\n" ++
"static unsigned int rt_bit(Big *b, long i) { if (i < 0 || i >= b->n * 30) return 0; return (b->d[i / 30] >> (i % 30)) & 1u; }\n" ++
"static void rt_divmod(Big *a, Big *b, Big **qo, Big **ro) { Big *q = rt_bigN(a->n); Big *r = rt_bigN(1); long bit; for (bit = a->n * 30 - 1; bit >= 0; bit--) { r = rt_shl1(r, rt_bit(a, bit)); if (rt_bigcmp(r, b) >= 0) { r = rt_bigsubB(r, b); q->d[bit / 30] |= (1u << (bit % 30)); } } *qo = rt_trimB(q); *ro = rt_trimB(r); }\n" ++
"static __attribute__((noinline)) V rt_naddslow(V a, V b) { return rt_bigadd(rt_toBig(a), rt_toBig(b)); }\n" ++
"static inline __attribute__((always_inline)) V rt_nadd(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); unsigned long long r = (unsigned long long)x + (unsigned long long)y; if (r <= (unsigned long long)RT_SMAX) return rt_small((long long)r); } return rt_naddslow(a, b); }\n" ++
"static __attribute__((noinline)) V rt_nsubslow(V a, V b) { int c = rt_cmpV(a, b); if (c <= 0) return 0; return rt_fromBig(rt_bigsubB(rt_toBig(a), rt_toBig(b))); }\n" ++
"static inline __attribute__((always_inline)) V rt_nsub(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); return x >= y ? rt_small(x - y) : 0; } return rt_nsubslow(a, b); }\n" ++
"static __attribute__((noinline)) V rt_nmulslow(V a, V b) { return rt_bigmul(rt_toBig(a), rt_toBig(b)); }\n" ++
"static inline __attribute__((always_inline)) V rt_nmul(V a, V b) { if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); if (x == 0 || y == 0) return 0; unsigned long long r; if (!__builtin_mul_overflow((unsigned long long)x, (unsigned long long)y, &r) && r <= (unsigned long long)RT_SMAX) return rt_small((long long)r); } return rt_nmulslow(a, b); }\n" ++
"static __attribute__((noinline)) V rt_ndivslow(V a, V b) { Big *qa, *ra; rt_divmod(rt_toBig(a), rt_toBig(b), &qa, &ra); return rt_fromBig(qa); }\n" ++
"static inline __attribute__((always_inline)) V rt_ndiv(V a, V b) { if (rt_isS(b) && rt_getS(b) == 0) return 0; if (rt_isS(a) && rt_isS(b)) { long long y = rt_getS(b); return rt_small(rt_getS(a) / y); } return rt_ndivslow(a, b); }\n" ++
"static __attribute__((noinline)) V rt_nmodslow(V a, V b) { Big *qa, *ra; rt_divmod(rt_toBig(a), rt_toBig(b), &qa, &ra); return rt_fromBig(ra); }\n" ++
"static inline __attribute__((always_inline)) V rt_nmod(V a, V b) { if (rt_isS(b) && rt_getS(b) == 0) return a; if (rt_isS(a) && rt_isS(b)) { long long y = rt_getS(b); return rt_small(rt_getS(a) % y); } return rt_nmodslow(a, b); }\n" ++
"static inline __attribute__((always_inline)) V rt_nlt(V a, V b) { return rt_cmpV(a, b) < 0 ? rt_small(1) : 0; }\n" ++
"static inline __attribute__((always_inline)) V rt_nle(V a, V b) { return rt_cmpV(a, b) <= 0 ? rt_small(1) : 0; }\n" ++
"static inline __attribute__((always_inline)) V rt_ngt(V a, V b) { return rt_cmpV(a, b) > 0 ? rt_small(1) : 0; }\n" ++
"static inline __attribute__((always_inline)) V rt_nge(V a, V b) { return rt_cmpV(a, b) >= 0 ? rt_small(1) : 0; }\n" ++
"static inline __attribute__((always_inline)) V rt_neq(V a, V b) { return rt_cmpV(a, b) == 0 ? rt_small(1) : 0; }\n" ++
"static inline __attribute__((always_inline)) V rt_natEq(V a, V b) { return rt_neq(a, b); }\n" ++
"static inline __attribute__((always_inline)) int rt_truthy(V v) { return v != 0; }\n" ++
"static inline __attribute__((always_inline)) V rt_not(V v) { return v ? 0 : rt_small(1); }\n" ++
"static inline __attribute__((always_inline)) V rt_b(V v) { return v ? rt_small(1) : 0; }\n" ++
"static V rt_bigFromStr(const char *s) { long len = strlen(s); V acc = 0; long i; for (i = 0; i < len; i++) acc = rt_nadd(rt_nmul(acc, rt_small(10)), rt_small(s[i] - '0')); return acc; }\n" ++
"static V rt_natToStr(V v) { if (rt_isS(v)) { char buf[32]; snprintf(buf, sizeof buf, \"%lld\", rt_getS(v)); return rt_mk(buf, strlen(buf)); } Big *b = (Big*)v; if (b->n == 0 || (b->n == 1 && b->d[0] == 0)) return rt_mk(\"0\", 1); unsigned int *t = (unsigned int*)malloc(b->n * sizeof(unsigned int)); long n = b->n, i, j; for (i = 0; i < n; i++) t[i] = b->d[i]; char *out = (char*)malloc(n * 10 + 4); long pos = 0; while (n > 0) { unsigned long long rem = 0; for (j = n - 1; j >= 0; j--) { unsigned long long cur = (rem << 30) | t[j]; t[j] = (unsigned int)(cur / 1000000000ull); rem = cur % 1000000000ull; } while (n > 0 && t[n - 1] == 0) n--; char tmp[16]; int L = snprintf(tmp, sizeof tmp, n > 0 ? \"%09llu\" : \"%llu\", rem); for (j = L - 1; j >= 0; j--) out[pos++] = tmp[j]; } long lo = 0, hi = pos - 1; while (lo < hi) { char c = out[lo]; out[lo] = out[hi]; out[hi] = c; lo++; hi--; } V r = rt_mk(out, pos); free(t); free(out); return r; }\n" ++
"static V rt_strLen(V s) { return rt_small(rt_sn(s)); }\n" ++
"static V rt_strByte(V s, V i) { long long k = rt_getS(i); return k < rt_s(s)->n ? rt_small((unsigned char)rt_s(s)->p[k]) : 0; }\n" ++
"static V rt_strSub(V s, V i, V j) { long n = rt_s(s)->n; long long ii = rt_getS(i), jj = rt_getS(j); if (jj > n) jj = n; if (ii >= jj) return rt_mk(\"\", 0); return rt_mk(rt_s(s)->p + ii, jj - ii); }\n" ++
"static V rt_strCat(V a, V b) { long na = rt_sn(a), nb = rt_sn(b); V r; char *q; if (na == 0) return b; if (nb == 0) return a; if (na + nb > 256) { RtRope *x = (RtRope*)rt_allocK(sizeof(RtRope), 0); x->n = na + nb; x->p = 0; x->l = a; x->r = b; return (V)x; } r = rt_mkS(na + nb); q = (char*)rt_s(r)->p; memcpy(q, rt_s(a)->p, na); memcpy(q + na, rt_s(b)->p, nb); return r; }\n" ++
"static V rt_strConcat(V xs) { long total = 0, pos = 0; V p = xs, r; char *q; while (((Node*)p)->tag != 0) { total += rt_s(((Node*)p)->f[0])->n; p = ((Node*)p)->f[1]; } r = rt_mkS(total); q = (char*)rt_s(r)->p; p = xs; while (((Node*)p)->tag != 0) { V s = ((Node*)p)->f[0]; long n = rt_s(s)->n; memcpy(q + pos, rt_s(s)->p, n); pos += n; p = ((Node*)p)->f[1]; } return r; }\n" ++
"static V rt_readfile(const char *path) { FILE *f = fopen(path, \"rb\"); long n; V r; if (!f) { fprintf(stderr, \"cannot open %s\", path); fputc(10, stderr); exit(1); } fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET); r = rt_mkS(n); if (fread((char*)rt_s(r)->p, 1, n, f) != (size_t)n) { fprintf(stderr, \"cannot read %s\", path); fputc(10, stderr); exit(1); } fclose(f); return r; }\n" ++
"static V rt_strEq(V a, V b) { return rt_s(a)->n == rt_s(b)->n && memcmp(rt_s(a)->p, rt_s(b)->p, rt_s(a)->n) == 0 ? rt_small(1) : 0; }\n" ++
"static V rt_clo(void *fp, V np, V nc, V *caps) { V f[64]; long i; f[0] = (V)fp; f[1] = np; for (i = 0; i < nc; i++) f[2 + i] = caps[i]; return rt_node(1000000007L, 2 + nc, f); } static V rt_apply(V c, V n, V *a) { Node *x = (Node *)c; if (n != x->f[1]) exit(1); return ((V (*)(V, V *))(void *)x->f[0])(c, a); } static V rt_ap0(V c) { Node *x = (Node *)c; return ((V (*)(V, V *))(void *)x->f[0])(c, 0); } static V rt_ap1(V c, V a0) { Node *x = (Node *)c; V a[1]; a[0] = a0; return ((V (*)(V, V *))(void *)x->f[0])(c, a); } static V rt_ap2(V c, V a0, V a1) { Node *x = (Node *)c; V a[2]; a[0] = a0; a[1] = a1; return ((V (*)(V, V *))(void *)x->f[0])(c, a); } static V rt_ap3(V c, V a0, V a1, V a2) { Node *x = (Node *)c; V a[3]; a[0] = a0; a[1] = a1; a[2] = a2; return ((V (*)(V, V *))(void *)x->f[0])(c, a); }\n" ++
"static V rt_println(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); fputc(10, stdout); return 0; }\n" ++
"static V rt_eprint(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stderr); return 0; }\n" ++
"static V rt_eprintln(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stderr); fputc(10, stderr); return 0; }\n" ++
"static V rt_readfileV(V path) { return rt_readfile(rt_s(path)->p); }\n" ++
"static V rt_print(V s) { fwrite(rt_s(s)->p, 1, rt_s(s)->n, stdout); return 0; }\n" ++
"static V rt_byteStr(V b) { char c = (char)rt_getS(b); return rt_mk(&c, 1); }\n" ++
"static V rt_utf8Str(V n) { long long x = rt_getS(n); char q[4]; long k = 0; if (x < 0x80) q[k++] = (char)x; else if (x < 0x800) { q[k++] = (char)(0xC0 | (x >> 6)); q[k++] = (char)(0x80 | (x & 0x3F)); } else if (x < 0x10000) { q[k++] = (char)(0xE0 | (x >> 12)); q[k++] = (char)(0x80 | ((x >> 6) & 0x3F)); q[k++] = (char)(0x80 | (x & 0x3F)); } else { q[k++] = (char)(0xF0 | (x >> 18)); q[k++] = (char)(0x80 | ((x >> 12) & 0x3F)); q[k++] = (char)(0x80 | ((x >> 6) & 0x3F)); q[k++] = (char)(0x80 | (x & 0x3F)); } return rt_mk(q, k); }\n" ++
"#define RT_ARR 1000000009L\n" ++
"#define RT_AN 1000000010L\n" ++
"typedef struct { long tag; long cnt; long shift; Node *root; Node *tail; } RtArr;\n" ++
"static Node *rt_anew(long n) { Node *x = (Node*)rt_allocK(sizeof(Node) + n * sizeof(V), 0); long i; x->tag = RT_AN; for (i = 0; i < n; i++) x->f[i] = 0; return x; }\n" ++
"static Node *rt_acopy(Node *s, long n, long m) { Node *x = rt_anew(m); long i; for (i = 0; i < n && i < m; i++) x->f[i] = s->f[i]; return x; }\n" ++
"static V rt_amk(long cnt, long shift, Node *root, Node *tail) { RtArr *a = (RtArr*)rt_allocK(sizeof(RtArr), 0); a->tag = RT_ARR; a->cnt = cnt; a->shift = shift; a->root = root; a->tail = tail; return (V)a; }\n" ++
"static long rt_atoff(long cnt) { return cnt < 32 ? 0 : ((cnt - 1) >> 5) << 5; }\n" ++
"static long rt_idx(V i) { if (i == 0) return 0; if (i & 1) return (long)(i >> 1); return -1; }\n" ++
"static V rt_arrEmpty(void) { return rt_amk(0, 5, rt_anew(32), rt_anew(0)); }\n" ++
"static V rt_arrSize(V v) { return rt_small(((RtArr*)v)->cnt); }\n" ++
"static Node *rt_aleaf(RtArr *a, long i) { Node *n; long lv; if (i >= rt_atoff(a->cnt)) return a->tail; n = a->root; for (lv = a->shift; lv > 0; lv -= 5) n = (Node*)n->f[(i >> lv) & 31]; return n; }\n" ++
"static V rt_arrPanic(void) { fputs(\"PANIC: index out of bounds\", stderr); fputc(10, stderr); return 0; }\n" ++
"static V rt_arrGet(V v, V iv) { RtArr *a = (RtArr*)v; long i = rt_idx(iv); if (i < 0 || i >= a->cnt) return rt_arrPanic(); return rt_aleaf(a, i)->f[i & 31]; }\n" ++
"static Node *rt_anewpath(long lv, Node *n) { Node *r; if (lv == 0) return n; r = rt_anew(32); r->f[0] = (V)rt_anewpath(lv - 5, n); return r; }\n" ++
"static Node *rt_apushtail(long cnt, long lv, Node *p, Node *t) { long sub = ((cnt - 1) >> lv) & 31; Node *r = rt_acopy(p, 32, 32); if (lv == 5) r->f[sub] = (V)t; else { Node *c = (Node*)p->f[sub]; r->f[sub] = (V)(c ? rt_apushtail(cnt, lv - 5, c, t) : rt_anewpath(lv - 5, t)); } return r; }\n" ++
"static V rt_arrPush(V v, V x) {\n" ++
"  RtArr *a = (RtArr*)v; long cnt = a->cnt, tl = cnt - rt_atoff(cnt); Node *nt, *nr; long sh = a->shift;\n" ++
"  if (tl < 32) { nt = rt_acopy(a->tail, tl, tl + 1); nt->f[tl] = x; return rt_amk(cnt + 1, sh, a->root, nt); }\n" ++
"  if ((cnt >> 5) > (1L << sh)) { nr = rt_anew(32); nr->f[0] = (V)a->root; nr->f[1] = (V)rt_anewpath(sh, a->tail); sh += 5; }\n" ++
"  else nr = rt_apushtail(cnt, sh, a->root, a->tail);\n" ++
"  nt = rt_anew(1); nt->f[0] = x; return rt_amk(cnt + 1, sh, nr, nt);\n" ++
"}\n" ++
"static Node *rt_aassoc(long lv, Node *n, long i, V x) { Node *r = rt_acopy(n, 32, 32); if (lv == 0) r->f[i & 31] = x; else { long sub = (i >> lv) & 31; r->f[sub] = (V)rt_aassoc(lv - 5, (Node*)n->f[sub], i, x); } return r; }\n" ++
"static V rt_arrSet(V v, V iv, V x) {\n" ++
"  RtArr *a = (RtArr*)v; long i = rt_idx(iv), off = rt_atoff(a->cnt);\n" ++
"  if (i < 0 || i >= a->cnt) { rt_arrPanic(); return v; }\n" ++
"  if (i >= off) { Node *nt = rt_acopy(a->tail, a->cnt - off, a->cnt - off); nt->f[i - off] = x; return rt_amk(a->cnt, a->shift, a->root, nt); }\n" ++
"  return rt_amk(a->cnt, a->shift, rt_aassoc(a->shift, a->root, i, x), a->tail);\n" ++
"}\n" ++
"static Node *rt_apoptail(long cnt, long lv, Node *n) {\n" ++
"  long sub = ((cnt - 2) >> lv) & 31; Node *r;\n" ++
"  if (lv > 5) { Node *c = rt_apoptail(cnt, lv - 5, (Node*)n->f[sub]); if (!c && sub == 0) return 0; r = rt_acopy(n, 32, 32); r->f[sub] = (V)c; return r; }\n" ++
"  if (sub == 0) return 0;\n" ++
"  r = rt_acopy(n, 32, 32); r->f[sub] = 0; return r;\n" ++
"}\n" ++
"static V rt_arrPop(V v) {\n" ++
"  RtArr *a = (RtArr*)v; long cnt = a->cnt, off = rt_atoff(cnt), sh = a->shift; Node *nt, *nr;\n" ++
"  if (cnt == 0) return v;\n" ++
"  if (cnt == 1) return rt_arrEmpty();\n" ++
"  if (cnt - off > 1) { nt = rt_acopy(a->tail, cnt - off - 1, cnt - off - 1); return rt_amk(cnt - 1, sh, a->root, nt); }\n" ++
"  nt = rt_aleaf(a, cnt - 2); nr = rt_apoptail(cnt, sh, a->root); if (!nr) nr = rt_anew(32);\n" ++
"  if (sh > 5 && nr->f[1] == 0) { nr = (Node*)nr->f[0]; sh -= 5; }\n" ++
"  return rt_amk(cnt - 1, sh, nr, nt);\n" ++
"}\n" ++
"static V rt_arrToList(V v) { RtArr *a = (RtArr*)v; long i; V r = rt_node(0, 0, 0); for (i = a->cnt - 1; i >= 0; i--) { V f[2]; f[0] = rt_aleaf(a, i)->f[i & 31]; f[1] = r; r = rt_node(1, 2, f); } return r; }\n" ++
"static V rt_forInL(V v) { if (v && !(v & 1) && ((Node*)v)->tag == RT_ARR) return rt_arrToList(v); return v; }\n" ++
"static unsigned long long rt_toU64(V v) { if (rt_isS(v)) return (unsigned long long)rt_getS(v); { Big *b = (Big*)v; unsigned long long u = 0; if (b->n > 0) u |= b->d[0]; if (b->n > 1) u |= (unsigned long long)b->d[1] << 30; if (b->n > 2) u |= (unsigned long long)b->d[2] << 60; return u; } }\n" ++
"static V rt_fromU64(unsigned long long u) { if (u <= (unsigned long long)RT_SMAX) return rt_small((long long)u); { Big *b = rt_bigN(3); b->d[0] = (unsigned int)(u & 0x3FFFFFFF); b->d[1] = (unsigned int)((u >> 30) & 0x3FFFFFFF); b->d[2] = (unsigned int)(u >> 60); return rt_fromBig(b); } }\n" ++
"static unsigned long long rt_umask(long bits) { return bits >= 64 ? ~0ULL : ((1ULL << bits) - 1); }\n" ++
"static V rt_uOfNat(V bv, V n) { return rt_fromU64(rt_toU64(n) & rt_umask(rt_getS(bv))); }\n" ++
"static V rt_uArith(V opv, V bv, V av, V cv) {\n" ++
"  long bits = rt_getS(bv); unsigned long long m = rt_umask(bits), a = rt_toU64(av), b = rt_toU64(cv), r;\n" ++
"  switch (rt_getS(opv)) {\n" ++
"  case 0: r = a + b; break; case 1: r = a - b; break; case 2: r = a * b; break;\n" ++
"  case 3: r = b == 0 ? 0 : a / b; break; case 4: r = b == 0 ? a : a % b; break;\n" ++
"  case 5: r = a & b; break; case 6: r = a | b; break; case 7: r = a ^ b; break;\n" ++
"  case 8: r = a << (b % bits); break; case 9: r = a >> (b % bits); break;\n" ++
"  default: r = 0; }\n" ++
"  return rt_fromU64(r & m);\n" ++
"}\n" ++
"#define RT_FLT 1000000011L\n" ++
"static V rt_fbox(double d) { Node *x = (Node*)rt_allocK(sizeof(Node) + sizeof(V), 1); x->tag = RT_FLT; memcpy(&x->f[0], &d, sizeof d); return (V)x; }\n" ++
"static double rt_fun(V v) { double d; memcpy(&d, &((Node*)v)->f[0], sizeof d); return d; }\n" ++
"static V rt_fArith(V opv, V a, V b) { double x = rt_fun(a), y = rt_fun(b); switch (rt_getS(opv)) { case 0: return rt_fbox(x + y); case 1: return rt_fbox(x - y); case 2: return rt_fbox(x * y); default: return rt_fbox(x / y); } }\n" ++
"static V rt_fCmp(V opv, V a, V b) { double x = rt_fun(a), y = rt_fun(b); int r; switch (rt_getS(opv)) { case 0: r = x < y; break; case 1: r = x <= y; break; default: r = x == y; } return r ? rt_small(1) : 0; }\n" ++
"static V rt_fNeg(V a) { return rt_fbox(-rt_fun(a)); }\n" ++
"static double rt_ffloor(double x) { long long t; if (!(x == x) || x >= 4503599627370496.0 || x <= -4503599627370496.0 || x == 0) return x; t = (long long)x; if ((double)t > x) t--; return (double)t; }\n" ++
"static V rt_fAbs(V a) { double x = rt_fun(a); return rt_fbox(x < 0 || (x == 0 && 1 / x < 0) ? -x : x); }\n" ++
"static V rt_fFloor(V a) { return rt_fbox(rt_ffloor(rt_fun(a))); }\n" ++
"static V rt_fCeil(V a) { double x = rt_fun(a), f = rt_ffloor(x); if (f == x || !(x == x)) return rt_fbox(x); f = f + 1; return rt_fbox(f == 0 ? -0.0 : f); }\n" ++
"static V rt_fRound(V a) { double x = rt_fun(a); if (!(x == x) || x >= 4503599627370496.0 || x <= -4503599627370496.0) return rt_fbox(x); if (x >= 0) return rt_fbox(rt_ffloor(x + 0.5)); { double r = -rt_ffloor(-x + 0.5); return rt_fbox(r == 0 ? -0.0 : r); } }\n" ++
"#ifdef LEAN0_LIBM\n" ++
"#include <math.h>\n" ++
"static V rt_fSqrt(V a) { return rt_fbox(sqrt(rt_fun(a))); }\n" ++
"static V rt_fExp(V a) { return rt_fbox(exp(rt_fun(a))); }\n" ++
"static V rt_fLog(V a) { return rt_fbox(log(rt_fun(a))); }\n" ++
"static V rt_fSin(V a) { return rt_fbox(sin(rt_fun(a))); }\n" ++
"static V rt_fCos(V a) { return rt_fbox(cos(rt_fun(a))); }\n" ++
"static V rt_fPow(V a, V b) { return rt_fbox(pow(rt_fun(a), rt_fun(b))); }\n" ++
"#endif\n" ++
"static V rt_fOfNat(V n) { if (rt_isS(n)) return rt_fbox((double)rt_getS(n)); { Big *b = (Big*)n; double d = 0; long i; for (i = b->n - 1; i >= 0; i--) d = d * 1073741824.0 + b->d[i]; return rt_fbox(d); } }\n" ++
"static V rt_fToU64(V a) { double d = rt_fun(a); if (!(d >= 0)) return 0; if (d >= 18446744073709551616.0) return rt_fromU64(~0ULL); return rt_fromU64((unsigned long long)d); }\n" ++
"static V rt_fToStr(V a) { double d = rt_fun(a); char buf[400]; if (d != d) return rt_mk(\"NaN\", 3); if (d - d != 0) return d > 0 ? rt_mk(\"inf\", 3) : rt_mk(\"-inf\", 4); snprintf(buf, sizeof buf, \"%f\", d); return rt_mk(buf, strlen(buf)); }\n" ++
"static V rt_strLt(V a, V b) { long na = rt_s(a)->n, nb = rt_s(b)->n, n = na < nb ? na : nb; int c = memcmp(rt_s(a)->p, rt_s(b)->p, n); return (c < 0 || (c == 0 && na < nb)) ? rt_small(1) : 0; }\n" ++
"#define RT_INT 1000000012L\n" ++
"static int rt_iNegQ(V v) { return rt_isS(v) ? rt_getS(v) < 0 : ((Node*)v)->f[0] != 0; }\n" ++
"static V rt_iMag(V v) { if (rt_isS(v)) { long long x = rt_getS(v); return rt_small(x < 0 ? -x : x); } return ((Node*)v)->f[1]; }\n" ++
"static V rt_iMk(int neg, V mag) { if (rt_isS(mag)) { long long x = rt_getS(mag); return rt_small(neg ? -x : x); } { Node *n = (Node*)rt_allocK(sizeof(Node) + 2 * sizeof(V), 0); n->tag = RT_INT; n->f[0] = neg ? 1 : 0; n->f[1] = mag; return (V)n; } }\n" ++
"static V rt_iFromLL(long long x) { if (x >= -RT_SMAX && x <= RT_SMAX) return rt_small(x); return x < 0 ? rt_iMk(1, rt_fromU64((unsigned long long)0 - (unsigned long long)x)) : rt_iMk(0, rt_fromU64((unsigned long long)x)); }\n" ++
"static V rt_iOfNat(V n) { return rt_iMk(0, n); }\n" ++
"static V rt_iNeg(V a) { if (rt_isS(a)) return rt_small(-rt_getS(a)); return rt_iMk(!rt_iNegQ(a), rt_iMag(a)); }\n" ++
"static V rt_iToNat(V a) { return rt_iNegQ(a) ? 0 : rt_iMag(a); }\n" ++
"static V rt_iNatAbs(V a) { return rt_iMag(a); }\n" ++
"static int rt_icmp(V a, V b) {\n" ++
"  if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); return x < y ? -1 : (x > y ? 1 : 0); }\n" ++
"  { int na = rt_iNegQ(a), nb = rt_iNegQ(b); int c; if (na != nb) return na ? -1 : 1; c = rt_cmpV(rt_iMag(a), rt_iMag(b)); return na ? -c : c; }\n" ++
"}\n" ++
"static V rt_iCmp(V opv, V a, V b) { int c = rt_icmp(a, b); long op = rt_getS(opv); return (op == 0 ? c < 0 : op == 1 ? c <= 0 : c == 0) ? rt_small(1) : 0; }\n" ++
"static V rt_iAddS(int na, V ma, int nb, V mb) { if (na == nb) return rt_iMk(na, rt_nadd(ma, mb)); { int c = rt_cmpV(ma, mb); if (c == 0) return 0; return c > 0 ? rt_iMk(na, rt_nsub(ma, mb)) : rt_iMk(nb, rt_nsub(mb, ma)); } }\n" ++
"static V rt_iArith(V opv, V a, V b) {\n" ++
"  long op = rt_getS(opv);\n" ++
"  if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b), r;\n" ++
"    switch (op) {\n" ++
"    case 0: return rt_iFromLL(x + y);\n" ++
"    case 1: return rt_iFromLL(x - y);\n" ++
"    case 2: if (!__builtin_mul_overflow(x, y, &r)) return rt_iFromLL(r); break;\n" ++
"    case 3: case 4: { long long q, m; if (y == 0) return op == 3 ? 0 : a; q = x / y; m = x % y; if (m < 0) { if (y > 0) { q--; m += y; } else { q++; m -= y; } } return rt_iFromLL(op == 3 ? q : m); }\n" ++
"    } }\n" ++
"  { int na = rt_iNegQ(a), nb = rt_iNegQ(b); V ma = rt_iMag(a), mb = rt_iMag(b);\n" ++
"    switch (op) {\n" ++
"    case 0: return rt_iAddS(na, ma, nb, mb);\n" ++
"    case 1: return rt_iAddS(na, ma, !nb, mb);\n" ++
"    case 2: return rt_iMk(na != nb, rt_nmul(ma, mb));\n" ++
"    default: { V q, m; if (mb == 0) return op == 3 ? 0 : a; q = rt_ndiv(ma, mb); m = rt_nmod(ma, mb);\n" ++
"      if (na && m != 0) { q = rt_nadd(q, rt_small(1)); m = rt_nsub(mb, m); }\n" ++
"      return op == 3 ? rt_iMk(na != nb, q) : m; } } }\n" ++
"}\n" ++
"static V rt_iToStr(V a) { V s = rt_natToStr(rt_iMag(a)); if (!rt_iNegQ(a)) return s; { long n = rt_s(s)->n; char *buf = (char*)malloc(n + 1); V r; buf[0] = '-'; memcpy(buf + 1, rt_s(s)->p, n); r = rt_mk(buf, n + 1); free(buf); return r; } }\n" ++
"#define RT_BA 1000000013L\n" ++
"typedef struct { long cap; long used; unsigned char d[]; } RtBuf;\n" ++
"typedef struct { long tag; long len; RtBuf *b; } RtBA;\n" ++
"static RtBuf *rt_bufN(long cap) { RtBuf *b = (RtBuf*)rt_allocK(sizeof(RtBuf) + (cap > 0 ? cap : 1), 1); b->cap = cap > 0 ? cap : 1; b->used = 0; return b; }\n" ++
"static V rt_baMk(long len, RtBuf *b) { RtBA *a = (RtBA*)rt_allocK(sizeof(RtBA), 0); a->tag = RT_BA; a->len = len; a->b = b; return (V)a; }\n" ++
"static RtBA *rt_ba(V v) { return (RtBA*)v; }\n" ++
"static V rt_baOf(const unsigned char *p, long n) { RtBuf *b = rt_bufN(n); memcpy(b->d, p, n); b->used = n; return rt_baMk(n, b); }\n" ++
"static V rt_baEmpty(void) { return rt_baMk(0, rt_bufN(16)); }\n" ++
"static V rt_baSize(V a) { return rt_small(rt_ba(a)->len); }\n" ++
"static V rt_baPush(V av, V x) { RtBA *a = rt_ba(av); RtBuf *b = a->b; unsigned char c = (unsigned char)rt_getS(x);\n" ++
"  if (a->len == b->used && b->used < b->cap) { b->d[b->used++] = c; return rt_baMk(a->len + 1, b); }\n" ++
"  { RtBuf *nb = rt_bufN((a->len + 1) * 2); memcpy(nb->d, b->d, a->len); nb->d[a->len] = c; nb->used = a->len + 1; return rt_baMk(a->len + 1, nb); } }\n" ++
"static V rt_baAppend(V av, V bv) { RtBA *a = rt_ba(av), *y = rt_ba(bv); RtBuf *b = a->b;\n" ++
"  if (y->len == 0) return av;\n" ++
"  if (a->len == b->used && b->cap - b->used >= y->len) { memcpy(b->d + b->used, y->b->d, y->len); b->used += y->len; return rt_baMk(a->len + y->len, b); }\n" ++
"  { RtBuf *nb = rt_bufN((a->len + y->len) * 2); memcpy(nb->d, b->d, a->len); memcpy(nb->d + a->len, y->b->d, y->len); nb->used = a->len + y->len; return rt_baMk(a->len + y->len, nb); } }\n" ++
"static V rt_baGet(V av, V i) { RtBA *a = rt_ba(av); if (!rt_isS(i) || rt_getS(i) >= a->len) { fputs(\"PANIC: index out of bounds\", stderr); fputc(10, stderr); return 0; } return rt_small(a->b->d[rt_getS(i)]); }\n" ++
"static V rt_baSet(V av, V i, V x) { RtBA *a = rt_ba(av); V r; if (!rt_isS(i) || rt_getS(i) >= a->len) return av; r = rt_baOf(a->b->d, a->len); rt_ba(r)->b->d[rt_getS(i)] = (unsigned char)rt_getS(x); return r; }\n" ++
"static V rt_baExtract(V av, V s, V e) { RtBA *a = rt_ba(av); long lo = rt_isS(s) ? (long)rt_getS(s) : a->len, hi = rt_isS(e) ? (long)rt_getS(e) : a->len; if (hi > a->len) hi = a->len; if (lo >= hi) return rt_baEmpty(); return rt_baOf(a->b->d + lo, hi - lo); }\n" ++
"static V rt_baOfStr(V s) { return rt_baOf((const unsigned char*)rt_s(s)->p, rt_s(s)->n); }\n" ++
"static V rt_baToStr(V av) { RtBA *a = rt_ba(av); return rt_mk((const char*)a->b->d, a->len); }\n" ++
"static V rt_baEq(V av, V bv) { RtBA *a = rt_ba(av), *b = rt_ba(bv); return a->len == b->len && memcmp(a->b->d, b->b->d, a->len) == 0 ? rt_small(1) : 0; }\n" ++
"static V rt_baWrite(V path, V av) { RtBA *a = rt_ba(av); FILE *f = fopen(rt_s(path)->p, \"wb\"); if (!f) { fprintf(stderr, \"cannot open %s\", rt_s(path)->p); fputc(10, stderr); exit(1); } if (a->len && fwrite(a->b->d, 1, a->len, f) != (size_t)a->len) { fprintf(stderr, \"cannot write %s\", rt_s(path)->p); fputc(10, stderr); exit(1); } fclose(f); return 0; }\n" ++
"static V rt_baRead(V path) { V s = rt_readfileV(path); return rt_baOf((const unsigned char*)rt_s(s)->p, rt_s(s)->n); }\n" ++
"#include <time.h>\n" ++
"static V rt_sysEnvHas(V k) { return getenv(rt_s(k)->p) ? rt_small(1) : 0; }\n" ++
"static V rt_sysEnvStr(V k) { const char *v = getenv(rt_s(k)->p); return v ? rt_mk(v, strlen(v)) : rt_mk(\"\", 0); }\n" ++
"static V rt_sysMonoNs(V u) { struct timespec t; (void)u; clock_gettime(CLOCK_MONOTONIC, &t); return rt_small((long)t.tv_sec * 1000000000L + t.tv_nsec); }\n" ++
"static V rt_strWrite(V path, V s) { FILE *f = fopen(rt_s(path)->p, \"wb\"); if (!f) { fprintf(stderr, \"cannot open %s\", rt_s(path)->p); fputc(10, stderr); exit(1); } fwrite(rt_s(s)->p, 1, rt_s(s)->n, f); fclose(f); return 0; }\n" ++
"static const char *rt_lp_src = 0; static long rt_lp_pos = 0, rt_lp_ls = 0, rt_lp_nb = -1;\n" ++
"static V rt_hsKey(V sv) { Str *s = rt_s(sv); long long h = 7; long i; for (i = 0; i < s->n; i++) h = (h * 31 + (unsigned char)s->p[i]) % 1048573; return rt_small(h % 4096); }\n" ++
"static V rt_layoutPos(V src, V pos) {\n" ++
"  Str *s = rt_s(src); long p = (long)rt_getS(pos), i;\n" ++
"  if (p > s->n) p = s->n;\n" ++
"  if (s->p != rt_lp_src || p < rt_lp_pos) { rt_lp_src = s->p; rt_lp_pos = 0; rt_lp_ls = 0; rt_lp_nb = -1; }\n" ++
"  for (i = rt_lp_pos; i < p; i++) { char c = s->p[i]; if (c == 10) { rt_lp_ls = i + 1; rt_lp_nb = -1; } else if (rt_lp_nb < 0 && c != 32 && c != 9) rt_lp_nb = i; }\n" ++
"  rt_lp_pos = p;\n" ++
"  return rt_small((p - rt_lp_ls) * 2 + (rt_lp_nb < 0 ? 1 : 0));\n" ++
"}\n" ++
"__attribute__((weak)) V lean0_box_nat(unsigned long long n) { return rt_small((long long)n); }\n" ++
"__attribute__((weak)) unsigned long long lean0_unbox_nat(V v) { return (unsigned long long)rt_getS(v); }\n" ++
"__attribute__((weak)) V lean0_box_bool(int b) { return b ? rt_small(1) : 0; }\n" ++
"__attribute__((weak)) int lean0_unbox_bool(V v) { return v != 0; }\n" ++
"__attribute__((weak)) V lean0_unit(void) { return 0; }\n" ++
"__attribute__((weak)) V lean0_mk_string(const char *p, long n) { return rt_mk(p, n); }\n" ++
"__attribute__((weak)) const char *lean0_string_cstr(V s) { return rt_s(s)->p; }\n" ++
"__attribute__((weak)) long lean0_string_len(V s) { return rt_s(s)->n; }\n" ++
"__attribute__((weak)) V lean0_mk_bytearray(const unsigned char *p, long n) { return rt_baOf(p, n); }\n" ++
"__attribute__((weak)) const unsigned char *lean0_bytearray_data(V a) { return rt_ba(a)->b->d; }\n" ++
"__attribute__((weak)) long lean0_bytearray_size(V a) { return rt_ba(a)->len; }\n" ++
"static const char *rt_dskip(const char *d) {\n" ++
"  switch (*d) {\n" ++
"  case 'L': case 'A': case 'O': return rt_dskip(d + 1);\n" ++
"  case 'P': return rt_dskip(rt_dskip(d + 1));\n" ++
"  case 0: return d;\n" ++
"  }\n" ++
"  return d + 1;\n" ++
"}\n" ++
"static int rt_eqd(const char *d, V a, V b) {\n" ++
"  switch (*d) {\n" ++
"  case 'Y': return rt_baEq(a, b) != 0;\n" ++
"  case 'P': return rt_eqd(d + 1, ((Node*)a)->f[0], ((Node*)b)->f[0]) && rt_eqd(rt_dskip(d + 1), ((Node*)a)->f[1], ((Node*)b)->f[1]);\n" ++
"  case 'N': case 'B': return rt_cmpV(a, b) == 0;\n" ++
"  case 'S': return rt_s(a)->n == rt_s(b)->n && memcmp(rt_s(a)->p, rt_s(b)->p, rt_s(a)->n) == 0;\n" ++
"  case 'F': return rt_fun(a) == rt_fun(b);\n" ++
"  case 'I': return rt_icmp(a, b) == 0;\n" ++
"  case 'C': return a == b;\n" ++
"  case 'U': return 1;\n" ++
"  case 'L': { Node *x = (Node*)a, *y = (Node*)b; while (x->tag == 1 && y->tag == 1) { if (!rt_eqd(d + 1, x->f[0], y->f[0])) return 0; x = (Node*)x->f[1]; y = (Node*)y->f[1]; } return x->tag == y->tag; }\n" ++
"  case 'A': { RtArr *x = (RtArr*)a, *y = (RtArr*)b; long i; if (x->cnt != y->cnt) return 0; for (i = 0; i < x->cnt; i++) if (!rt_eqd(d + 1, rt_aleaf(x, i)->f[i & 31], rt_aleaf(y, i)->f[i & 31])) return 0; return 1; }\n" ++
"  case 'O': { Node *x = (Node*)a, *y = (Node*)b; if (x->tag != y->tag) return 0; return x->tag == 0 || rt_eqd(d + 1, x->f[0], y->f[0]); }\n" ++
"  }\n" ++
"  return a == b;\n" ++
"}\n" ++
"static V rt_eqD(V d, V a, V b) { char buf[64]; long n = rt_s(d)->n < 63 ? rt_s(d)->n : 63; memcpy(buf, rt_s(d)->p, n); buf[n] = 0; return rt_eqd(buf, a, b) ? rt_small(1) : 0; }\n" ++
"typedef struct { char *p; long n, cap; } RtSB;\n" ++
"static void rt_sbput(RtSB *b, const char *s, long n) { if (b->n + n + 1 > b->cap) { b->cap = (b->n + n + 1) * 2; b->p = (char*)realloc(b->p, b->cap); } memcpy(b->p + b->n, s, n); b->n += n; }\n" ++
"static void rt_showd(RtSB *b, const char *d, V a) {\n" ++
"  switch (*d) {\n" ++
"  case 'Y': { RtBA *x = rt_ba(a); long i; char t[8]; rt_sbput(b, \"[\", 1); for (i = 0; i < x->len; i++) { int k = sprintf(t, i ? \", %u\" : \"%u\", x->b->d[i]); rt_sbput(b, t, k); } rt_sbput(b, \"]\", 1); return; }\n" ++
"  case 'P': rt_sbput(b, \"(\", 1); rt_showd(b, d + 1, ((Node*)a)->f[0]); rt_sbput(b, \", \", 2); rt_showd(b, rt_dskip(d + 1), ((Node*)a)->f[1]); rt_sbput(b, \")\", 1); return;\n" ++
"  case 'N': { V s = rt_natToStr(a); rt_sbput(b, rt_s(s)->p, rt_s(s)->n); return; }\n" ++
"  case 'B': if (rt_truthy(a)) rt_sbput(b, \"true\", 4); else rt_sbput(b, \"false\", 5); return;\n" ++
"  case 'S': rt_sbput(b, rt_s(a)->p, rt_s(a)->n); return;\n" ++
"  case 'F': { V s = rt_fToStr(a); rt_sbput(b, rt_s(s)->p, rt_s(s)->n); return; }\n" ++
"  case 'I': { V s = rt_iToStr(a); rt_sbput(b, rt_s(s)->p, rt_s(s)->n); return; }\n" ++
"  case 'C': { V s = rt_utf8Str(a); rt_sbput(b, rt_s(s)->p, rt_s(s)->n); return; }\n" ++
"  case 'U': rt_sbput(b, \"()\", 2); return;\n" ++
"  case 'L': { Node *x = (Node*)a; int first = 1; rt_sbput(b, \"[\", 1); while (x->tag == 1) { if (!first) rt_sbput(b, \", \", 2); first = 0; rt_showd(b, d + 1, x->f[0]); x = (Node*)x->f[1]; } rt_sbput(b, \"]\", 1); return; }\n" ++
"  case 'A': { RtArr *x = (RtArr*)a; long i; rt_sbput(b, \"#[\", 2); for (i = 0; i < x->cnt; i++) { if (i) rt_sbput(b, \", \", 2); rt_showd(b, d + 1, rt_aleaf(x, i)->f[i & 31]); } rt_sbput(b, \"]\", 1); return; }\n" ++
"  case 'O': { Node *x = (Node*)a; if (x->tag == 0) rt_sbput(b, \"none\", 4); else { rt_sbput(b, \"(some \", 6); rt_showd(b, d + 1, x->f[0]); rt_sbput(b, \")\", 1); } return; }\n" ++
"  }\n" ++
"}\n" ++
"static V rt_showD(V d, V a) { char buf[64]; RtSB b = {0, 0, 0}; V r; long n = rt_s(d)->n < 63 ? rt_s(d)->n : 63; memcpy(buf, rt_s(d)->p, n); buf[n] = 0; rt_showd(&b, buf, a); r = rt_mk(b.p ? b.p : \"\", b.n); free(b.p); return r; }\n" ++
"static V rt_uCast(V x) { return x; }\n" ++
"static V rt_nBit(long op, V a, V b) {\n" ++
"  if (op >= 8) { Big *x = rt_toBig(a); long k = rt_getS(b), q = k / 30, r = k % 30, i; Big *z;\n" ++
"    if (!rt_isS(b)) return op == 8 ? a : 0;\n" ++
"    if (op == 8) { if (a == 0) return 0; z = rt_bigN(x->n + q + 1); for (i = 0; i < x->n; i++) { unsigned long long t = (unsigned long long)x->d[i] << r; z->d[i + q] |= (unsigned int)(t & 0x3FFFFFFF); z->d[i + q + 1] |= (unsigned int)(t >> 30); } return rt_fromBig(z); }\n" ++
"    if (q >= x->n) return 0; z = rt_bigN(x->n - q); for (i = 0; i < x->n - q; i++) { unsigned long long t = x->d[i + q] >> r; if (i + q + 1 < x->n) t |= ((unsigned long long)x->d[i + q + 1] << (30 - r)) & 0x3FFFFFFF; z->d[i] = (unsigned int)t; } return rt_fromBig(z); }\n" ++
"  if (rt_isS(a) && rt_isS(b)) { long long x = rt_getS(a), y = rt_getS(b); return rt_small(op == 5 ? (x & y) : op == 6 ? (x | y) : (x ^ y)); }\n" ++
"  { Big *x = rt_toBig(a), *y = rt_toBig(b); long n = x->n > y->n ? x->n : y->n, i; Big *z = rt_bigN(n);\n" ++
"    for (i = 0; i < n; i++) { unsigned int p = i < x->n ? x->d[i] : 0, q2 = i < y->n ? y->d[i] : 0; z->d[i] = op == 5 ? (p & q2) : op == 6 ? (p | q2) : (p ^ q2); }\n" ++
"    return rt_fromBig(z); }\n" ++
"}\n"

def genProgram (ds : DL) : String :=
  libmDef ds ++ prelude ++ genCtorsAll ds ++ genProtosAll ds ++ genFnsAll ds ++ genDriver ds

def preludeSrc : String := "inductive List (a : Type) where\n  | nil\n  | cons (h : a) (t : List a)\n  deriving Inhabited\ninductive Option (a : Type) where\n  | none\n  | some (x : a)\n  deriving Inhabited\ninductive DoR (a : Type) (b : Type) where\n  | ret (v : a)\n  | cont (s : b)\n" ++
"inductive Except (e : Type) (a : Type) where\n" ++
"  | error (x : e)\n" ++
"  | ok (x : a)\n" ++
"def Except.toOption (r : Except e a) : Option a :=\n" ++
"  match r with\n" ++
"  | Except.error _ => Option.none\n" ++
"  | Except.ok v => Option.some v\n" ++
"def Except.isOk (r : Except e a) : Bool :=\n" ++
"  match r with\n" ++
"  | Except.error _ => false\n" ++
"  | Except.ok _ => true\n" ++
"def Except.map (f : a -> b) (r : Except e a) : Except e b :=\n" ++
"  match r with\n" ++
"  | Except.error x => Except.error x\n" ++
"  | Except.ok v => Except.ok (f v)\n" ++
"def Except.mapError (f : e -> e2) (r : Except e a) : Except e2 a :=\n" ++
"  match r with\n" ++
"  | Except.error x => Except.error (f x)\n" ++
"  | Except.ok v => Except.ok v\n" ++
"def Except.bind (r : Except e a) (f : a -> Except e b) : Except e b :=\n" ++
"  match r with\n" ++
"  | Except.error x => Except.error x\n" ++
"  | Except.ok v => f v\n" ++
"structure Prod (a : Type) (b : Type) where\n  fst : a\n  snd : b\n" ++
"def List.length (xs : List a) : Nat :=\n" ++
"  match xs with\n" ++
"  | List.nil => 0\n" ++
"  | List.cons h t => 1 + List.length t\n" ++
"def List.append (xs : List a) (ys : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => ys\n" ++
"  | List.cons h t => List.cons h (List.append t ys)\n" ++
"def List.map (f : a -> b) (xs : List a) : List b :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => List.cons (f h) (List.map f t)\n" ++
"def List.foldl (f : b -> a -> b) (z : b) (xs : List a) : b :=\n" ++
"  match xs with\n" ++
"  | List.nil => z\n" ++
"  | List.cons h t => List.foldl f (f z h) t\n" ++
"def List.reverse (xs : List a) : List a :=\n" ++
"  List.foldl (fun acc h => List.cons h acc) List.nil xs\n" ++
"def Option.map (f : a -> b) (o : Option a) : Option b :=\n" ++
"  match o with\n" ++
"  | Option.none => Option.none\n" ++
"  | Option.some x => Option.some (f x)\n" ++
"def Option.isSome (o : Option a) : Bool :=\n" ++
"  match o with\n" ++
"  | Option.none => false\n" ++
"  | Option.some _ => true\n" ++
"def Option.isNone (o : Option a) : Bool :=\n" ++
"  match o with\n" ++
"  | Option.none => true\n" ++
"  | Option.some _ => false\n" ++
"def Option.getD (o : Option a) (d : a) : a :=\n" ++
"  match o with\n" ++
"  | Option.none => d\n" ++
"  | Option.some x => x\n" ++
"partial def utf8Count (s : String) (i : Nat) (acc : Nat) : Nat :=\n" ++
"  if i < strLen s then\n" ++
"    (let b := strByte s i;\n" ++
"     if b < 128 || 192 <= b then utf8Count s (i + 1) (acc + 1) else utf8Count s (i + 1) acc)\n" ++
"  else acc\n" ++
"partial def utf8Seek (s : String) (k : Nat) (i : Nat) : Nat :=\n" ++
"  if !(i < strLen s) then i\n" ++
"  else\n" ++
"    (let b := strByte s i;\n" ++
"     if 0 < k then\n" ++
"       (if b < 128 || 192 <= b then utf8Seek s (k - 1) (i + 1) else utf8Seek s k (i + 1))\n" ++
"     else if b < 128 || 192 <= b then i\n" ++
"     else utf8Seek s 0 (i + 1))\n" ++
"def String.length (s : String) : Nat := utf8Count s 0 0\n" ++
"def String.drop (s : String) (n : Nat) : String := strSub s (utf8Seek s n 0) (strLen s)\n" ++
"def String.take (s : String) (n : Nat) : String := strSub s 0 (utf8Seek s n 0)\n" ++
"def String.push (s : String) (c : Char) : String := s ++ utf8Str (Char.toNat c)\n" ++
"def String.startsWith (s : String) (p : String) : Bool :=\n" ++
"  if strLen p <= strLen s && strEq (strSub s 0 (strLen p)) p then true else false\n" ++
"def utf8Decode (s : String) (i : Nat) : Nat :=\n" ++
"  (let b := strByte s i;\n" ++
"   if b < 128 then b\n" ++
"   else if b < 224 then (b - 192) * 64 + (strByte s (i + 1) - 128)\n" ++
"   else if b < 240 then (b - 224) * 4096 + (strByte s (i + 1) - 128) * 64 + (strByte s (i + 2) - 128)\n" ++
"   else (b - 240) * 262144 + (strByte s (i + 1) - 128) * 4096 + (strByte s (i + 2) - 128) * 64 + (strByte s (i + 3) - 128))\n" ++
"def strCharAt (s : String) (k : Nat) : Nat := utf8Decode s (utf8Seek s k 0)\n" ++
"partial def strToListGo (s : String) (i : Nat) (n : Nat) (acc : List Char) : List Char :=\n" ++
"  if i < n then strToListGo s (i + 1) n (List.cons (Char.ofNat (strCharAt s i)) acc) else List.reverse acc\n" ++
"def String.toList (s : String) : List Char := strToListGo s 0 (String.length s) List.nil\n" ++
"def String.data (s : String) : List Char := String.toList s\n" ++
"partial def strFoldlGo (f : b -> Char -> b) (acc : b) (s : String) (i : Nat) (n : Nat) : b :=\n" ++
"  if i < n then strFoldlGo f (f acc (Char.ofNat (strCharAt s i))) s (i + 1) n else acc\n" ++
"def String.foldl (f : b -> Char -> b) (z : b) (s : String) : b := strFoldlGo f z s 0 (String.length s)\n" ++
"partial def strMapGo (f : Char -> Char) (s : String) (i : Nat) (n : Nat) (acc : String) : String :=\n" ++
"  if i < n then strMapGo f s (i + 1) n (acc ++ utf8Str (Char.toNat (f (Char.ofNat (strCharAt s i))))) else acc\n" ++
"def String.map (f : Char -> Char) (s : String) : String := strMapGo f s 0 (String.length s) \"\"\n" ++
"partial def strAnyGo (p : Char -> Bool) (s : String) (i : Nat) (n : Nat) : Bool :=\n" ++
"  if i < n then (if p (Char.ofNat (strCharAt s i)) then true else strAnyGo p s (i + 1) n) else false\n" ++
"def String.any (s : String) (p : Char -> Bool) : Bool := strAnyGo p s 0 (String.length s)\n" ++
"def String.all (s : String) (p : Char -> Bool) : Bool := !(strAnyGo (fun c => !(p c)) s 0 (String.length s))\n" ++
"def String.contains (s : String) (c : Char) : Bool := strAnyGo (fun d => Char.toNat d == Char.toNat c) s 0 (String.length s)\n" ++
"def String.get! (s : String) (i : Nat) : Char := Char.ofNat (strCharAt s i)\n" ++
"def String.front (s : String) : Char := if strLen s == 0 then Char.ofNat 65 else Char.ofNat (strCharAt s 0)\n" ++
"def String.back (s : String) : Char := if strLen s == 0 then Char.ofNat 65 else Char.ofNat (strCharAt s (String.length s - 1))\n" ++
"def String.singleton (c : Char) : String := utf8Str (Char.toNat c)\n" ++
"partial def charsStrGo (acc : String) (l : List Char) : String :=\n" ++
"  match l with\n" ++
"  | List.nil => acc\n" ++
"  | List.cons h t => charsStrGo (acc ++ utf8Str (Char.toNat h)) t\n" ++
"def List.asString (l : List Char) : String := charsStrGo \"\" l\n" ++
"def String.mk (l : List Char) : String := charsStrGo \"\" l\n" ++
"def String.ofList (l : List Char) : String := charsStrGo \"\" l\n" ++
"def Char.toString (c : Char) : String := utf8Str (Char.toNat c)\n" ++
"def Char.isDigit (c : Char) : Bool := 48 <= Char.toNat c && Char.toNat c <= 57\n" ++
"def Char.isUpper (c : Char) : Bool := 65 <= Char.toNat c && Char.toNat c <= 90\n" ++
"def Char.isLower (c : Char) : Bool := 97 <= Char.toNat c && Char.toNat c <= 122\n" ++
"def Char.isAlpha (c : Char) : Bool := Char.isUpper c || Char.isLower c\n" ++
"def Char.isAlphanum (c : Char) : Bool := Char.isAlpha c || Char.isDigit c\n" ++
"def Char.isWhitespace (c : Char) : Bool := Char.toNat c == 32 || Char.toNat c == 9 || Char.toNat c == 10 || Char.toNat c == 13\n" ++
"def Char.toUpper (c : Char) : Char := if Char.isLower c then Char.ofNat (Char.toNat c - 32) else c\n" ++
"def Char.toLower (c : Char) : Char := if Char.isUpper c then Char.ofNat (Char.toNat c + 32) else c\n" ++
"partial def strSplitOnGo (s : String) (sep : String) (start : Nat) (i : Nat) (acc : List String) : List String :=\n" ++
"  if i + strLen sep <= strLen s then\n" ++
"    (if strEq (strSub s i (i + strLen sep)) sep then\n" ++
"       strSplitOnGo s sep (i + strLen sep) (i + strLen sep) (List.cons (strSub s start i) acc)\n" ++
"     else strSplitOnGo s sep start (i + 1) acc)\n" ++
"  else List.reverse (List.cons (strSub s start (strLen s)) acc)\n" ++
"def String.splitOn (s : String) (sep : String) : List String := strSplitOnGo s sep 0 0 List.nil\n" ++
"partial def strJoinGo (acc : String) (l : List String) : String :=\n" ++
"  match l with\n" ++
"  | List.nil => acc\n" ++
"  | List.cons h t => strJoinGo (acc ++ h) t\n" ++
"def String.join (l : List String) : String := strJoinGo \"\" l\n" ++
"partial def strIntercalateGo (sep : String) (first : Bool) (acc : String) (l : List String) : String :=\n" ++
"  match l with\n" ++
"  | List.nil => acc\n" ++
"  | List.cons h t => strIntercalateGo sep false (acc ++ (if first then h else sep ++ h)) t\n" ++
"def String.intercalate (sep : String) (l : List String) : String := strIntercalateGo sep true \"\" l\n" ++
"def String.isEmpty (s : String) : Bool := strLen s == 0\n" ++
"def String.append (s : String) (t : String) : String := s ++ t\n" ++
"def String.utf8ByteSize (s : String) : Nat := strLen s\n" ++
"def String.dropRight (s : String) (n : Nat) : String := String.take s (String.length s - n)\n" ++
"def String.takeRight (s : String) (n : Nat) : String := String.drop s (String.length s - n)\n" ++
"def strWs (b : Nat) : Bool := b == 32 || b == 9 || b == 10 || b == 13\n" ++
"def strTrimL (s : String) (i : Nat) : Nat := if i < strLen s && strWs (strByte s i) then strTrimL s (i + 1) else i\n" ++
"def strTrimR (s : String) (j : Nat) (lo : Nat) : Nat := if lo < j && strWs (strByte s (j - 1)) then strTrimR s (j - 1) lo else j\n" ++
"def String.trim (s : String) : String := (let i := strTrimL s 0; strSub s i (strTrimR s (strLen s) i))\n" ++
"def String.trimLeft (s : String) : String := strSub s (strTrimL s 0) (strLen s)\n" ++
"def String.trimRight (s : String) : String := strSub s 0 (strTrimR s (strLen s) 0)\n" ++
"def String.pushn (s : String) (c : Char) (n : Nat) : String := if n == 0 then s else String.pushn (String.push s c) c (n - 1)\n" ++
"def strSplitGo (p : Char -> Bool) (cs : List Char) (cur : String) (acc : List String) : List String :=\n" ++
"  match cs with\n" ++
"  | List.nil => List.reverse (List.cons cur acc)\n" ++
"  | List.cons c t => if p c then strSplitGo p t \"\" (List.cons cur acc) else strSplitGo p t (String.push cur c) acc\n" ++
"def String.split (s : String) (p : Char -> Bool) : List String := strSplitGo p (String.toList s) \"\" List.nil\n" ++
"def String.splitToList (s : String) (p : Char -> Bool) : List String := strSplitGo p (String.toList s) \"\" List.nil\n" ++
"def String.trimAscii (s : String) : String := String.trim s\n" ++
"def String.trimAsciiStart (s : String) : String := String.trimLeft s\n" ++
"def String.trimAsciiEnd (s : String) : String := String.trimRight s\n" ++
"def String.dropEnd (s : String) (n : Nat) : String := String.dropRight s n\n" ++
"def String.takeEnd (s : String) (n : Nat) : String := String.takeRight s n\n" ++
"def String.toString (s : String) : String := s\n" ++
"def String.copy (s : String) : String := s\n" ++
"def String.endsWith (s : String) (post : String) : Bool :=\n" ++
"  if strLen post <= strLen s && strEq (strSub s (strLen s - strLen post) (strLen s)) post then true else false\n" ++
"def String.isPrefixOf (p : String) (s : String) : Bool := String.startsWith s p\n" ++
"def asciiUpper (c : Nat) : Nat := if 97 <= c && c <= 122 then c - 32 else c\n" ++
"def asciiLower (c : Nat) : Nat := if 65 <= c && c <= 90 then c + 32 else c\n" ++
"def String.toUpper (s : String) : String := String.map (fun c => Char.toUpper c) s\n" ++
"def String.toLower (s : String) : String := String.map (fun c => Char.toLower c) s\n" ++
"def String.capitalize (s : String) : String :=\n" ++
"  if String.isEmpty s then s else utf8Str (asciiUpper (strCharAt s 0)) ++ String.drop s 1\n" ++
"def Nat.min (a b : Nat) : Nat := if a < b then a else b\n" ++
"def Nat.max (a b : Nat) : Nat := if a < b then b else a\n" ++
"def Nat.pow (a b : Nat) : Nat := if b == 0 then 1 else (let h := Nat.pow a (b / 2); if b % 2 == 0 then h * h else h * h * a)\n" ++
"def Nat.gcd (a b : Nat) : Nat := if b == 0 then a else Nat.gcd b (a % b)\n" ++
"def List.filter (p : a -> Bool) (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => if p h then List.cons h (List.filter p t) else List.filter p t\n" ++
"def List.take (n : Nat) (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => if 0 < n then List.cons h (List.take (n - 1) t) else List.nil\n" ++
"def List.drop (n : Nat) (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => if 0 < n then List.drop (n - 1) t else xs\n" ++
"def List.foldr (f : a -> b -> b) (z : b) (xs : List a) : b :=\n" ++
"  match xs with\n" ++
"  | List.nil => z\n" ++
"  | List.cons h t => f h (List.foldr f z t)\n" ++
"def List.all (xs : List a) (p : a -> Bool) : Bool :=\n" ++
"  match xs with\n" ++
"  | List.nil => true\n" ++
"  | List.cons h t => if p h then List.all t p else false\n" ++
"def List.any (xs : List a) (p : a -> Bool) : Bool :=\n" ++
"  match xs with\n" ++
"  | List.nil => false\n" ++
"  | List.cons h t => if p h then true else List.any t p\n" ++
"def List.isEmpty (xs : List a) : Bool :=\n" ++
"  match xs with\n" ++
"  | List.nil => true\n" ++
"  | List.cons _ _ => false\n" ++
"def List.headD (xs : List a) (d : a) : a :=\n" ++
"  match xs with\n" ++
"  | List.nil => d\n" ++
"  | List.cons h _ => h\n" ++
"def List.sum (xs : List Nat) : Nat := List.foldl (fun a b => a + b) 0 xs\n" ++
"def List.rangeR (n : Nat) (acc : List Nat) : List Nat :=\n" ++
"  if n == 0 then acc else List.rangeR (n - 1) (List.cons (n - 1) acc)\n" ++
"def List.range (n : Nat) : List Nat := List.rangeR n List.nil\n" ++
"def List.getD (xs : List a) (i : Nat) (d : a) : a :=\n" ++
"  match xs with\n" ++
"  | List.nil => d\n" ++
"  | List.cons h t => if i == 0 then h else List.getD t (i - 1) d\n" ++
"def List.filterMap (f : a -> Option b) (xs : List a) : List b :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => (match f h with\n" ++
"    | Option.none => List.filterMap f t\n" ++
"    | Option.some y => List.cons y (List.filterMap f t))\n" ++
"def List.head? (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h _ => Option.some h\n" ++
"def List.getLast? (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => (match t with\n" ++
"    | List.nil => Option.some h\n" ++
"    | List.cons _ _ => List.getLast? t)\n" ++
"def List.getLastD (xs : List a) (d : a) : a := Option.getD (List.getLast? xs) d\n" ++
"def List.tail (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons _ t => t\n" ++
"def List.zipWith (f : a -> b -> c) (xs : List a) (ys : List b) : List c :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons x xt => (match ys with\n" ++
"    | List.nil => List.nil\n" ++
"    | List.cons y yt => List.cons (f x y) (List.zipWith f xt yt))\n" ++
"def List.zip (xs : List a) (ys : List b) : List (Prod a b) := List.zipWith (fun x y => Prod.mk x y) xs ys\n" ++
"def List.find? (p : a -> Bool) (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => if p h then Option.some h else List.find? p t\n" ++
"def List.replicate (n : Nat) (x : a) : List a := if n == 0 then List.nil else List.cons x (List.replicate (n - 1) x)\n" ++
"def List.flatten (xss : List (List a)) : List a := List.foldr (fun xs acc => List.append xs acc) List.nil xss\n" ++
"def List.flatMap (f : a -> List b) (xs : List a) : List b := List.flatten (List.map f xs)\n" ++
"def List.takeWhile (p : a -> Bool) (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => if p h then List.cons h (List.takeWhile p t) else List.nil\n" ++
"def List.dropWhile (p : a -> Bool) (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => if p h then List.dropWhile p t else xs\n" ++
"def List.partition (p : a -> Bool) (xs : List a) : Prod (List a) (List a) := Prod.mk (List.filter p xs) (List.filter (fun x => !(p x)) xs)\n" ++
"def List.intersperse (sep : a) (xs : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => (match t with\n" ++
"    | List.nil => xs\n" ++
"    | List.cons _ _ => List.cons h (List.cons sep (List.intersperse sep t)))\n" ++
"def List.contains [BEq a] (xs : List a) (x : a) : Bool := List.any xs (fun y => y == x)\n" ++
"def List.elem [BEq a] (x : a) (xs : List a) : Bool := List.any xs (fun y => y == x)\n" ++
"def List.lookup [BEq a] (k : a) (xs : List (Prod a b)) : Option b :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons p t => if p.fst == k then Option.some p.snd else List.lookup k t\n" ++
"def List.erase [BEq a] (xs : List a) (x : a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons h t => if h == x then t else List.cons h (List.erase t x)\n" ++
"def List.count [BEq a] (x : a) (xs : List a) : Nat := List.foldl (fun n y => if y == x then n + 1 else n) 0 xs\n" ++
"def List.countP (p : a -> Bool) (xs : List a) : Nat := List.foldl (fun n y => if p y then n + 1 else n) 0 xs\n" ++
"def List.eraseDupsGo [BEq a] (xs : List a) (seen : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.reverse seen\n" ++
"  | List.cons h t => if List.any seen (fun y => y == h) then List.eraseDupsGo t seen else List.eraseDupsGo t (List.cons h seen)\n" ++
"def List.eraseDups [BEq a] (xs : List a) : List a := List.eraseDupsGo xs List.nil\n" ++
"def List.idxOfGo [BEq a] (x : a) (xs : List a) (i : Nat) : Nat :=\n" ++
"  match xs with\n" ++
"  | List.nil => i\n" ++
"  | List.cons h t => if h == x then i else List.idxOfGo x t (i + 1)\n" ++
"def List.idxOf [BEq a] (x : a) (xs : List a) : Nat := List.idxOfGo x xs 0\n" ++
"def List.get! (xs : List a) (i : Nat) : a :=\n" ++
"  match xs with\n" ++
"  | List.nil => arrGet arrEmpty 0\n" ++
"  | List.cons h t => if i == 0 then h else List.get! t (i - 1)\n" ++
"def List.head! (xs : List a) : a := List.get! xs 0\n" ++
"def List.getLast! (xs : List a) : a :=\n" ++
"  match xs with\n" ++
"  | List.nil => arrGet arrEmpty 0\n" ++
"  | List.cons h t => (match t with\n" ++
"    | List.nil => h\n" ++
"    | List.cons _ _ => List.getLast! t)\n" ++
"def max [Ord a] (x y : a) : a := if y < x then x else y\n" ++
"def min [Ord a] (x y : a) : a := if y < x then y else x\n" ++
"def List.maximum? [Ord a] (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => Option.some (List.foldl (fun m y => if m < y then y else m) h t)\n" ++
"def List.max? [Ord a] (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => Option.some (List.foldl (fun m y => if m < y then y else m) h t)\n" ++
"def List.min? [Ord a] (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => Option.some (List.foldl (fun m y => if y < m then y else m) h t)\n" ++
"def List.minimum? [Ord a] (xs : List a) : Option a :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => Option.some (List.foldl (fun m y => if y < m then y else m) h t)\n" ++
"def List.findIdxGo (p : a -> Bool) (xs : List a) (i : Nat) : Option Nat :=\n" ++
"  match xs with\n" ++
"  | List.nil => Option.none\n" ++
"  | List.cons h t => if p h then Option.some i else List.findIdxGo p t (i + 1)\n" ++
"def List.findIdx? (p : a -> Bool) (xs : List a) : Option Nat := List.findIdxGo p xs 0\n" ++
"def List.span (p : a -> Bool) (xs : List a) : Prod (List a) (List a) := Prod.mk (List.takeWhile p xs) (List.dropWhile p xs)\n" ++
"def List.insert [BEq a] (x : a) (xs : List a) : List a := if List.any xs (fun y => y == x) then xs else List.cons x xs\n" ++
"def List.unzip (xs : List (Prod a b)) : Prod (List a) (List b) := Prod.mk (List.map (fun p => p.fst) xs) (List.map (fun p => p.snd) xs)\n" ++
"def Option.bind (o : Option a) (f : a -> Option b) : Option b :=\n" ++
"  match o with\n" ++
"  | Option.none => Option.none\n" ++
"  | Option.some x => f x\n" ++
"def Option.toList (o : Option a) : List a :=\n" ++
"  match o with\n" ++
"  | Option.none => List.nil\n" ++
"  | Option.some x => List.cons x List.nil\n" ++
"def Option.filter (p : a -> Bool) (o : Option a) : Option a :=\n" ++
"  match o with\n" ++
"  | Option.none => Option.none\n" ++
"  | Option.some x => if p x then o else Option.none\n" ++
"def String.replace (s : String) (pat : String) (rep : String) : String := if strLen pat == 0 then s else String.intercalate rep (String.splitOn s pat)\n" ++
"def pStrToNat (s : String) (i : Nat) (acc : Nat) : Nat := if i < strLen s then pStrToNat s (i + 1) (acc * 10 + (strByte s i - 48)) else acc\n" ++
"def strAllDigits (s : String) (i : Nat) : Bool := if i < strLen s then (let b := strByte s i; if 48 <= b && b <= 57 then strAllDigits s (i + 1) else false) else true\n" ++
"def String.isNat (s : String) : Bool := 0 < strLen s && strAllDigits s 0\n" ++
"def String.toNat? (s : String) : Option Nat := if String.isNat s then Option.some (pStrToNat s 0 0) else Option.none\n" ++
"def String.toNat! (s : String) : Nat := pStrToNat s 0 0\n" ++
"def String.toInt? (s : String) : Option Int :=\n" ++
"  if 1 < strLen s && strByte s 0 == 45 && strAllDigits s 1 then Option.some (Int.neg (Int.ofNat (pStrToNat (strSub s 1 (strLen s)) 0 0)))\n" ++
"  else if String.isNat s then Option.some (Int.ofNat (pStrToNat s 0 0)) else Option.none\n" ++
"def dstr (d : Nat) : String := toString d\n" ++
"def dval (s : String) : Nat :=\n" ++
"  if s == \"0\" then 0 else if s == \"1\" then 1 else if s == \"2\" then 2 else if s == \"3\" then 3\n" ++
"  else if s == \"4\" then 4 else if s == \"5\" then 5 else if s == \"6\" then 6 else if s == \"7\" then 7\n" ++
"  else if s == \"8\" then 8 else if s == \"9\" then 9 else 0\n" ++
"def dch (s : String) (i : Nat) : String := String.take (String.drop s i) 1\n" ++
"def padL (s : String) (k : Nat) : String :=\n" ++
"  if String.length s < k then padL (\"0\" ++ s) k else s\n" ++
"def az (s : String) (k : Nat) : String :=\n" ++
"  if 0 < k then az (s ++ \"0\") (k - 1) else s\n" ++
"def bNorm (s : String) : String :=\n" ++
"  if 1 < String.length s && dch s 0 == \"0\" then bNorm (String.drop s 1) else s\n" ++
"partial def bAddR (a : String) (b : String) (i : Nat) (carry : Nat) (acc : String) : String :=\n" ++
"  if i == 0 then (if carry == 0 then bNorm acc else bNorm (dstr carry ++ acc))\n" ++
"  else\n" ++
"    (let t := dval (dch a (i - 1)) + dval (dch b (i - 1)) + carry;\n" ++
"     bAddR a b (i - 1) (t / 10) (dstr (t % 10) ++ acc))\n" ++
"def bAdd (a : String) (b : String) : String :=\n" ++
"  (let k := Nat.max (String.length a) (String.length b);\n" ++
"   bAddR (padL a k) (padL b k) k 0 \"\")\n" ++
"partial def bMulDR (a : String) (i : Nat) (d : Nat) (carry : Nat) (acc : String) : String :=\n" ++
"  if i == 0 then (if carry == 0 then bNorm acc else bNorm (dstr carry ++ acc))\n" ++
"  else\n" ++
"    (let t := dval (dch a (i - 1)) * d + carry;\n" ++
"     bMulDR a (i - 1) d (t / 10) (dstr (t % 10) ++ acc))\n" ++
"def bMulDigit (a : String) (d : Nat) : String := bMulDR a (String.length a) d 0 \"\"\n" ++
"partial def bMulR (a : String) (b : String) (i : Nat) (acc : String) : String :=\n" ++
"  if i == 0 then (if acc == \"\" then \"0\" else acc)\n" ++
"  else\n" ++
"    (let d := dval (dch b (i - 1));\n" ++
"     bMulR a b (i - 1) (bAdd acc (az (bMulDigit a d) (String.length b - i))))\n" ++
"def bMul (a : String) (b : String) : String := bMulR (bNorm a) (bNorm b) (String.length (bNorm b)) \"\"\n" ++
"def bPow (a : String) (n : Nat) : String :=\n" ++
"  if n == 0 then \"1\" else bMul a (bPow a (n - 1))\n" ++
"def bFact (n : Nat) : String :=\n" ++
"  if n == 0 then \"1\" else bMul (toString n) (bFact (n - 1))\n" ++
"def bFib (n : Nat) : String := bFibR n \"0\" \"1\"\n" ++
"def bFibR (n : Nat) (a : String) (b : String) : String :=\n" ++
"  if n == 0 then a else bFibR (n - 1) b (bAdd a b)\n" ++
"partial def bCmpR (a : String) (b : String) (i : Nat) : Nat :=\n" ++
"  if i < String.length a then\n" ++
"    (let da := dch a i;\n" ++
"     let db := dch b i;\n" ++
"     if dval da < dval db then 0 else if dval db < dval da then 2 else bCmpR a b (i + 1))\n" ++
"  else 1\n" ++
"def bCmp (a : String) (b : String) : Nat :=\n" ++
"  (let a2 := bNorm a;\n" ++
"   let b2 := bNorm b;\n" ++
"   if String.length a2 < String.length b2 then 0\n" ++
"   else if String.length b2 < String.length a2 then 2\n" ++
"   else bCmpR a2 b2 0)\n" ++
"def Bool.toString (b : Bool) : String := if b then \"true\" else \"false\"\n" ++
"def Array.empty : Array a := arrEmpty\n" ++
"def Array.mkEmpty (n : Nat) : Array a := arrEmpty\n" ++
"def Array.push (xs : Array a) (x : a) : Array a := arrPush xs x\n" ++
"def ByteArray.empty : ByteArray := baEmpty\n" ++
"def ByteArray.mkEmpty (c : Nat) : ByteArray := baEmpty\n" ++
"def ByteArray.push (a : ByteArray) (b : UInt8) : ByteArray := baPush a b\n" ++
"def ByteArray.size (a : ByteArray) : Nat := baSize a\n" ++
"def ByteArray.isEmpty (a : ByteArray) : Bool := baSize a == 0\n" ++
"def ByteArray.get! (a : ByteArray) (i : Nat) : UInt8 := baGet a i\n" ++
"def ByteArray.set! (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray := baSet a i v\n" ++
"def ByteArray.append (a : ByteArray) (b : ByteArray) : ByteArray := baAppend a b\n" ++
"def ByteArray.extract (a : ByteArray) (b : Nat) (e : Nat) : ByteArray := baExtract a b e\n" ++
"def ByteArray.toListGo (a : ByteArray) (i : Nat) (acc : List UInt8) : List UInt8 :=\n  if i == 0 then acc else ByteArray.toListGo a (i - 1) (List.cons (baGet a (i - 1)) acc)\n" ++
"def ByteArray.toList (a : ByteArray) : List UInt8 := ByteArray.toListGo a (baSize a) List.nil\n" ++
"def ByteArray.data (a : ByteArray) : Array UInt8 := List.toArray (ByteArray.toList a)\n" ++
"def ByteArray.mk (xs : Array UInt8) : ByteArray := Array.foldl (fun acc x => baPush acc x) baEmpty xs\n" ++
"def List.toByteArray (xs : List UInt8) : ByteArray := List.foldl (fun acc x => baPush acc x) baEmpty xs\n" ++
"def ByteArray.foldl (f : b -> UInt8 -> b) (init : b) (a : ByteArray) : b := List.foldl f init (ByteArray.toList a)\n" ++
"def String.toUTF8 (s : String) : ByteArray := baOfStr s\n" ++
"def String.fromUTF8! (a : ByteArray) : String := baToStr a\n" ++
"def IO.FS.writeBinFile (p : String) (a : ByteArray) : IO Unit := baWrite p a\n" ++
"def IO.FS.readBinFile (p : String) : IO ByteArray := baRead p\n" ++
"def IO.FS.writeFile (p : String) (s : String) : IO Unit := strWrite p s\n" ++
"def IO.getEnv (k : String) : IO (Option String) := if sysEnvHas k then Option.some (sysEnvStr k) else Option.none\n" ++
"def IO.monoNanosNow : IO Nat := sysMonoNs Unit.unit\n" ++
"def IO.monoMsNow : IO Nat := sysMonoNs Unit.unit / 1000000\n" ++
"def Array.size (xs : Array a) : Nat := arrSize xs\n" ++
"def Array.getD (xs : Array a) (i : Nat) (d : a) : a := if i < arrSize xs then arrGet xs i else d\n" ++
"def arrGetOpt (xs : Array a) (i : Nat) : Option a := if i < arrSize xs then Option.some (arrGet xs i) else Option.none\n" ++
"def Array.set! (xs : Array a) (i : Nat) (v : a) : Array a := arrSet xs i v\n" ++
"def Array.modify (xs : Array a) (i : Nat) (f : a -> a) : Array a := if i < arrSize xs then arrSet xs i (f (arrGet xs i)) else xs\n" ++
"def Array.pop (xs : Array a) : Array a := arrPop xs\n" ++
"def Array.back! (xs : Array a) : a := arrGet xs (arrSize xs - 1)\n" ++
"def Array.back? (xs : Array a) : Option a := if 0 < arrSize xs then Option.some (arrGet xs (arrSize xs - 1)) else Option.none\n" ++
"def Array.isEmpty (xs : Array a) : Bool := arrSize xs == 0\n" ++
"def Array.toList (xs : Array a) : List a := arrToList xs\n" ++
"def List.beqBy (f : a -> a -> Bool) (xs : List a) (ys : List a) : Bool :=\n" ++
"  match xs with\n" ++
"  | List.nil => (match ys with\n" ++
"    | List.nil => true\n" ++
"    | List.cons _ _ => false)\n" ++
"  | List.cons x xt => (match ys with\n" ++
"    | List.nil => false\n" ++
"    | List.cons y yt => if f x y then List.beqBy f xt yt else false)\n" ++
"def Option.beqBy (f : a -> a -> Bool) (x : Option a) (y : Option a) : Bool :=\n" ++
"  match x with\n" ++
"  | Option.none => (match y with\n" ++
"    | Option.none => true\n" ++
"    | Option.some _ => false)\n" ++
"  | Option.some u => (match y with\n" ++
"    | Option.none => false\n" ++
"    | Option.some v => f u v)\n" ++
"def Array.beqBy (f : a -> a -> Bool) (xs : Array a) (ys : Array a) : Bool := List.beqBy f (arrToList xs) (arrToList ys)\n" ++
"def List.toArray (xs : List a) : Array a := List.foldl (fun acc x => arrPush acc x) arrEmpty xs\n" ++
"partial def arrFoldlR (f : b -> a -> b) (z : b) (xs : Array a) (i : Nat) (n : Nat) : b :=\n" ++
"  if i < n then arrFoldlR f (f z (arrGet xs i)) xs (i + 1) n else z\n" ++
"def Array.foldl (f : b -> a -> b) (z : b) (xs : Array a) : b := arrFoldlR f z xs 0 (arrSize xs)\n" ++
"partial def arrFoldrR (f : a -> b -> b) (z : b) (xs : Array a) (i : Nat) : b :=\n" ++
"  if i == 0 then z else arrFoldrR f (f (arrGet xs (i - 1)) z) xs (i - 1)\n" ++
"def Array.foldr (f : a -> b -> b) (z : b) (xs : Array a) : b := arrFoldrR f z xs (arrSize xs)\n" ++
"def Array.map (f : a -> b) (xs : Array a) : Array b := arrFoldlR (fun acc x => arrPush acc (f x)) arrEmpty xs 0 (arrSize xs)\n" ++
"partial def arrMapIdxR (f : Nat -> a -> b) (xs : Array a) (i : Nat) (acc : Array b) : Array b :=\n" ++
"  if i < arrSize xs then arrMapIdxR f xs (i + 1) (arrPush acc (f i (arrGet xs i))) else acc\n" ++
"def Array.mapIdx (f : Nat -> a -> b) (xs : Array a) : Array b := arrMapIdxR f xs 0 arrEmpty\n" ++
"def Array.filter (p : a -> Bool) (xs : Array a) : Array a := arrFoldlR (fun acc x => if p x then arrPush acc x else acc) arrEmpty xs 0 (arrSize xs)\n" ++
"partial def arrAnyR (xs : Array a) (p : a -> Bool) (i : Nat) : Bool :=\n" ++
"  if i < arrSize xs then (if p (arrGet xs i) then true else arrAnyR xs p (i + 1)) else false\n" ++
"def Array.any (xs : Array a) (p : a -> Bool) : Bool := arrAnyR xs p 0\n" ++
"def Array.all (xs : Array a) (p : a -> Bool) : Bool := !(arrAnyR xs (fun x => !(p x)) 0)\n" ++
"def Array.reverse (xs : Array a) : Array a := arrFoldrR (fun x acc => arrPush acc x) arrEmpty xs (arrSize xs)\n" ++
"def Array.append (xs : Array a) (ys : Array a) : Array a := arrFoldlR (fun acc x => arrPush acc x) xs ys 0 (arrSize ys)\n" ++
"partial def arrRangeR (i : Nat) (n : Nat) (acc : Array Nat) : Array Nat :=\n" ++
"  if i < n then arrRangeR (i + 1) n (arrPush acc i) else acc\n" ++
"def Array.range (n : Nat) : Array Nat := arrRangeR 0 n arrEmpty\n" ++
"partial def arrReplR (n : Nat) (v : a) (acc : Array a) : Array a :=\n" ++
"  if n == 0 then acc else arrReplR (n - 1) v (arrPush acc v)\n" ++
"def Array.replicate (n : Nat) (v : a) : Array a := arrReplR n v arrEmpty\n" ++
"partial def arrFindIdxR (p : a -> Bool) (xs : Array a) (i : Nat) : Option Nat :=\n" ++
"  if i < arrSize xs then (if p (arrGet xs i) then Option.some i else arrFindIdxR p xs (i + 1)) else Option.none\n" ++
"def Array.findIdx? (p : a -> Bool) (xs : Array a) : Option Nat := arrFindIdxR p xs 0\n" ++
"def Array.find? (p : a -> Bool) (xs : Array a) : Option a :=\n" ++
"  match arrFindIdxR p xs 0 with\n" ++
"  | Option.none => Option.none\n" ++
"  | Option.some i => Option.some (arrGet xs i)\n" ++
"partial def arrSliceR (xs : Array a) (i : Nat) (j : Nat) (acc : Array a) : Array a :=\n" ++
"  if i < j then arrSliceR xs (i + 1) j (arrPush acc (arrGet xs i)) else acc\n" ++
"def Array.extract (xs : Array a) (i : Nat) (j : Nat) : Array a := arrSliceR xs i (Nat.min j (arrSize xs)) arrEmpty\n" ++
"def Array.take (xs : Array a) (n : Nat) : Array a := arrSliceR xs 0 (Nat.min n (arrSize xs)) arrEmpty\n" ++
"def Array.drop (xs : Array a) (n : Nat) : Array a := arrSliceR xs n (arrSize xs) arrEmpty\n" ++
"def List.msMerge (le : a -> a -> Bool) (xs : List a) (ys : List a) : List a :=\n" ++
"  match xs with\n" ++
"  | List.nil => ys\n" ++
"  | List.cons x xt => (match ys with\n" ++
"    | List.nil => xs\n" ++
"    | List.cons y yt => if le x y then List.cons x (List.msMerge le xt ys) else List.cons y (List.msMerge le xs yt))\n" ++
"def List.mergeSort (xs : List a) (le : a -> a -> Bool) : List a :=\n" ++
"  (let n := List.length xs;\n" ++
"   if n < 2 then xs else List.msMerge le (List.mergeSort (List.take (n / 2) xs) le) (List.mergeSort (List.drop (n / 2) xs) le))\n" ++
"def ordLtN (x : Nat) (y : Nat) : Bool := x < y\n" ++
"def ordLtI (x : Int) (y : Int) : Bool := x < y\n" ++
"def ordLtF (x : Float) (y : Float) : Bool := x < y\n" ++
"def List.mergeSort_1 [Ord a] (xs : List a) : List a := List.mergeSort xs (fun x y => !(y < x))\n" ++
"def Array.qsort (xs : Array a) (lt : a -> a -> Bool) : Array a := List.toArray (List.mergeSort (arrToList xs) (fun x y => !(lt y x)))\n" ++
"def Array.qsort_1 [Ord a] (xs : Array a) : Array a := List.toArray (List.mergeSort (arrToList xs) (fun x y => !(y < x)))\n" ++
"def Array.insertionSort (xs : Array a) (lt : a -> a -> Bool) : Array a := Array.qsort xs lt\n" ++
"def Array.contains [BEq a] (xs : Array a) (x : a) : Bool := arrAnyR xs (fun y => y == x) 0\n" ++
"def Array.sum (xs : Array Nat) : Nat := arrFoldlR (fun s x => s + x) 0 xs 0 (arrSize xs)\n" ++
"def Array.zip (xs : Array a) (ys : Array b) : Array (Prod a b) := List.toArray (List.zip (arrToList xs) (arrToList ys))\n" ++
"def Array.filterMap (f : a -> Option b) (xs : Array a) : Array b := List.toArray (List.filterMap f (arrToList xs))\n" ++
"def Array.erase [BEq a] (xs : Array a) (x : a) : Array a := List.toArray (List.erase (arrToList xs) x)\n" ++
"def Option.get! (o : Option a) : a :=\n" ++
"  match o with\n" ++
"  | Option.none => arrGet arrEmpty 0\n" ++
"  | Option.some x => x\n" ++
"def Option.orElse (o : Option a) (f : Unit -> Option a) : Option a :=\n" ++
"  match o with\n" ++
"  | Option.none => f Unit.unit\n" ++
"  | Option.some _ => o\n" ++
"def Nat.succ (n : Nat) : Nat := n + 1\n" ++
"def Nat.pred (n : Nat) : Nat := n - 1\n" ++
"def Nat.lcm (a b : Nat) : Nat := if a == 0 || b == 0 then 0 else a / Nat.gcd a b * b\n" ++
"def Nat.repr (n : Nat) : String := toString n\n" ++
"def Float.ofNat (n : Nat) : Float := fOfNat n\n" ++
"def Nat.toFloat (n : Nat) : Float := fOfNat n\n" ++
"def Float.toString (x : Float) : String := fToStr x\n" ++
"def Float.neg (x : Float) : Float := fNeg x\n" ++
"def Float.abs (x : Float) : Float := fAbs x\n" ++
"def Float.sqrt (x : Float) : Float := fSqrt x\n" ++
"def Float.floor (x : Float) : Float := fFloor x\n" ++
"def Float.ceil (x : Float) : Float := fCeil x\n" ++
"def Float.round (x : Float) : Float := fRound x\n" ++
"def Float.exp (x : Float) : Float := fExp x\n" ++
"def Float.log (x : Float) : Float := fLog x\n" ++
"def Float.sin (x : Float) : Float := fSin x\n" ++
"def Float.cos (x : Float) : Float := fCos x\n" ++
"def Float.pow (x : Float) (y : Float) : Float := fPow x y\n" ++
"def Float.toUInt64 (x : Float) : UInt64 := fToU64 x\n" ++
"def Float.toUInt32 (x : Float) : UInt32 := uOfNat 32 (uCast (fToU64 x))\n" ++
"def Float.toUInt8 (x : Float) : UInt8 := uOfNat 8 (uCast (fToU64 x))\n" ++
"def Float.max (x : Float) (y : Float) : Float := if fCmp 0 x y then y else x\n" ++
"def Float.min (x : Float) (y : Float) : Float := if fCmp 0 y x then y else x\n" ++
"def decide (b : Bool) : Bool := b\n" ++
"def Int.ofNat (n : Nat) : Int := iOfNat n\n" ++
"def Int.negSucc (n : Nat) : Int := iNeg (iOfNat (n + 1))\n" ++
"def Int.neg (x : Int) : Int := iNeg x\n" ++
"def Int.toNat (x : Int) : Nat := iToNat x\n" ++
"def Int.natAbs (x : Int) : Nat := iNatAbs x\n" ++
"def Int.pow (x : Int) (n : Nat) : Int := if n == 0 then 1 else (let h := Int.pow x (n / 2); if n % 2 == 0 then h * h else h * h * x)\n" ++
"def Int.toString (x : Int) : String := iToStr x\n" ++
"def Int.ediv (a : Int) (b : Int) : Int := iArith 3 a b\n" ++
"def Int.emod (a : Int) (b : Int) : Int := iArith 4 a b\n" ++
"def Int.tdiv (a : Int) (b : Int) : Int := if iCmp 0 a 0 == iCmp 0 b 0 then iOfNat (iNatAbs a / iNatAbs b) else iNeg (iOfNat (iNatAbs a / iNatAbs b))\n" ++
"def Int.tmod (a : Int) (b : Int) : Int := if iCmp 0 a 0 then iNeg (iOfNat (iNatAbs a % iNatAbs b)) else iOfNat (iNatAbs a % iNatAbs b)\n" ++
"def Int.sign (x : Int) : Int := if iCmp 0 x 0 then iNeg 1 else if iCmp 2 x 0 then 0 else 1\n" ++
"def Int.toFloat (x : Int) : Float := if iCmp 0 x 0 then fNeg (fOfNat (iNatAbs x)) else fOfNat (iNatAbs x)\n" ++
"def Float.ofInt (x : Int) : Float := Int.toFloat x\n" ++
"def Int.max (a : Int) (b : Int) : Int := if iCmp 0 a b then b else a\n" ++
"def Int.min (a : Int) (b : Int) : Int := if iCmp 0 b a then b else a\n" ++
"def UInt8.ofNat (n : Nat) : UInt8 := uOfNat 8 n\n" ++
"def Nat.toUInt8 (n : Nat) : UInt8 := uOfNat 8 n\n" ++
"def UInt8.toNat (x : UInt8) : Nat := uCast x\n" ++
"def UInt8.toFloat (x : UInt8) : Float := fOfNat (uCast x)\n" ++
"def UInt8.toUInt16 (x : UInt8) : UInt16 := uOfNat 16 (uCast x)\n" ++
"def UInt8.toUInt32 (x : UInt8) : UInt32 := uOfNat 32 (uCast x)\n" ++
"def UInt8.toUInt64 (x : UInt8) : UInt64 := uOfNat 64 (uCast x)\n" ++
"def UInt8.land (x : UInt8) (y : UInt8) : UInt8 := uArith 5 8 x y\n" ++
"def UInt8.lor (x : UInt8) (y : UInt8) : UInt8 := uArith 6 8 x y\n" ++
"def UInt8.xor (x : UInt8) (y : UInt8) : UInt8 := uArith 7 8 x y\n" ++
"def UInt8.shiftLeft (x : UInt8) (y : UInt8) : UInt8 := uArith 8 8 x y\n" ++
"def UInt8.shiftRight (x : UInt8) (y : UInt8) : UInt8 := uArith 9 8 x y\n" ++
"def UInt16.ofNat (n : Nat) : UInt16 := uOfNat 16 n\n" ++
"def Nat.toUInt16 (n : Nat) : UInt16 := uOfNat 16 n\n" ++
"def UInt16.toNat (x : UInt16) : Nat := uCast x\n" ++
"def UInt16.toFloat (x : UInt16) : Float := fOfNat (uCast x)\n" ++
"def UInt16.toUInt8 (x : UInt16) : UInt8 := uOfNat 8 (uCast x)\n" ++
"def UInt16.toUInt32 (x : UInt16) : UInt32 := uOfNat 32 (uCast x)\n" ++
"def UInt16.toUInt64 (x : UInt16) : UInt64 := uOfNat 64 (uCast x)\n" ++
"def UInt16.land (x : UInt16) (y : UInt16) : UInt16 := uArith 5 16 x y\n" ++
"def UInt16.lor (x : UInt16) (y : UInt16) : UInt16 := uArith 6 16 x y\n" ++
"def UInt16.xor (x : UInt16) (y : UInt16) : UInt16 := uArith 7 16 x y\n" ++
"def UInt16.shiftLeft (x : UInt16) (y : UInt16) : UInt16 := uArith 8 16 x y\n" ++
"def UInt16.shiftRight (x : UInt16) (y : UInt16) : UInt16 := uArith 9 16 x y\n" ++
"def UInt32.ofNat (n : Nat) : UInt32 := uOfNat 32 n\n" ++
"def Nat.toUInt32 (n : Nat) : UInt32 := uOfNat 32 n\n" ++
"def UInt32.toNat (x : UInt32) : Nat := uCast x\n" ++
"def UInt32.toFloat (x : UInt32) : Float := fOfNat (uCast x)\n" ++
"def UInt32.toUInt8 (x : UInt32) : UInt8 := uOfNat 8 (uCast x)\n" ++
"def UInt32.toUInt16 (x : UInt32) : UInt16 := uOfNat 16 (uCast x)\n" ++
"def UInt32.toUInt64 (x : UInt32) : UInt64 := uOfNat 64 (uCast x)\n" ++
"def UInt32.land (x : UInt32) (y : UInt32) : UInt32 := uArith 5 32 x y\n" ++
"def UInt32.lor (x : UInt32) (y : UInt32) : UInt32 := uArith 6 32 x y\n" ++
"def UInt32.xor (x : UInt32) (y : UInt32) : UInt32 := uArith 7 32 x y\n" ++
"def UInt32.shiftLeft (x : UInt32) (y : UInt32) : UInt32 := uArith 8 32 x y\n" ++
"def UInt32.shiftRight (x : UInt32) (y : UInt32) : UInt32 := uArith 9 32 x y\n" ++
"def UInt64.ofNat (n : Nat) : UInt64 := uOfNat 64 n\n" ++
"def Nat.toUInt64 (n : Nat) : UInt64 := uOfNat 64 n\n" ++
"def UInt64.toNat (x : UInt64) : Nat := uCast x\n" ++
"def UInt64.toFloat (x : UInt64) : Float := fOfNat (uCast x)\n" ++
"def UInt64.toUInt8 (x : UInt64) : UInt8 := uOfNat 8 (uCast x)\n" ++
"def UInt64.toUInt16 (x : UInt64) : UInt16 := uOfNat 16 (uCast x)\n" ++
"def UInt64.toUInt32 (x : UInt64) : UInt32 := uOfNat 32 (uCast x)\n" ++
"def UInt64.land (x : UInt64) (y : UInt64) : UInt64 := uArith 5 64 x y\n" ++
"def UInt64.lor (x : UInt64) (y : UInt64) : UInt64 := uArith 6 64 x y\n" ++
"def UInt64.xor (x : UInt64) (y : UInt64) : UInt64 := uArith 7 64 x y\n" ++
"def UInt64.shiftLeft (x : UInt64) (y : UInt64) : UInt64 := uArith 8 64 x y\n" ++
"def UInt64.shiftRight (x : UInt64) (y : UInt64) : UInt64 := uArith 9 64 x y\n" ++
"def __preludeEnd : Nat := 0\n"


-- ============ 6f. mut 检查：x := e 要求 x 是 let mut 声明的变量 ============
partial def slRemove (l : SL) (x : String) : SL :=
  match l with
  | SL.nil => SL.nil
  | SL.cons h r => if strEq h x then slRemove r x else SL.cons h (slRemove r x)

partial def slRemoveAll (l : SL) (xs : SL) : SL :=
  match xs with
  | SL.nil => l
  | SL.cons x r => slRemoveAll (slRemove l x) r

mutual
partial def mutE (e : Expr) (ms : SL) : String :=
  match e with
  | Expr.dob ss => mutS ss ms
  | Expr.call _ xs => mutEL xs ms
  | Expr.bin _ a b => firstErr (mutE a ms) (mutE b ms)
  | Expr.bnot a => mutE a ms
  | Expr.ifE c t f => firstErr (mutE c ms) (firstErr (mutE t ms) (mutE f ms))
  | Expr.mat sc arms => firstErr (mutE sc ms) (mutA arms ms)
  | Expr.letE x v b => firstErr (mutE v ms) (mutE b (slRemove ms x))
  | Expr.lam ps b => mutE b (slRemoveAll ms ps)
  | _ => ""

partial def mutEL (xs : EL) (ms : SL) : String :=
  match xs with
  | EL.nil => ""
  | EL.cons h r => firstErr (mutE h ms) (mutEL r ms)

partial def mutA (arms : AL) (ms : SL) : String :=
  match arms with
  | AL.nil => ""
  | AL.cons _ vs b r => firstErr (mutE b (slRemoveAll ms vs)) (mutA r ms)

partial def mutS (ss : StL) (ms : SL) : String :=
  match ss with
  | StL.nil => ""
  | StL.cons st r => (match st with
    | St.sexp e => firstErr (mutE e ms) (mutS r ms)
    | St.sret e => firstErr (mutE e ms) (mutS r ms)
    | St.smut x e => firstErr (mutE e ms) (mutS r (SL.cons x ms))
    | St.slet x e => firstErr (mutE e ms) (mutS r (slRemove ms x))
    | St.sbind x e => firstErr (mutE e ms) (mutS r (slRemove ms x))
    | St.sset x e => if slHas ms x then firstErr (mutE e ms) (mutS r ms)
      else "变量 " ++ x ++ " 不是 mut（需要 let mut 声明）"
    | St.sfor x a b body => firstErr (mutE a ms) (firstErr (mutE b ms) (firstErr (mutS body (slRemove ms x)) (mutS r ms)))
    | St.sforl x e body => firstErr (mutE e ms) (firstErr (mutS body (slRemove ms x)) (mutS r ms))
    | St.swhile c body => firstErr (mutE c ms) (firstErr (mutS body ms) (mutS r ms)))
end

-- v2.10 main 只能沒有參數或是 (args : List String)
def mainSigErr (n : String) (ptys : TyL) : String :=
  if strEq n "main" then (match ptys with
    | TyL.nil => ""
    | TyL.cons (Ty.con ln (TyL.cons (Ty.con sn _) TyL.nil)) TyL.nil => if strEq ln "List" && strEq sn "String" then "" else "main 的參數只能是 (args : List String)"
    | _ => "main 的參數只能是 (args : List String)")
  else ""

partial def mutProgErr (cur : DL) : String :=
  match cur with
  | DL.nil => ""
  | DL.cons d r => (match d with
    | Decl.funcD n _ ptys _ body => firstErr (mainSigErr n ptys) (firstErr (mutE body SL.nil) (mutProgErr r))
    | _ => mutProgErr r)

structure PIdx where
  fb : Array DL
  sf : Array SL
  deriving Inhabited

-- v2.4 單檔模式只保留從 main 可達的函式（含 prelude）：型別檢查與 C 輸出都只處理用得到的部分。
-- 點記法 x.f 的目標要到型別檢查後才知道，所以凡是名稱以 .f 結尾的函式都視為可達。
partial def lastSeg (s : String) (i : Nat) : String :=
  if natEq i 0 then s
  else if natEq (strByte s (i - 1)) 46 then strSub s i (strLen s)
  else lastSeg s (i - 1)

-- 名稱 → 函式本體（以雜湊分桶）
partial def bodyIn (ds : DL) (n : String) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD m _ _ _ _ => if strEq m n then DL.cons d DL.nil else bodyIn r n
    | _ => bodyIn r n)

partial def fnIndex (ds : DL) (fb : Array DL) (sf : Array SL) : PIdx :=
  match ds with
  | DL.nil => PIdx.mk fb sf
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => fnIndex r (fb.set! (hsKey n) (DL.cons d (fb[hsKey n]!)))
        (sf.set! (hsKey (lastSeg n (strLen n))) (SL.cons n (sf[hsKey (lastSeg n (strLen n))]!)))
    | _ => fnIndex r fb sf)

mutual
partial def refsE (e : Expr) (acc : SL) : SL :=
  match e with
  | Expr.var x => SL.cons x acc
  | Expr.call f xs => refsL xs (if strEq f "#pow" then SL.cons "Nat.pow" (SL.cons "Int.pow" (SL.cons "Float.pow" acc))
      else if startsWith f "#tyd:" then (let g := strSub f 5 (strLen f); SL.cons ("Nat." ++ g) (SL.cons ("Int." ++ g) (SL.cons ("Float." ++ g) acc)))
      else SL.cons f acc)
  | Expr.bin _ a b => refsE a (refsE b acc)
  | Expr.bnot a => refsE a acc
  | Expr.ifE c t f => refsE c (refsE t (refsE f acc))
  | Expr.mat sc arms => refsE sc (refsA arms acc)
  | Expr.letE _ v b => refsE v (refsE b acc)
  | Expr.lam _ b => refsE b acc
  | Expr.clo n _ caps => refsL caps (SL.cons n acc)
  | _ => acc

partial def refsL (xs : EL) (acc : SL) : SL :=
  match xs with
  | EL.nil => acc
  | EL.cons h r => refsE h (refsL r acc)

partial def refsA (arms : AL) (acc : SL) : SL :=
  match arms with
  | AL.nil => acc
  | AL.cons _ _ b r => refsE b (refsA r acc)
end

partial def refsD (ds : DL) (acc : SL) : SL :=
  match ds with
  | DL.nil => acc
  | DL.cons d r => (match d with
    | Decl.funcD _ _ _ _ b => refsD r (refsE b acc)
    | Decl.instD _ _ ms => refsD r (refsD ms acc)
    | _ => refsD r acc)

-- 工作清單：seen 為已處理的名稱，sufs 為已展開的末段
partial def reachW (ix : PIdx) (work : SL) (seen : Array SL) (sufs : Array SL) : Array SL :=
  match work with
  | SL.nil => seen
  | SL.cons n rest => if hsHas seen n then reachW ix rest seen sufs
    else (match ix with
      | PIdx.mk fb sf => (match bodyIn (fb[hsKey n]!) n with
        | ds1 => (match (if hasDot n then lastSeg n (strLen n) else "") with
          | sg => (match (if strEq sg "" || hsHas sufs sg then rest else slAppend (sf[hsKey sg]!) rest) with
            | w2 => reachW ix (refsD ds1 w2) (hsAdd seen n) (if strEq sg "" then sufs else hsAdd sufs sg)))))

partial def keepReach (ds : DL) (seen : Array SL) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => if hsHas seen n then DL.cons d (keepReach r seen) else keepReach r seen
    | _ => DL.cons d (keepReach r seen))

partial def hasMain (ds : DL) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => strEq n "__preludeEnd" || hasMain r
    | _ => hasMain r)

partial def instOnly (ds : DL) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.instD _ _ _ => DL.cons d (instOnly r)
    | _ => instOnly r)

-- 哨兵 __preludeEnd 之後的宣告都是使用者程式碼：全部當根（使用者函式一律做型別檢查）
partial def userNames (ds : DL) (after : Bool) (acc : SL) : SL :=
  match ds with
  | DL.nil => acc
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => if after then userNames r true (SL.cons n acc) else userNames r (strEq n "__preludeEnd") acc
    | _ => userNames r after acc)

-- v2.9 instance 展開出的方法（i_C_T_m）只經由運算子／toString 解析被引用：一律保留
partial def instFnNames (ds : DL) (acc : SL) : SL :=
  match ds with
  | DL.nil => acc
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => instFnNames r (if startsWith n "i_" then SL.cons n acc else acc)
    | _ => instFnNames r acc)

def pruneRoots (ds : DL) : SL :=
  SL.cons "main" (SL.cons "compile" (SL.cons "compileBin" (SL.cons "List.get!" (SL.cons "List.mergeSort_1" (SL.cons "Array.qsort_1" (SL.cons "ordLtN" (SL.cons "ordLtI" (SL.cons "ordLtF" (SL.cons "List.append" (SL.cons "Array.append" (SL.cons "Bool.toString" (SL.cons "Float.toString"
    (SL.cons "Float.neg" (SL.cons "Int.neg" (SL.cons "Int.ofNat" (SL.cons "Int.toString" (SL.cons "Char.toString" (SL.cons "#.beq" (SL.cons "List.beqBy" (SL.cons "Option.beqBy" (SL.cons "Array.beqBy" (SL.cons "#.toString" (refsD (instOnly ds) (instFnNames ds (userNames ds false SL.nil)))))))))))))))))))))))))

def pruneProg (ds : DL) : DL :=
  if hasMain ds then (match fnIndex ds (Array.replicate hsSize DL.nil) (Array.replicate hsSize SL.nil) with
    | ix => keepReach ds (reachW ix (pruneRoots ds) (Array.replicate hsSize SL.nil) (Array.replicate hsSize SL.nil)))
  else ds

-- v2.10 結合律運算子的長鏈（"a" ++ "b" ++ …、a || b || …）重建成平衡樹，
-- 讓產生的 C 括號巢狀深度是 O(log n)（Apple clang 預設上限 256 層）
def balOp (op : String) : Bool := strEq op "++" || strEq op "||" || strEq op "&&"

mutual
partial def balFlat (op : String) (e : Expr) (acc : EL) : EL :=
  match e with
  | Expr.bin o a b => if strEq o op then balFlat op a (balFlat op b acc) else EL.cons (balE e) acc
  | _ => EL.cons (balE e) acc

partial def balBuild (op : String) (xs : EL) (n : Nat) : Expr :=
  if n <= 1 then (match xs with
    | EL.cons x _ => x
    | EL.nil => Expr.nat 0)
  else (match n / 2 with
    | h => Expr.bin op (balBuild op xs h) (balBuild op (balDrop xs h) (n - h)))

partial def balDrop (xs : EL) (k : Nat) : EL :=
  if natEq k 0 then xs else (match xs with
    | EL.cons _ r => balDrop r (k - 1)
    | EL.nil => EL.nil)

partial def balE (e : Expr) : Expr :=
  match e with
  | Expr.bin op a b => if balOp op then (match balFlat op e EL.nil with
      | xs => balBuild op xs (elLen xs))
    else Expr.bin op (balE a) (balE b)
  | Expr.call f xs => Expr.call f (balEL xs)
  | Expr.bnot x => Expr.bnot (balE x)
  | Expr.ifE c t f => Expr.ifE (balE c) (balE t) (balE f)
  | Expr.mat sc arms => Expr.mat (balE sc) (balAL arms)
  | Expr.letE x v body => Expr.letE x (balE v) (balE body)
  | Expr.lam ps body => Expr.lam ps (balE body)
  | Expr.clo nm np caps => Expr.clo nm np (balEL caps)
  | _ => e

partial def balEL (xs : EL) : EL :=
  match xs with
  | EL.nil => EL.nil
  | EL.cons h t => EL.cons (balE h) (balEL t)

partial def balAL (arms : AL) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons c vs b r => AL.cons c vs (balE b) (balAL r)
end

partial def balProg (ds : DL) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret body => DL.cons (Decl.funcD n ps ptys ret (balE body)) (balProg r)
    | _ => DL.cons d (balProg r))


def compileExp (ds0 : DL) : String :=
  let ds := pruneProg ds0
  match elabProgram ds with
  | SD.mk st out => (match st with
    | TSt.mk _ _ e _ => if strEq e "" then genProgram (liftProg (balProg out)) else "#error " ++ e ++ "\n")

-- ============ 5b. namespace/open 名稱解析（v1.2） ============
-- parseDecl 以 localD "#ns:x" / "#end" / "#open:x" 標記作用域；
-- resolveNs 兩段：nsCollect 收集全名，nsRewrite 前綴宣告並改寫引用。
def nsHead (stack : SL) : String :=
  match stack with
  | SL.nil => ""
  | SL.cons h _ => h

def nsJoin (p : String) (x : String) : String :=
  if strEq p "" then x else p ++ "." ++ x

def nsPush (stack : SL) (x : String) : SL :=
  match stack with
  | SL.nil => SL.cons x SL.nil
  | SL.cons h _ => SL.cons (nsJoin h x) stack

def isMk (v : String) (pfx : String) : Bool :=
  strLen pfx < strLen v && strEq (strSub v 0 (strLen pfx)) pfx

def mkArg (v : String) (pfx : String) : String :=
  strSub v (strLen pfx) (strLen v)

partial def nsAddCtors (tn : String) (cl : CL) (acc : SL) : SL :=
  match cl with
  | CL.nil => acc
  | CL.cons cn _ _ _ rest => nsAddCtors tn rest (SL.cons (tn ++ "." ++ cn) acc)

partial def nsCollect (cur : DL) (stack : SL) (acc : SL) : SL :=
  match cur with
  | DL.nil => acc
  | DL.cons d r =>
    (match d with
    | Decl.localD v =>
      (if isMk v "#ns:" then nsCollect r (nsPush stack (mkArg v "#ns:")) acc
       else if strEq v "#end" then
        (match stack with
        | SL.nil => nsCollect r SL.nil acc
        | SL.cons _ t => nsCollect r t acc)
       else nsCollect r stack acc)
    | Decl.funcD n _ _ _ _ => nsCollect r stack (SL.cons (nsJoin (nsHead stack) n) acc)
    | Decl.inductiveD tn _ cl => nsCollect r stack (nsAddCtors (nsJoin (nsHead stack) tn) cl (SL.cons (nsJoin (nsHead stack) tn) acc))
    | Decl.structD sn _ _ _ => nsCollect r stack (SL.cons (nsJoin (nsHead stack) sn ++ ".mk") (SL.cons (nsJoin (nsHead stack) sn) acc))
    | Decl.classD cn _ _ _ => nsCollect r stack (SL.cons (nsJoin (nsHead stack) cn) acc)
    | _ => nsCollect r stack acc)

partial def nsResolveCands (cands : SL) (x : String) (names : Array SL) : String :=
  match cands with
  | SL.nil => x
  | SL.cons p rest => (let full := nsJoin p x; if hsHas names full then full else nsResolveCands rest x names)

partial def nsResolve (x : String) (stack : SL) (opened : SL) (names : Array SL) : String :=
  nsResolveCands (slAppend stack opened) x names

def nsDeclName (x : String) (stack : SL) : String := nsJoin (nsHead stack) x

-- v2.5 全域常數的點記法 origin.x：改寫成 let _g := origin; _g.x
partial def firstDotFrom (s : String) (i : Nat) : Nat :=
  if i < strLen s then (if natEq (strByte s i) 46 then i else firstDotFrom s (i + 1)) else 0

def gDotHead (x : String) (locs : SL) (names : Array SL) : Bool :=
  isLowerName x && 0 < firstDotFrom x 0 && !(hsHas names x)
    && !(slHas locs (strSub x 0 (firstDotFrom x 0))) && hsHas names (strSub x 0 (firstDotFrom x 0))

def gDot (x : String) (xs : EL) (isCall : Bool) : Expr :=
  match firstDotFrom x 0 with
  | j => (match "_g" ++ natToStr j ++ strSub x 0 j with
    | t => Expr.letE t (Expr.var (strSub x 0 j)) (if isCall then Expr.call (t ++ strSub x j (strLen x)) xs else Expr.var (t ++ strSub x j (strLen x))))

-- v2.7：大寫開頭的 A.b.c，若 A.b 是全域值而 A.b.c 不是，視為 (A.b).c（如 ByteArray.empty.isEmpty）
partial def lastDotBefore (x : String) (i : Nat) : Nat :=
  if i == 0 then 0 else if natEq (strByte x (i - 1)) 46 then i - 1 else lastDotBefore x (i - 1)

partial def gUpPrefix (x : String) (i : Nat) (names : Array SL) : Nat :=
  match lastDotBefore x i with
  | j => if j <= firstDotFrom x 0 then 0 else if hsHas names (strSub x 0 j) then j else gUpPrefix x j names

def gUpHead (x : String) (names : Array SL) : Bool :=
  isUpperStart x && 0 < firstDotFrom x 0 && !(hsHas names x) && 0 < gUpPrefix x (strLen x) names

partial def gUpChain (t : String) (rest : String) (xs : EL) (isCall : Bool) (k : Nat) : Expr :=
  match firstDotFrom rest 1 with
  | j => if 0 < j then (match t ++ "_" ++ natToStr k with
      | t2 => Expr.letE t2 (Expr.var (t ++ strSub rest 0 j)) (gUpChain t2 (strSub rest j (strLen rest)) xs isCall (k + 1)))
    else if isCall then Expr.call (t ++ rest) xs else Expr.var (t ++ rest)

def gUp (x : String) (xs : EL) (isCall : Bool) (names : Array SL) : Expr :=
  match gUpPrefix x (strLen x) names with
  | j => (match "_gu" ++ natToStr j with
    | t => Expr.letE t (Expr.var (strSub x 0 j)) (gUpChain t (strSub x j (strLen x)) xs isCall 0))

mutual
partial def rwNsEL (xs : EL) (stack : SL) (opened : SL) (names : Array SL) (locs : SL) : EL :=
  match xs with
  | EL.nil => EL.nil
  | EL.cons h t => EL.cons (rwNsE h stack opened names locs) (rwNsEL t stack opened names locs)

partial def rwNsAL (arms : AL) (stack : SL) (opened : SL) (names : Array SL) (locs : SL) : AL :=
  match arms with
  | AL.nil => AL.nil
  | AL.cons c vs body rest =>
    AL.cons (nsResolve c stack opened names) vs (rwNsE body stack opened names (slAppend vs locs)) (rwNsAL rest stack opened names locs)

partial def rwNsSts (ss : StL) (stack : SL) (opened : SL) (names : Array SL) (locs : SL) : StL :=
  match ss with
  | StL.nil => StL.nil
  | StL.cons st rest =>
    (match st with
    | St.sbind x e => StL.cons (St.sbind x (rwNsE e stack opened names locs)) (rwNsSts rest stack opened names (SL.cons x locs))
    | St.slet x e => StL.cons (St.slet x (rwNsE e stack opened names locs)) (rwNsSts rest stack opened names (SL.cons x locs))
    | St.smut x e => StL.cons (St.smut x (rwNsE e stack opened names locs)) (rwNsSts rest stack opened names (SL.cons x locs))
    | St.sset x e => StL.cons (St.sset x (rwNsE e stack opened names locs)) (rwNsSts rest stack opened names (SL.cons x locs))
    | St.sret e => StL.cons (St.sret (rwNsE e stack opened names locs)) (rwNsSts rest stack opened names locs)
    | St.sexp e => StL.cons (St.sexp (rwNsE e stack opened names locs)) (rwNsSts rest stack opened names locs)
    | St.swhile c body => StL.cons (St.swhile (rwNsE c stack opened names locs) (rwNsSts body stack opened names locs)) (rwNsSts rest stack opened names locs)
    | St.sfor x a b body => StL.cons (St.sfor x (rwNsE a stack opened names locs) (rwNsE b stack opened names locs) (rwNsSts body stack opened names (SL.cons x locs))) (rwNsSts rest stack opened names (SL.cons x locs))
    | St.sforl x e body => StL.cons (St.sforl x (rwNsE e stack opened names locs) (rwNsSts body stack opened names (SL.cons x locs))) (rwNsSts rest stack opened names (SL.cons x locs)))

partial def rwNsE (e : Expr) (stack : SL) (opened : SL) (names : Array SL) (locs : SL) : Expr :=
  match e with
  | Expr.nat _ => e
  | Expr.str _ => e
  | Expr.var x => if slHas locs x then e
    else if gDotHead x locs names then gDot x EL.nil false
    else if gUpHead x names then gUp x EL.nil false names
    else Expr.var (nsResolve x stack opened names)
  | Expr.call f xs => if slHas locs f then Expr.call f (rwNsEL xs stack opened names locs)
    else if gDotHead f locs names then gDot f (rwNsEL xs stack opened names locs) true
    else if gUpHead f names then gUp f (rwNsEL xs stack opened names locs) true names
    else if (strEq f "max" || strEq f "min") && !(hsHas names f) && natEq (elLen xs) 2 then Expr.call ("#tyd:" ++ f) (rwNsEL xs stack opened names locs)
    else Expr.call (nsResolve f stack opened names) (rwNsEL xs stack opened names locs)
  | Expr.bin op a b => Expr.bin op (rwNsE a stack opened names locs) (rwNsE b stack opened names locs)
  | Expr.bnot a => Expr.bnot (rwNsE a stack opened names locs)
  | Expr.ifE c t f => Expr.ifE (rwNsE c stack opened names locs) (rwNsE t stack opened names locs) (rwNsE f stack opened names locs)
  | Expr.mat sc arms => Expr.mat (rwNsE sc stack opened names locs) (rwNsAL arms stack opened names locs)
  | Expr.letE x v b => Expr.letE x (rwNsE v stack opened names locs) (rwNsE b stack opened names (SL.cons x locs))
  | Expr.lam ps b => Expr.lam ps (rwNsE b stack opened names (slAppend ps locs))
  | Expr.clo _ _ _ => e
  | Expr.dob ss => Expr.dob (rwNsSts ss stack opened names locs)
end

mutual
partial def rwNsTyL (tys : TyL) (stack : SL) (opened : SL) (names : Array SL) : TyL :=
  match tys with
  | TyL.nil => TyL.nil
  | TyL.cons h t => TyL.cons (rwNsTy h stack opened names) (rwNsTyL t stack opened names)

partial def rwNsTy (t : Ty) (stack : SL) (opened : SL) (names : Array SL) : Ty :=
  match t with
  | Ty.con n args => Ty.con (nsResolve n stack opened names) (rwNsTyL args stack opened names)
  | Ty.fn a b => Ty.fn (rwNsTy a stack opened names) (rwNsTy b stack opened names)
  | _ => t
end

partial def nsRewriteInst (cur : DL) (stack : SL) (opened : SL) (names : Array SL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r =>
    (match d with
    | Decl.funcD n ps ptys ret body =>
      DL.cons (Decl.funcD n ps (rwNsTyL ptys stack opened names) (rwNsTy ret stack opened names) (rwNsE body stack opened names ps)) (nsRewriteInst r stack opened names)
    | _ => DL.cons d (nsRewriteInst r stack opened names))

partial def rwNsCL (cl : CL) (stack : SL) (opened : SL) (names : Array SL) : CL :=
  match cl with
  | CL.nil => CL.nil
  | CL.cons cn ar tys fns rest => CL.cons cn ar (rwNsTyL tys stack opened names) fns (rwNsCL rest stack opened names)

partial def nsRewrite (cur : DL) (stack : SL) (opened : SL) (names : Array SL) : DL :=
  match cur with
  | DL.nil => DL.nil
  | DL.cons d r =>
    (match d with
    | Decl.localD v =>
      (if isMk v "#ns:" then DL.cons d (nsRewrite r (nsPush stack (mkArg v "#ns:")) opened names)
       else if isMk v "#open:" then DL.cons d (nsRewrite r stack (SL.cons (mkArg v "#open:") opened) names)
       else if strEq v "#end" then
        (match stack with
        | SL.nil => DL.cons d (nsRewrite r SL.nil opened names)
        | SL.cons _ t => DL.cons d (nsRewrite r t opened names))
       else DL.cons d (nsRewrite r stack opened names))
    | Decl.funcD n ps ptys ret body =>
      DL.cons (Decl.funcD (nsDeclName n stack) ps (rwNsTyL ptys stack opened names) (rwNsTy ret stack opened names) (rwNsE body stack opened names ps)) (nsRewrite r stack opened names)
    | Decl.inductiveD tn ps cl =>
      DL.cons (Decl.inductiveD (nsDeclName tn stack) ps (rwNsCL cl stack opened names)) (nsRewrite r stack opened names)
    | Decl.structD sn fl ftys sps =>
      DL.cons (Decl.structD (nsDeclName sn stack) fl (rwNsTyL ftys stack opened names) sps) (nsRewrite r stack opened names)
    | Decl.classD cn p ms mtys =>
      DL.cons (Decl.classD (nsDeclName cn stack) p ms (rwNsTyL mtys stack opened names)) (nsRewrite r stack opened names)
    | Decl.instD cls ity ms =>
      DL.cons (Decl.instD (nsResolve cls stack opened names) (rwNsTy ity stack opened names) (nsRewriteInst ms stack opened names)) (nsRewrite r stack opened names)
    | _ => DL.cons d (nsRewrite r stack opened names))

def resolveNs (ds : DL) : DL :=
  (let names := slToHs (nsCollect ds SL.nil SL.nil) (Array.replicate hsSize SL.nil);
   nsRewrite ds SL.nil SL.nil names)

partial def hasErrD (ds : DL) : Bool :=
  match ds with
  | DL.nil => false
  | DL.cons d r => (match d with
    | Decl.errD => true
    | Decl.localD v => isMk v "#err:" || hasErrD r
    | _ => hasErrD r)

partial def firstErrLine (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r =>
    (match d with
    | Decl.localD v => if isMk v "#err:" then mkArg v "#err:" else firstErrLine r
    | _ => firstErrLine r)

partial def countDL (ds : DL) : Nat :=
  match ds with
  | DL.nil => 0
  | DL.cons _ r => 1 + countDL r

partial def dropDL (ds : DL) (k : Nat) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons _ r => if natEq k 0 then ds else dropDL r (k - 1)

-- v2.11 重複的頂層名稱（真實 Lean 會報 "has already been declared"）
def declName (d : Decl) : String :=
  match d with
  | Decl.funcD n _ _ _ _ => n
  | Decl.structD n _ _ _ => n
  | Decl.inductiveD n _ _ => n
  | Decl.classD n _ _ _ => n
  | _ => ""

partial def dupDeclGo (ds : DL) (seen : SL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => (let n := declName d;
      if strEq n "" then dupDeclGo r seen
      else if slHas seen n then n
      else dupDeclGo r (SL.cons n seen))

def dupDeclErr (rn : DL) (pn : Nat) : String :=
  (let n := dupDeclGo (dropDL rn pn) SL.nil;
   if strEq n "" then "" else "重複定義的名稱 " ++ n)

def compileDL (ds0 : DL) : String :=
  if hasErrD ds0 then
    (let l := firstErrLine ds0;
     if strEq l "" || strEq l "?" then "#error syntax error\n"
     else
       (let off := countNL preludeSrc 0 (strLen preludeSrc);
        "#error syntax error (行 " ++ natToStr (strToNat l 0 0 - off + 1) ++ ")\n"))
  else if strEq (mutProgErr ds0) "" then
    (let rn := resolveNs ds0;
     let de := dupDeclErr rn (countDL (parseSrc (lexFrom preludeSrc 0)));
     if strEq de "" then compileExp (desugarProg (expandAll rn)) else "#error " ++ de ++ "\n")
  else "#error " ++ mutProgErr ds0 ++ "\n"

-- ============ 5c. 多模組編譯（v2.0 分檔） ============
-- 三種模式（由 opts 選擇，deps 為依賴介面（.i0）內容）：
--   --prelude   生成 prelude.c：runtime C + preludeSrc 函式定義（全專案一份）
--   --module    生成單一模組 C：own = 本模組宣告（僅這些生成 f_ 定義），
--               ext = prelude + 依賴介面（只生成原型；inductive 仍生成 static c_）
--   --interface 生成模組介面 .i0：own 宣告的 Lean 簽名語法（函式體以 := 0 佔位）
--   預設（opts 為空）：單檔編譯，行為與 v1.9 完全一致（走 compileDL）。
-- 約束：跨模組不得重名（lake0 建置期檢查）；跨模組 typeclass（instance
--   定義在他模組）不支援——呼叫會在 C 鏈結期報未定義符號。

partial def takeDL (ds : DL) (k : Nat) : DL :=
  match ds with
  | DL.nil => DL.nil
  | DL.cons d r => if natEq k 0 then DL.nil else DL.cons d (takeDL r (k - 1))

-- 型別的「可解析」印出（與 showTy 不同：Ty.gen 不加 ' 前綴，供 .i0 使用）
mutual
partial def sigTy (t : Ty) : String :=
  match t with
  | Ty.con n args => (match args with
    | TyL.nil => n
    | TyL.cons _ _ => "(" ++ n ++ sigArgs args ++ ")")
  | Ty.fn a b => "(" ++ sigTy a ++ " -> " ++ sigTy b ++ ")"
  | Ty.gen g => g
  | Ty.mv k => "?" ++ natToStr k

partial def sigArgs (l : TyL) : String :=
  match l with
  | TyL.nil => ""
  | TyL.cons h r => " " ++ sigTy h ++ sigArgs r
end

partial def paramSig (ps : SL) (ptys : TyL) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p r => (match ptys with
    | TyL.cons t tr => " (" ++ p ++ " : " ++ sigTy t ++ ")" ++ paramSig r tr
    | TyL.nil => " (" ++ p ++ " : Nat)" ++ paramSig r TyL.nil)

partial def ctorSigArgs (tys : TyL) (i : Nat) : String :=
  match tys with
  | TyL.nil => ""
  | TyL.cons t r => " (x" ++ natToStr i ++ " : " ++ sigTy t ++ ")" ++ ctorSigArgs r (i + 1)

partial def sigCtors (cl : CL) : String :=
  match cl with
  | CL.nil => ""
  | CL.cons cn _ tys _ rest => "\n  | " ++ cn ++ ctorSigArgs tys 0 ++ sigCtors rest

partial def sigFields (fl : SL) (ftys : TyL) : String :=
  match fl with
  | SL.nil => ""
  | SL.cons f r => (match ftys with
    | TyL.cons t tr => "\n  " ++ f ++ " : " ++ sigTy t ++ sigFields r tr
    | TyL.nil => sigFields r TyL.nil)

partial def indParams (ps : SL) : String :=
  match ps with
  | SL.nil => ""
  | SL.cons p r => " (" ++ p ++ " : Type)" ++ indParams r

def sigOfDecl (d : Decl) : String :=
  match d with
  | Decl.inductiveD tn ps cl => "inductive " ++ tn ++ indParams ps ++ " where" ++ sigCtors cl ++ "\n"
  | Decl.structD sn fl ftys sps => "structure " ++ sn ++ indParams sps ++ " where" ++ sigFields fl ftys ++ "\n"
  | Decl.classD cn p ms mtys => "class " ++ cn ++ " (" ++ p ++ " : Type) where" ++ sigFields ms mtys ++ "\n"
  | Decl.funcD n ps ptys ret _ => (match ps with
    | SL.cons p _ => if strEq p "_projself" then "" else "def " ++ n ++ paramSig ps ptys ++ " : " ++ sigTy ret ++ " := 0\n"
    | SL.nil => "def " ++ n ++ paramSig ps ptys ++ " : " ++ sigTy ret ++ " := 0\n")
  | _ => ""

partial def sigOfDeclsL (ds : DL) : List String :=
  match ds with
  | DL.nil => List.nil
  | DL.cons d r => List.cons (sigOfDecl d) (sigOfDeclsL r)

def sigOfDecls (ds : DL) : String := strConcat (sigOfDeclsL ds)

def genFnsAllM (ds cur : DL) : String := strConcat (genFnsL (withIdx ds) cur)

-- ext：外部宣告（prelude + 依賴介面，只出原型）；cur：本模組（提升後，出定義）
def genProgramM (ext cur : DL) : String :=
  libmDef cur ++ prelude ++ genCtorsAll (appendDL ext cur) ++ genProtosAll ext ++ genProtosAll cur ++ genFnsAllM (appendDL ext cur) cur ++ genDriver (appendDL ext cur)

def compileExpM (ext cur : DL) : String :=
  match elabDecls (withIdx (appendDL ext cur)) cur (TSt.mk SubL.nil 0 "" CsL.nil) with
  | SD.mk st out => (match st with
    | TSt.mk _ _ e _ => if strEq e "" then genProgramM ext (liftProgM ext (balProg out)) else "#error " ++ e ++ "\n")

def compileDLM (src deps opts : String) : String :=
  (let all := parseSrc (lexFrom (preludeSrc ++ deps ++ src) 0);
   let pn := countDL (parseSrc (lexFrom preludeSrc 0));
   let en := countDL (parseSrc (lexFrom deps 0));
   let own := if strEq opts "--prelude" then takeDL all pn else dropDL all (pn + en);
   let ext := if strEq opts "--prelude" then DL.nil else takeDL all (pn + en);
   if hasErrD own then
    (let l := firstErrLine own;
     if strEq l "" || strEq l "?" then "#error syntax error\n"
     else
       (let off := countNL preludeSrc 0 (strLen preludeSrc) + countNL deps 0 (strLen deps);
        "#error syntax error (行 " ++ natToStr (strToNat l 0 0 - off + 1) ++ ")\n"))
   else if strEq (mutProgErr own) "" then
    (let ek := if strEq opts "--prelude" then 0 else pn + en;
     let rnAll := resolveNs (appendDL ext own);
     let rnExt := takeDL rnAll ek;
     let rnOwn := dropDL rnAll ek;
     let de := dupDeclErr rnOwn 0;
     if !(strEq de "") then "#error " ++ de ++ "\n"
     else if strEq opts "--interface" then sigOfDecls rnOwn
     else
      (let dsg := desugarProg (appendDL (expandProg rnAll rnOwn 0) (dispatchAll rnOwn rnOwn));
       compileExpM rnExt dsg))
   else "#error " ++ mutProgErr own ++ "\n")

-- ============ 11. v3.0 .olean 寫出器（Lean 4.36 compacted region，header v2） ============
-- 物件圖以 OV 表示；寫出時後序（子物件在前）並做結構共用（與 Lean 的 object_compactor 相同），
-- 所以同樣的 ModuleData 會得到逐位元相同的檔案。位址 = 基底 + 檔案偏移；根物件位址寫在 0x58。

mutual
inductive OV where
  | sc (n : Nat)
  | ctor (tag : Nat) (fs : OVL) (sb : ByteArray)
  | str (s : String)
  | arr (xs : OVL)
  deriving Inhabited

inductive OVL where
  | nil
  | cons (h : OV) (t : OVL)
  deriving Inhabited
end

def olM : UInt64 := 0xc6a4a7935bd1e995

def olRdU64 (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc j => acc ||| ((b.get! (i + j)).toUInt64 <<< (8 * j).toUInt64)) 0

partial def olMurTail (b : ByteArray) (off : Nat) (n : Nat) (h : UInt64) : UInt64 :=
  if n == 0 then h
  else olMurTail b off (n - 1) (h ^^^ ((b.get! (off + n - 1)).toUInt64 <<< (8 * (n - 1)).toUInt64))

partial def olMurBlocks (b : ByteArray) (i nb : Nat) (h : UInt64) : UInt64 :=
  if i >= nb then h
  else
    (let k0 := olRdU64 b (i * 8) * olM;
     let k1 := (k0 ^^^ (k0 >>> 47)) * olM;
     olMurBlocks b (i + 1) nb ((h ^^^ k1) * olM))

-- Lean 的 String.hash：MurmurHash64A，種子 11
def olMurmur (b : ByteArray) (seed : UInt64) : UInt64 :=
  (let len := b.size;
   let h1 := olMurBlocks b 0 (len / 8) (seed ^^^ (len.toUInt64 * olM));
   let t := len % 8;
   let h2 := if t == 0 then h1 else olMurTail b (len - t) t h1 * olM;
   let h3 := (h2 ^^^ (h2 >>> 47)) * olM;
   h3 ^^^ (h3 >>> 47))

-- Lean 的 mixHash（lean_uint64_mix_hash）
def olMix (a1 a2 : UInt64) : UInt64 :=
  (let k := a2 * olM;
   ((k >>> 47) ^^^ (a1 ^^^ k) ^^^ olM) * olM)

def olPushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (List.range 8).foldl (fun acc j => acc.push ((x >>> (8 * j).toUInt64).toUInt8)) b

def olPushNat (b : ByteArray) (n : Nat) : ByteArray := olPushU64 b n.toUInt64

def olPushU32 (b : ByteArray) (x : UInt32) : ByteArray :=
  (List.range 4).foldl (fun acc j => acc.push ((x >>> (8 * j).toUInt32).toUInt8)) b

partial def olPad (b : ByteArray) : ByteArray :=
  if b.size % 8 == 0 then b else olPad (b.push 0)

partial def olZeros (b : ByteArray) (n : Nat) : ByteArray :=
  if n == 0 then b else olZeros (b.push 0) (n - 1)

-- Name：anonymous = box 0；str p s = 建構子 1 (p, s)＋8 位元組雜湊；num p n = 建構子 2 (p, n)＋雜湊
structure ONm where
  nv : OV
  nh : UInt64
  deriving Inhabited

def olNameAnon : ONm := ONm.mk (OV.sc 0) 1723

def olNameStr (p : ONm) (s : String) : ONm :=
  (let h := olMix p.nh (olMurmur s.toUTF8 11);
   ONm.mk (OV.ctor 1 (OVL.cons p.nv (OVL.cons (OV.str s) OVL.nil)) (olPushU64 ByteArray.empty h)) h)

def olNameNum (p : ONm) (n : Nat) : ONm :=
  (let h := olMix p.nh n.toUInt64;
   ONm.mk (OV.ctor 2 (OVL.cons p.nv (OVL.cons (OV.sc n) OVL.nil)) (olPushU64 ByteArray.empty h)) h)

def olIsDigits (s : String) : Bool := !s.isEmpty && s.all (fun c => c.isDigit)

-- 點分隔的名稱；純數字的片段當成 Name.num（例如 _private.X.0.Y）
def olName (s : String) : ONm :=
  if s == "" then olNameAnon else
  (s.splitOn ".").foldl (fun acc c => if olIsDigits c then olNameNum acc c.toNat! else olNameStr acc c) olNameAnon

-- 寫出狀態：已寫出的物件（位元組）、各物件的位址（結構共用表）、基底
structure OSt where
  out : ByteArray
  tbl : Array (List (ByteArray × Nat))
  base : Nat
  deriving Inhabited

structure OR where
  ost : OSt
  addr : Nat
  deriving Inhabited

partial def olLook (t : List (ByteArray × Nat)) (k : ByteArray) : Nat :=
  match t with
  | [] => 0
  | (b, a) :: r => if b == k then a else olLook r k

-- v3.1 結構共用表：以物件位元組的雜湊分 65536 桶（原本的單一串列在大模組上是平方時間）
partial def olHashGo (b : ByteArray) (i : Nat) (h : Nat) : Nat :=
  if i < b.size then olHashGo b (i + 1) ((h * 31 + (b.get! i).toNat) % 1000000007) else h

def olBucket (b : ByteArray) : Nat := olHashGo b 0 7 % 65536

-- 寫入一個物件（子物件已寫出），相同內容只留一份
-- 先用 match 一次取出全部欄位，st 隨即死亡，out／tbl 回到唯一引用才能就地更新（IR 後端在 ruolean 上執行時）
def olEmitK (st : OSt) (ob : ByteArray) (k : Nat) (bk : List (ByteArray × Nat)) : OR :=
  (let hit := olLook bk ob;
   if hit != 0 then OR.mk st hit
   else (match st with
     | OSt.mk out tbl base => (let a := base + 0x60 + out.size;
         OR.mk (OSt.mk (out ++ ob) (tbl.set! k ((ob, a) :: bk)) base) a)))

def olEmit (st : OSt) (ob : ByteArray) : OR :=
  match st with
  | OSt.mk _ tbl _ => olEmitK st ob (olBucket ob) (tbl[olBucket ob]!)

def olHdr (b : ByteArray) (cs other tag : Nat) : ByteArray :=
  ((((((b.push 0).push 0).push 0).push 0).push (cs % 256).toUInt8).push (cs / 256).toUInt8 |>.push other.toUInt8).push tag.toUInt8

structure OLR where
  lst : OSt
  addrs : List Nat
  deriving Inhabited

mutual
partial def olWrite (st : OSt) (v : OV) : OR :=
  match v with
  | OV.sc n => OR.mk st (2 * n + 1)
  | OV.str s =>
    (let bs := s.toUTF8;
     let ob := olPad ((olPushNat (olPushNat (olPushNat (olHdr ByteArray.empty 1 0 249) (bs.size + 1)) (bs.size + 1)) s.length ++ bs).push 0);
     olEmit st ob)
  | OV.arr xs => (match olWriteL st xs with
    | OLR.mk s2 as =>
      (let n := as.length;
       let ob := as.foldl (fun acc a => olPushNat acc a) (olPushNat (olPushNat (olHdr ByteArray.empty 1 0 246) n) n);
       olEmit s2 ob))
  | OV.ctor tag fs sb => (match olWriteL st fs with
    | OLR.mk s2 as =>
      (let n := as.length;
       let body := olPad (as.foldl (fun acc a => olPushNat acc a) ByteArray.empty ++ sb);
       olEmit s2 (olHdr ByteArray.empty (8 + body.size) n tag ++ body)))

partial def olWriteL (st : OSt) (xs : OVL) : OLR :=
  match xs with
  | OVL.nil => OLR.mk st []
  | OVL.cons h t => (match olWrite st h with
    | OR.mk s2 a => (match olWriteL s2 t with
      | OLR.mk s3 as => OLR.mk s3 (a :: as)))
end

def olFixStr (s : String) (n : Nat) : ByteArray := olZeros s.toUTF8 (n - s.utf8ByteSize)

-- 整個檔案：檔頭（olean、版本 2、旗標 1、"4.36.0"、git hash）＋基底＋根位址＋物件
def olFile (modName : String) (root : OV) : ByteArray :=
  (let h := (olName modName).nh.toNat;
   let base := h % 0x7f0000000000 / 65536 * 65536;
   match olWrite (OSt.mk ByteArray.empty (Array.replicate 65536 []) base) root with
   | OR.mk st ra =>
     ((((ByteArray.empty ++ "olean".toUTF8).push 2).push 1 ++ olFixStr "4.36.0" 33 ++ "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9".toUTF8
       |> fun b => olPushNat b base) |> fun b => olPushNat b ra) ++ st.out)

def olList (xs : List OV) : OVL := xs.foldr (fun x acc => OVL.cons x acc) OVL.nil

def olBytes (xs : List Nat) : ByteArray := xs.foldl (fun b x => b.push x.toUInt8) ByteArray.empty

-- Import { module, importAll := false, isExported := true, isMeta }
def olImport (m : String) (isMeta : Bool) : OV :=
  OV.ctor 0 (olList [(olName m).nv]) (olBytes [0, 1, if isMeta then 1 else 0])

-- 空模組的 ModuleData（imports、constNames、constants、extraConstNames、entries；isModule := false）
def olModuleData : OV :=
  OV.ctor 0 (olList [
      OV.arr (olList [olImport "Init" false, olImport "Init" true]),
      OV.arr OVL.nil, OV.arr OVL.nil, OV.arr OVL.nil,
      OV.arr (olList [
        OV.ctor 0 (olList [(olName "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt").nv, OV.arr (olList [OV.sc 0])]) ByteArray.empty,
        OV.ctor 0 (olList [(olName "Lean.deprecatedModuleExt").nv, OV.arr (olList [OV.sc 0])]) ByteArray.empty])])
    (olBytes [0])

def oleanOf (modName : String) (_src : String) : ByteArray := olFile modName olModuleData

def olEntry (ext : String) (xs : List OV) : OV := OV.ctor 0 (olList [(olName ext).nv, OV.arr (olList xs)]) ByteArray.empty

def olModuleDataE (extraNames : List OV) (extra : List OV) : OV :=
  OV.ctor 0 (olList [
      OV.arr (olList [olImport "Init" false, olImport "Init" true]),
      OV.arr OVL.nil, OV.arr OVL.nil, OV.arr (olList extraNames),
      OV.arr (olList (extra ++ [
        olEntry "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt" [OV.sc 0],
        olEntry "Lean.deprecatedModuleExt" [OV.sc 0]]))])
    (olBytes [0])


-- ============ 11b. v3.3 kernel Expr／ConstantInfo（寫進 .olean 的常數） ============
-- Expr 物件：物件欄位之後是計算欄位 data : UInt64（雜湊 32｜深度 8｜四個旗標｜鬆綁 bvar 範圍 20），
-- 公式照抄 Lean 4.36 的 Expr.data（app 以 mixHash 混合兩個完整的 data 字）。
-- data 錯了真 Lean 的 Expr 相等比較（先比雜湊）會失敗，所以由 leanchecker 重新檢查來驗收。
structure KE where
  kv : OV
  kd : UInt64
  deriving Inhabited

def kH32 (x : UInt64) : UInt64 := x &&& 0xffffffff

def kDep (d : UInt64) : UInt64 := (d >>> 32) &&& 255

def kRng (d : UInt64) : UInt64 := d >>> 44

def kFlg (d : UInt64) : UInt64 := d &&& 0xf0000000000

def kMax (a b : UInt64) : UInt64 := if a < b then b else a

def kPack (h r dep fl : UInt64) : UInt64 :=
  kH32 h ||| ((if dep > 255 then 255 else dep) <<< 32) ||| fl ||| (r <<< 44)

def kSc (d : UInt64) : ByteArray := olPushU64 ByteArray.empty d

-- Lean 的 List：nil = box 0，cons = 建構子 1 (h, t)
def kListOV (xs : List OV) : OV := xs.foldr (fun x acc => OV.ctor 1 (olList [x, acc]) ByteArray.empty) (OV.sc 0)

-- Level.zero：建構子 0，沒有物件欄位，data = 2221（深度 0、無 mvar／param）
def kLvlZero : OV := OV.ctor 0 OVL.nil (kSc 2221)

partial def kLvlsH (n : Nat) (h : UInt64) : UInt64 := if n == 0 then h else kLvlsH (n - 1) (olMix h 2221)

partial def kLvlsOV (n : Nat) : List OV := if n == 0 then [] else kLvlZero :: kLvlsOV (n - 1)

-- const n [zero, …]（nl 個 universe 參數一律填 0：lean0 的型別都在 Type）
def kConstL (nm : String) (nl : Nat) : KE :=
  (let n := olName nm;
   let d := kPack (olMix 5 (olMix n.nh (kLvlsH nl 7))) 0 0 0;
   KE.mk (OV.ctor 4 (olList [n.nv, kListOV (kLvlsOV nl)]) (kSc d)) d)

def kConst (nm : String) : KE := kConstL nm 0

def kApp (f a : KE) : KE :=
  (let d := kPack (olMix f.kd a.kd) (kMax (kRng f.kd) (kRng a.kd)) (kMax (kDep f.kd) (kDep a.kd) + 1) (kFlg (f.kd ||| a.kd));
   KE.mk (OV.ctor 5 (olList [f.kv, a.kv]) (kSc d)) d)

def kApps (f : KE) (as : List KE) : KE := as.foldl kApp f

def kBVar (i : Nat) : KE :=
  (let d := kPack (olMix 7 i.toUInt64) (i.toUInt64 + 1) 0 0;
   KE.mk (OV.ctor 0 (olList [OV.sc i]) (kSc d)) d)

-- lam（tag 6）／forallE（tag 7）：name、type、body，data 之後一個位元組 binderInfo（0 = default）
def kBind (tag : Nat) (x : String) (t b : KE) : KE :=
  (let dep := kMax (kDep t.kd) (kDep b.kd) + 1;
   let rb := kRng b.kd;
   let d := kPack (olMix dep (olMix (kH32 t.kd) (kH32 b.kd))) (kMax (kRng t.kd) (if rb == 0 then 0 else rb - 1)) dep (kFlg (t.kd ||| b.kd));
   KE.mk (OV.ctor tag (olList [(olName x).nv, t.kv, b.kv]) ((kSc d).push 0)) d)

def kPi (x : String) (t b : KE) : KE := kBind 7 x t b

def kLam (x : String) (t b : KE) : KE := kBind 6 x t b

def kArrow (a b : KE) : KE := kPi "a" a b

def kNatLit (n : Nat) : KE :=
  (let d := kPack (olMix 3 n.toUInt64) 0 0 0;
   KE.mk (OV.ctor 9 (olList [OV.ctor 0 (olList [OV.sc n]) ByteArray.empty]) (kSc d)) d)

-- ConstantInfo.opaqueInfo（tag 3）{ toConstantVal := {name, levelParams := [], type}, value, all := [name], isUnsafe := false }
def kOpaque (nm : String) (ty v : KE) : OV :=
  (let n := (olName nm).nv;
   OV.ctor 3 (olList [OV.ctor 0 (olList [OV.ctor 0 (olList [n, OV.sc 0, ty.kv]) ByteArray.empty, v.kv, kListOV [n]]) (olBytes [0])]) ByteArray.empty)

-- IO α 的值 fun (w : Void IO.RealWorld) => @EST.Out.ok IO.Error IO.RealWorld α v w（IO α 展開後就是這個函式型別）
def kIOVal (a v : KE) : KE :=
  kLam "w" (kApp (kConst "Void") (kConst "IO.RealWorld"))
    (kApps (kConst "EST.Out.ok") [kConst "IO.Error", kConst "IO.RealWorld", a, v, kBVar 0])

-- main 的常數：IR 的 main 一個參數（世界）是 IO Unit，兩個參數（args、世界）是 List String → IO UInt32
def kMainConst (np : Nat) : OV :=
  if np == 1 then
    kOpaque "main" (kApp (kConst "IO") (kConst "Unit")) (kIOVal (kConst "Unit") (kConst "Unit.unit"))
  else
    (let ls := kApp (kConstL "List" 1) (kConst "String");
     let u32 := kConst "UInt32";
     kOpaque "main" (kArrow ls (kApp (kConst "IO") u32)) (kLam "args" ls (kIOVal u32 (kApp (kConst "UInt32.ofNat") (kNatLit 0)))))

def kStrLit (str : String) : KE :=
  (let d := kPack (olMix 3 (olMurmur str.toUTF8 11)) 0 0 0;
   KE.mk (OV.ctor 9 (olList [OV.ctor 1 (olList [OV.str str]) ByteArray.empty]) (kSc d)) d)

-- v3.3 可匯出的型別：Nat、String、Bool、Char 與它們的 List／Option／Array（一階、單型）
partial def kTyLLen (as : TyL) : Nat :=
  match as with
  | TyL.nil => 0
  | TyL.cons _ r => 1 + kTyLLen r

partial def kTyArg (as : TyL) : Ty :=
  match as with
  | TyL.cons h _ => h
  | TyL.nil => Ty.gen "?"

partial def kTyOk (t : Ty) : Bool :=
  match t with
  | Ty.con n as =>
    if strEq n "Nat" || strEq n "String" || strEq n "Bool" || strEq n "Char" then kTyLLen as == 0
    else if strEq n "List" || strEq n "Option" || strEq n "Array" then kTyLLen as == 1 && kTyOk (kTyArg as)
    else false
  | _ => false

partial def kSLHd (ns : SL) : String :=
  match ns with
  | SL.cons h _ => h
  | SL.nil => "x"

partial def kSLTl (ns : SL) : SL :=
  match ns with
  | SL.cons _ r => r
  | SL.nil => SL.nil

-- 參數名稱用原始碼裡的名稱（#check 顯示 (n : Nat)）
-- 匯出的使用者函式（哨兵 __preludeEnd 之後、至少一個參數、參數與回傳型別都可匯出）
structure KX where
  xn : String
  xns : SL
  xps : TyL
  xr : Ty
  xg : Nat
  xk : OV
  deriving Inhabited

partial def kIn (xs : List String) (x : String) : Bool :=
  match xs with
  | [] => false
  | y :: r => strEq x y || kIn r x

-- ============ v3.4 使用者的 inductive／structure 寫成 kernel 常數 ============
-- 每個型別寫出 inductInfo、各建構子的 ctorInfo、遞迴子 recInfo（含規則）；遞迴子的形狀照 kernel 的產生方式
-- （leanchecker 重新加入 inductive 後會逐一比對建構子與遞迴子）。互相遞迴的型別依相依關係分成 mutual 區塊。
-- 不支援（整個區塊跳過）：nested（List T 之類的欄位）、reflexive（函式型別的遞迴欄位）、用到不認識的型別。

-- Level：succ zero（Type 的層級）與參數 u（遞迴子的 motive 層級）；Level.data = 雜湊 32｜hasMVar｜hasParam｜深度（第 40 位起）
def kLvl1D : UInt64 := kH32 (olMix 2243 2221) ||| ((1 : UInt64) <<< 40)

def kLvl1 : OV := OV.ctor 1 (olList [kLvlZero]) (kSc kLvl1D)

def kLvlUD : UInt64 := kH32 (olMix 2239 (olName "u").nh) ||| ((1 : UInt64) <<< 33)

def kLvlU : OV := OV.ctor 4 (olList [(olName "u").nv]) (kSc kLvlUD)

def kSortL (lv : OV) (ld : UInt64) : KE :=
  (let fl := if ((ld >>> 33) &&& 1) == 1 then ((1 : UInt64) <<< 43) else 0;
   let d := kPack (olMix 11 (kH32 ld)) 0 0 fl;
   KE.mk (OV.ctor 3 (olList [lv]) (kSc d)) d)

def kType : KE := kSortL kLvl1 kLvl1D

def kSortU : KE := kSortL kLvlU kLvlUD

-- const n.{u}
def kConstU (nm : String) : KE :=
  (let n := olName nm;
   let d := kPack (olMix 5 (olMix n.nh (olMix 7 (kH32 kLvlUD)))) 0 0 ((1 : UInt64) <<< 43);
   KE.mk (OV.ctor 4 (olList [n.nv, kListOV [kLvlU]]) (kSc d)) d)

-- 有 binderInfo 的 lam／forallE（0 default、1 implicit）
def kBindI (tag : Nat) (x : String) (t b : KE) (bi : Nat) : KE :=
  (let dep := kMax (kDep t.kd) (kDep b.kd) + 1;
   let rb := kRng b.kd;
   let d := kPack (olMix dep (olMix (kH32 t.kd) (kH32 b.kd))) (kMax (kRng t.kd) (if rb == 0 then 0 else rb - 1)) dep (kFlg (t.kd ||| b.kd));
   KE.mk (OV.ctor tag (olList [(olName x).nv, t.kv, b.kv]) ((kSc d).push bi.toUInt8)) d)

-- 區塊內的資料：建構子（全名、欄位型別）、型別（名稱、參數、建構子）
structure KC where
  cn : String
  cty : List Ty
  cfs : List String
  deriving Inhabited

structure KI where
  iname : String
  ips : List String
  ics : List KC
  ist : Bool
  ifs : List String
  icl : Bool
  deriving Inhabited

partial def kTyList (ts : TyL) : List Ty :=
  match ts with
  | TyL.nil => []
  | TyL.cons h r => h :: kTyList r

partial def kSLList (xs : SL) : List String :=
  match xs with
  | SL.nil => []
  | SL.cons h r => h :: kSLList r

-- v3.5 沒有名稱的欄位與真 Lean 一樣取 a、a_1、a_2…（避開已用過的名稱）
partial def kFreshA (used : List String) (k : Nat) : String :=
  (let n := if k == 0 then "a" else "a_" ++ toString k;
   if kIn used n then kFreshA used (k + 1) else n)

partial def kFixNames (ns : List String) (used : List String) : List String :=
  match ns with
  | [] => []
  | n :: r => (let m := if strEq n "" || startsWith n "_" then kFreshA used 0 else n;
    m :: kFixNames r (m :: used))

partial def kCtors (tn : String) (cl : CL) : List KC :=
  match cl with
  | CL.nil => []
  | CL.cons cn _ tys fns rest => KC.mk (tn ++ "." ++ cn) (kTyList tys) (kFixNames (kSLList fns) []) :: kCtors tn rest

-- 哨兵 __preludeEnd 之後的 inductive／structure
partial def kIndsOf (ds : DL) (after : Bool) : List KI :=
  match ds with
  | DL.nil => []
  | DL.cons d r => (match d with
    | Decl.funcD n _ _ _ _ => kIndsOf r (after || strEq n "__preludeEnd")
    | Decl.inductiveD tn ps cl => if after then KI.mk tn (kSLList ps) (kCtors tn cl) false [] false :: kIndsOf r after else kIndsOf r after
    | Decl.structD sn fs tys ps => if after then KI.mk sn (kSLList ps) [KC.mk (sn ++ ".mk") (kTyList tys) (kSLList fs)] true (kSLList fs) false :: kIndsOf r after else kIndsOf r after
    | Decl.instD c _ body => if after && strEq c "#sdef" then kIndsOf (appendDL body r) after else kIndsOf r after
    | _ => kIndsOf r after)

-- Init 裡的型別與它們的 universe 參數個數（99 = 不認識）
def kInitLv (n : String) : Nat :=
  if strEq n "List" || strEq n "Option" || strEq n "Array" then 1
  else if strEq n "Prod" || strEq n "Except" then 2
  else if strEq n "Nat" || strEq n "Int" || strEq n "String" || strEq n "Char" || strEq n "Bool" || strEq n "Float"
    || strEq n "UInt8" || strEq n "UInt16" || strEq n "UInt32" || strEq n "UInt64" || strEq n "USize"
    || strEq n "ByteArray" || strEq n "Unit" then 0
  else 99

-- 型別裡出現的使用者型別名稱
mutual
partial def kTyUsers (t : Ty) (acc : List String) : List String :=
  match t with
  | Ty.con n as => kTyLUsers as (if kInitLv n == 99 then n :: acc else acc)
  | Ty.fn a b => kTyUsers a (kTyUsers b acc)
  | _ => acc

partial def kTyLUsers (as : TyL) (acc : List String) : List String :=
  match as with
  | TyL.nil => acc
  | TyL.cons h r => kTyUsers h (kTyLUsers r acc)
end

partial def kAnyIn (xs ys : List String) : Bool :=
  match xs with
  | [] => false
  | x :: r => kIn ys x || kAnyIn r ys

partial def kAllIn (xs ys : List String) : Bool :=
  match xs with
  | [] => true
  | x :: r => kIn ys x && kAllIn r ys

partial def kIUsers (cs : List KC) (acc : List String) : List String :=
  match cs with
  | [] => acc
  | c :: r => kIUsers r (c.cty.foldl (fun a t => kTyUsers t a) acc)

partial def kFindI (is : List KI) (n : String) : KI :=
  match is with
  | [] => KI.mk "" [] [] false [] false
  | i :: r => if strEq i.iname n then i else kFindI r n

-- 傳遞閉包：從 n 出發可達的使用者型別
partial def kReach (is : List KI) (work : List String) (seen : List String) : List String :=
  match work with
  | [] => seen
  | w :: r => if kIn seen w then kReach is r seen
    else kReach is (kIUsers (kFindI is w).ics r) (w :: seen)

-- 參數是否恰好是 p1 … pn（區塊內型別的出現必須是統一參數）
partial def kIsParams (as : TyL) (ps : List String) : Bool :=
  match as with
  | TyL.nil => ps.isEmpty
  | TyL.cons h r => (match ps with
    | [] => false
    | p :: pr => (match h with
      | Ty.gen g => strEq g p && kIsParams r pr
      | _ => false))

-- 欄位型別是否可寫出：區塊內型別只能直接出現在最外層（不 nested）、不能出現在函式型別裡
mutual
partial def kFieldOk (blk : List String) (ok : List String) (ps : List String) (t : Ty) : Bool :=
  match t with
  | Ty.con n as => if kIn blk n then kIsParams as ps else kTyOkIn blk ok ps t
  | _ => kTyOkIn blk ok ps t

partial def kTyOkIn (blk : List String) (ok : List String) (ps : List String) (t : Ty) : Bool :=
  match t with
  | Ty.gen g => kIn ps g
  | Ty.con n as => !(kIn blk n) && (kInitLv n != 99 || kIn ok n) && kTyLOkIn blk ok ps as
  | Ty.fn a b => kTyOkIn blk ok ps a && kTyOkIn blk ok ps b
  | _ => false

partial def kTyLOkIn (blk : List String) (ok : List String) (ps : List String) (as : TyL) : Bool :=
  match as with
  | TyL.nil => true
  | TyL.cons h r => kTyOkIn blk ok ps h && kTyLOkIn blk ok ps r
end

partial def kCsOk (blk ok ps : List String) (cs : List KC) : Bool :=
  match cs with
  | [] => true
  | c :: r => c.cty.all (fun t => kFieldOk blk ok ps t) && kCsOk blk ok ps r

partial def kSameStr (a b : List String) : Bool :=
  match a with
  | [] => b.isEmpty
  | x :: r => (match b with
    | [] => false
    | y :: s => strEq x y && kSameStr r s)

partial def kBlkOk (blk ok : List String) (ps : List String) (mem : List KI) : Bool :=
  match mem with
  | [] => true
  | i :: r => kSameStr i.ips ps && kCsOk blk ok ps i.ics && kBlkOk blk ok ps r

-- 區塊內型別名稱的參照與 de Bruijn：env 由內往外列出綁定的名稱（參數 "p:a"、motive "m:T"、minor "c:T.k"、欄位 "f:i"）
partial def kIdx (env : List String) (x : String) (i : Nat) : Nat :=
  match env with
  | [] => i
  | y :: r => if strEq x y then i else kIdx r x (i + 1)

def kVar (env : List String) (x : String) : KE := kBVar (kIdx env x 0)

mutual
partial def kTyT (env : List String) (t : Ty) : KE :=
  match t with
  | Ty.gen g => kVar env ("p:" ++ g)
  | Ty.con n as => kApps (kConstL n (if kInitLv n == 99 then 0 else kInitLv n)) (kTyLT env as)
  | Ty.fn a b => kPi "a✝" (kTyT env a) (kTyT ("#" :: env) b)
  | _ => kConst "Nat"

partial def kTyLT (env : List String) (as : TyL) : List KE :=
  match as with
  | TyL.nil => []
  | TyL.cons h r => kTyT env h :: kTyLT env r
end

def kPVars (env : List String) (ps : List String) : List KE := ps.map (fun p => kVar env ("p:" ++ p))

-- I p1 … pn
def kIApp (env : List String) (ps : List String) (n : String) : KE := kApps (kConst n) (kPVars env ps)

-- ∀ (參數 : Type)…, body（body 由 env 建出）
partial def kPiParams (env : List String) (ps : List String) (bi : Nat) (tag : Nat) (k : List String → KE) : KE :=
  match ps with
  | [] => k env
  | p :: r => kBindI tag p kType (kPiParams (("p:" ++ p) :: env) r bi tag k) bi

-- 型別：∀ (a : Type)…, Type
def kIndType (ps : List String) : KE := kPiParams [] ps 0 7 (fun _ => kType)

-- 欄位依序綁定（名稱 f:0、f:1 …），最後呼叫 k
def kFName (ns : List String) (i : Nat) : String :=
  match ns.drop i with
  | n :: _ => n
  | [] => "x" ++ toString i

partial def kPiFieldsN (ns : List String) (env : List String) (ts : List Ty) (i : Nat) (tag : Nat) (k : List String → KE) : KE :=
  match ts with
  | [] => k env
  | t :: r => kBindI tag (kFName ns i) (kTyT env t) (kPiFieldsN ns (("f:" ++ toString i) :: env) r (i + 1) tag k) 0

partial def kFVars (env : List String) (n : Nat) (i : Nat) : List KE :=
  if i >= n then [] else kVar env ("f:" ++ toString i) :: kFVars env n (i + 1)

-- 建構子型別：∀ {參數}, ∀ (欄位), I 參數
def kCtorType (i : KI) (c : KC) : KE :=
  kPiParams [] i.ips 1 7 (fun e => kPiFieldsN c.cfs e c.cty 0 7 (fun e2 => kIApp e2 i.ips i.iname))

-- 遞迴欄位（型別是區塊內的型別）：(欄位編號, 型別名)
partial def kRecFields (blk : List String) (ts : List Ty) (i : Nat) : List (Nat × String) :=
  match ts with
  | [] => []
  | t :: r => (match t with
    | Ty.con n _ => if kIn blk n then (i, n) :: kRecFields blk r (i + 1) else kRecFields blk r (i + 1)
    | _ => kRecFields blk r (i + 1))

-- motive_T : (t : T 參數) → Sort u
def kMotiveTy (env : List String) (ps : List String) (n : String) : KE := kPi "t" (kIApp env ps n) kSortU

-- minor 的型別：∀ 欄位, ∀ (ih : motive_R f_i)…, motive_T (c 參數 欄位)
partial def kIHs (env : List String) (rs : List (Nat × String)) (k : List String → KE) : KE :=
  match rs with
  | [] => k env
  | (fi, rn) :: r => kPi "ih" (kApp (kVar env ("m:" ++ rn)) (kVar env ("f:" ++ toString fi))) (kIHs ("#" :: env) r k)

def kMinorTy (env : List String) (blk : List String) (i : KI) (c : KC) : KE :=
  kPiFieldsN c.cfs env c.cty 0 7 (fun e => kIHs e (kRecFields blk c.cty 0)
    (fun e2 => kApp (kVar e2 ("m:" ++ i.iname)) (kApps (kConst c.cn) (kPVars e2 i.ips ++ kFVars e2 c.cty.length 0))))

def kShort (n : String) : String :=
  match (n.splitOn ".").reverse with
  | h :: _ => h
  | [] => n

partial def kAllCtors (mem : List KI) : List (KI × KC) :=
  match mem with
  | [] => []
  | i :: r => i.ics.map (fun c => (i, c)) ++ kAllCtors r

-- 依序綁定 motive（tag 7 時 implicit）
def kMotNm (n k : Nat) : String := if n == 1 then "motive" else "motive_" ++ toString k

-- v3.5 單一型別叫 motive，mutual 區塊叫 motive_1、motive_2…（與真 Lean 相同）
partial def kBindMotsM (env : List String) (ps : List String) (ms : List KI) (n k1 tag : Nat) (k : List String → KE) : KE :=
  match ms with
  | [] => k env
  | m :: r => kBindI tag (kMotNm n k1) (kMotiveTy env ps m.iname) (kBindMotsM (("m:" ++ m.iname) :: env) ps r n (k1 + 1) tag k) 1

partial def kMemCtors (mem : List KI) : List KC :=
  match mem with
  | [] => []
  | i :: r => i.ics ++ kMemCtors r

partial def kBindMinors (env : List String) (blk : List String) (cs : List (KI × KC)) (tag : Nat) (k : List String → KE) : KE :=
  match cs with
  | [] => k env
  | (i, c) :: r => kBindI tag (kShort c.cn) (kMinorTy env blk i c) (kBindMinors (("c:" ++ c.cn) :: env) blk r tag k) 0

-- 參數、motive、minor 的完整前綴（tag 7 = ∀ 用於型別、6 = λ 用於規則）
def kRecPrefix (ps : List String) (mem : List KI) (blk : List String) (tag : Nat) (k : List String → KE) : KE :=
  kPiParams [] ps 1 tag (fun e1 => kBindMotsM e1 ps mem mem.length 1 tag (fun e2 => kBindMinors e2 blk (kAllCtors mem) tag k))

-- T.rec 的型別：… → ∀ (t : T 參數), motive_T t
def kRecType (ps : List String) (mem : List KI) (blk : List String) (i : KI) : KE :=
  kRecPrefix ps mem blk 7 (fun e => kPi "t" (kIApp e ps i.iname) (kApp (kVar ("t" :: e) ("m:" ++ i.iname)) (kBVar 0)))

partial def kMinorVars (env : List String) (cs : List (KI × KC)) : List KE :=
  match cs with
  | [] => []
  | (_, c) :: r => kVar env ("c:" ++ c.cn) :: kMinorVars env r

partial def kIHApps (env : List String) (pre : List KE) (rs : List (Nat × String)) : List KE :=
  match rs with
  | [] => []
  | (fi, rn) :: r => kApps (kConstU (rn ++ ".rec")) (pre ++ [kVar env ("f:" ++ toString fi)]) :: kIHApps env pre r

-- 規則的右邊：λ 參數 motive minor 欄位, minor_c 欄位 (R.rec 參數 motive minor f_i)…
def kRuleRhs (ps : List String) (mem : List KI) (blk : List String) (c : KC) : KE :=
  kRecPrefix ps mem blk 6 (fun e => kPiFieldsN c.cfs e c.cty 0 6 (fun e2 =>
    (let pre := kPVars e2 ps ++ mem.map (fun m => kVar e2 ("m:" ++ m.iname)) ++ kMinorVars e2 (kAllCtors mem);
     kApps (kVar e2 ("c:" ++ c.cn)) (kFVars e2 c.cty.length 0 ++ kIHApps e2 pre (kRecFields blk c.cty 0)))))

def kNames (xs : List String) : OV := kListOV (xs.map (fun x => (olName x).nv))

def kCVal (nm : String) (lps : List String) (ty : KE) : OV :=
  OV.ctor 0 (olList [(olName nm).nv, kNames lps, ty.kv]) ByteArray.empty

-- inductInfo（tag 5）：ConstantVal、numParams、numIndices、all、ctors、numNested；isRec、isUnsafe、isReflexive
def kIndInfo (blk : List String) (i : KI) (isRec : Bool) : OV :=
  OV.ctor 5 (olList [OV.ctor 0 (olList [kCVal i.iname [] (kIndType i.ips), OV.sc i.ips.length, OV.sc 0, kNames blk,
      kNames (i.ics.map (fun c => c.cn)), OV.sc 0]) (olBytes [if isRec then 1 else 0, 0, 0])]) ByteArray.empty

-- ctorInfo（tag 6）：ConstantVal、induct、cidx、numParams、numFields；isUnsafe
def kCtorInfo (i : KI) (c : KC) (cidx : Nat) : OV :=
  OV.ctor 6 (olList [OV.ctor 0 (olList [kCVal c.cn [] (kCtorType i c), (olName i.iname).nv, OV.sc cidx, OV.sc i.ips.length,
      OV.sc c.cty.length]) (olBytes [0])]) ByteArray.empty

-- recInfo（tag 7）：ConstantVal、all、numParams、numIndices、numMotives、numMinors、rules；k、isUnsafe
def kRecInfo (ps : List String) (mem : List KI) (blk : List String) (i : KI) : OV :=
  OV.ctor 7 (olList [OV.ctor 0 (olList [kCVal (i.iname ++ ".rec") ["u"] (kRecType ps mem blk i), kNames blk, OV.sc ps.length, OV.sc 0,
      OV.sc mem.length, OV.sc (kAllCtors mem).length,
      kListOV (i.ics.map (fun c => OV.ctor 0 (olList [(olName c.cn).nv, OV.sc c.cty.length, (kRuleRhs ps mem blk c).kv]) ByteArray.empty))])
    (olBytes [0, 0])]) ByteArray.empty

-- v3.4 casesOn（真 Lean 的 match 要用）：
--   I.casesOn.{u} : ∀ {參數} {motive : I 參數 → Sort u} (t : I 參數), (∀ 欄位, motive (c 參數 欄位))… → motive t
--   := λ 參數 motive t minor…, I.rec 參數 (motive 或 fun _ => PUnit) (λ 欄位 ih…, minor 欄位 或 PUnit.unit)… t
def kCaseMinorTy (env : List String) (i : KI) (c : KC) : KE :=
  kPiFieldsN c.cfs env c.cty 0 7 (fun e => kApp (kVar e ("m:" ++ i.iname)) (kApps (kConst c.cn) (kPVars e i.ips ++ kFVars e c.cty.length 0)))

partial def kCaseMinors (env : List String) (i : KI) (cs : List KC) (tag : Nat) (k : List String → KE) : KE :=
  match cs with
  | [] => k env
  | c :: r => kBindI tag (kShort c.cn) (kCaseMinorTy env i c) (kCaseMinors (("c:" ++ c.cn) :: env) i r tag k) 0

def kCasesType (i : KI) : KE :=
  kPiParams [] i.ips 1 7 (fun e1 => kBindI 7 "motive" (kMotiveTy e1 i.ips i.iname)
    (kPi "t" (kIApp (("m:" ++ i.iname) :: e1) i.ips i.iname)
      (kCaseMinors ("t" :: ("m:" ++ i.iname) :: e1) i i.ics 7 (fun e => kApp (kVar e ("m:" ++ i.iname)) (kVar e "t")))) 1)

-- λ 欄位，(λ ih…)，body
partial def kLamIHs (env : List String) (i : KI) (rs : List (Nat × String)) (k : List String → KE) : KE :=
  match rs with
  | [] => k env
  | (fi, rn) :: r => kLam "ih" (if strEq rn i.iname then kApp (kVar env ("m:" ++ rn)) (kVar env ("f:" ++ toString fi)) else kConstU "PUnit")
      (kLamIHs ("#" :: env) i r k)

def kCaseArg (env : List String) (blk : List String) (i : KI) (j : KI) (c : KC) : KE :=
  kPiFieldsN c.cfs env c.cty 0 6 (fun e => kLamIHs e i (kRecFields blk c.cty 0) (fun e2 =>
    if strEq j.iname i.iname then kApps (kVar e2 ("c:" ++ c.cn)) (kFVars e2 c.cty.length 0) else kConstU "PUnit.unit"))

def kCasesVal (mem : List KI) (blk : List String) (i : KI) : KE :=
  kPiParams [] i.ips 1 6 (fun e1 => kBindI 6 "motive" (kMotiveTy e1 i.ips i.iname)
    (kLam "t" (kIApp (("m:" ++ i.iname) :: e1) i.ips i.iname)
      (kCaseMinors ("t" :: ("m:" ++ i.iname) :: e1) i i.ics 6 (fun e =>
        kApps (kConstU (i.iname ++ ".rec"))
          (kPVars e i.ips
           ++ mem.map (fun m => if strEq m.iname i.iname then kVar e ("m:" ++ i.iname) else kLam "t" (kIApp e i.ips m.iname) (kConstU "PUnit"))
           ++ (kAllCtors mem).map (fun jc => (match jc with | (j, c) => kCaseArg e blk i j c))
           ++ [kVar e "t"])))) 1)

-- defnInfo（tag 1）：ConstantVal、value、hints（abbrev）、all；safety（safe = 1）
def kCasesInfo (mem : List KI) (blk : List String) (i : KI) : OV :=
  (let nm := i.iname ++ ".casesOn";
   OV.ctor 1 (olList [OV.ctor 0 (olList [kCVal nm ["u"] (kCasesType i), (kCasesVal mem blk i).kv, OV.sc 1, kNames [nm]]) (olBytes [1])]) ByteArray.empty)

-- v3.4 structure 的投影函式：S.f : ∀ {參數}, S 參數 → 欄位型別 := λ {參數} (self : S 參數), self.i（Expr.proj，tag 11）
def kProj (sn : String) (i : Nat) (e : KE) : KE :=
  (let dep := kDep e.kd + 1;
   let d := kPack (olMix dep (olMix (olName sn).nh (olMix i.toUInt64 (kH32 e.kd)))) (kRng e.kd) dep (kFlg e.kd);
   KE.mk (OV.ctor 11 (olList [(olName sn).nv, OV.sc i, e.kv]) (kSc d)) d)

-- class 的投影：參數只在出現於欄位型別時是隱式（Lean 的 inferImplicit；[self] 不算）
mutual
partial def kTyUses (t : Ty) (g : String) : Bool :=
  match t with
  | Ty.gen h => strEq h g
  | Ty.con _ as => kTyLUses as g
  | Ty.fn a b => kTyUses a g || kTyUses b g
  | _ => false

partial def kTyLUses (as : TyL) (g : String) : Bool :=
  match as with
  | TyL.nil => false
  | TyL.cons h r => kTyUses h g || kTyLUses r g
end

partial def kPiParamsBs (env : List String) (ps : List String) (t : Ty) (tag : Nat) (k : List String → KE) : KE :=
  match ps with
  | [] => k env
  | p :: r => kBindI tag p kType (kPiParamsBs (("p:" ++ p) :: env) r t tag k) (if kTyUses t p then 1 else 0)

partial def kProjFns (i : KI) (fs : List String) (ts : List Ty) (j : Nat) : List (String × OV) :=
  match fs with
  | [] => []
  | f :: fr => (match ts with
    | [] => []
    | t :: tr =>
      (let nm := i.iname ++ "." ++ f;
       let sbi := if i.icl then 3 else 0;
       let tyK := (fun e => kBindI 7 "self" (kIApp e i.ips i.iname) (kTyT ("self" :: e) t) sbi);
       let ty := if i.icl then kPiParamsBs [] i.ips t 7 tyK else kPiParams [] i.ips 1 7 tyK;
       let v := kPiParams [] i.ips (if i.icl then 0 else 1) 6 (fun e => kBindI 6 "self" (kIApp e i.ips i.iname) (kProj i.iname j (kBVar 0)) sbi);
       (nm, OV.ctor 1 (olList [OV.ctor 0 (olList [kCVal nm [] ty, v.kv, OV.sc 1, kNames [nm]]) (olBytes [1])]) ByteArray.empty)
         :: kProjFns i fr tr (j + 1)))

-- S.mk._flat_ctor（結構實例 { x := … } 的展開會用到）：型別同建構子，值 λ 參數 欄位, S.mk 參數 欄位
def kFlatCtor (i : KI) (c : KC) : (String × OV) :=
  (let nm := c.cn ++ "._flat_ctor";
   let v := kPiParams [] i.ips 0 6 (fun e => kPiFieldsN c.cfs e c.cty 0 6 (fun e2 => kApps (kConst c.cn) (kPVars e2 i.ips ++ kFVars e2 c.cty.length 0)));
   (nm, OV.ctor 1 (olList [OV.ctor 0 (olList [kCVal nm [] (kCtorType i c), v.kv, OV.sc 1, kNames [nm]]) (olBytes [1])]) ByteArray.empty))

def kStructProjs (i : KI) : List (String × OV) :=
  if i.ist then (match i.ics with
    | [c] => kFlatCtor i c :: kProjFns i i.ifs c.cty 0
    | _ => [])
  else []

partial def kIdxCtors (i : KI) (cs : List KC) (n : Nat) : List (String × OV) :=
  match cs with
  | [] => []
  | c :: r => (c.cn, kCtorInfo i c n) :: kIdxCtors i r (n + 1)

-- ============ v3.4 below／brecOn（真 Lean 的結構遞迴要用；只做單一型別的遞迴區塊）============
-- Level：KL = (Level 物件, Level.data)；max = tag 2、succ = tag 1
structure KL where
  lv : OV
  ld : UInt64
  deriving Inhabited

def kLDep (d : UInt64) : UInt64 := d >>> 40

def kLFlags (d : UInt64) : UInt64 := d &&& ((3 : UInt64) <<< 32)

def kLMax (a b : KL) : KL :=
  (let d := kH32 (olMix 2251 (olMix (kH32 a.ld) (kH32 b.ld))) ||| kLFlags (a.ld ||| b.ld) ||| ((kMax (kLDep a.ld) (kLDep b.ld) + 1) <<< 40);
   KL.mk (OV.ctor 2 (olList [a.lv, b.lv]) (kSc d)) d)

def kLSucc (a : KL) : KL :=
  (let d := kH32 (olMix 2243 (kH32 a.ld)) ||| kLFlags a.ld ||| ((kLDep a.ld + 1) <<< 40);
   KL.mk (OV.ctor 1 (olList [a.lv]) (kSc d)) d)

def kLU : KL := KL.mk kLvlU kLvlUD

def kL1 : KL := KL.mk kLvl1 kLvl1D

def kLM : KL := kLMax kL1 kLU

-- const n.{ls}
def kConstLs (nm : String) (ls : List KL) : KE :=
  (let n := olName nm;
   let fl := if ls.any (fun l => ((l.ld >>> 33) &&& 1) == 1) then ((1 : UInt64) <<< 43) else 0;
   let d := kPack (olMix 5 (olMix n.nh (ls.foldl (fun h l => olMix h (kH32 l.ld)) 7))) 0 0 fl;
   KE.mk (OV.ctor 4 (olList [n.nv, kListOV (ls.map (fun l => l.lv))]) (kSc d)) d)

def kSortK (l : KL) : KE := kSortL l.lv l.ld

-- λ (ih : 型別)… ；env 裡命名為 "ih:欄位編號"
partial def kLamIHsT (env : List String) (rs : List (Nat × String)) (tyf : List String → Nat → KE) (k : List String → KE) : KE :=
  match rs with
  | [] => k env
  | (fi, _) :: r => kLam "ih" (tyf env fi) (kLamIHsT (("ih:" ++ toString fi) :: env) r tyf k)

def kPProd (a b : KL) (x y : KE) : KE := kApps (kConstLs "PProd" [a, b]) [x, y]

partial def kFoldPProd (xs : List KE) : KE :=
  match xs with
  | [] => kConstLs "PUnit" [kLM]
  | [x] => x
  | x :: r => kPProd kLM kLM x (kFoldPProd r)

partial def kFoldPMk (ts : List KE) (vs : List KE) : KE :=
  match ts with
  | [] => kConstLs "PUnit.unit" [kLM]
  | [_] => (match vs with
    | v :: _ => v
    | [] => kConstLs "PUnit.unit" [kLM])
  | t :: tr => (match vs with
    | v :: vr => kApps (kConstLs "PProd.mk" [kLM, kLM]) [t, kFoldPProd tr, v, kFoldPMk tr vr]
    | [] => kConstLs "PUnit.unit" [kLM])

def kFst (r : Nat × String) : Nat :=
  match r with
  | (a, _) => a

def kSnd (r : Nat × String) : String :=
  match r with
  | (_, b) => b

-- 遞迴欄位 fi 的型別名稱
partial def kRecTy (rs : List (Nat × String)) (fi : Nat) : String :=
  match rs with
  | [] => ""
  | (a, b) :: r => if a == fi then b else kRecTy r fi

def kMotN (env : List String) (n : String) : KE := kVar env ("m:" ++ n)

def kFV (env : List String) (fi : Nat) : KE := kVar env ("f:" ++ toString fi)

def kIHV (env : List String) (fi : Nat) : KE := kVar env ("ih:" ++ toString fi)

-- v3.5 mutual 區塊：每個成員各一個 motive 與 F_1…
def kBelowPre (mem : List KI) (i : KI) (tag : Nat) (k : List String → KE) : KE :=
  kPiParams [] i.ips 1 tag (fun e1 => kBindMotsM e1 i.ips mem mem.length 1 tag k)

def kMotsV (env : List String) (mem : List KI) : List KE := mem.map (fun j => kMotN env j.iname)

def kBelowApp (env : List String) (mem : List KI) (j : KI) (t : KE) : KE :=
  kApps (kConstLs (j.iname ++ ".below") [kLU]) (kPVars env j.ips ++ kMotsV env mem ++ [t])

def kBelowType (mem : List KI) (i : KI) : KE :=
  kBelowPre mem i 7 (fun e => kPi "t" (kIApp e i.ips i.iname) (kSortK kLM))

def kBelowMinor (env : List String) (blk : List String) (c : KC) : KE :=
  kPiFieldsN c.cfs env c.cty 0 6 (fun e2 =>
    (let rs := kRecFields blk c.cty 0;
     kLamIHsT e2 rs (fun _e _f => kSortK kLM) (fun e3 =>
       kFoldPProd (rs.map (fun r => kPProd kLU kLM (kApp (kMotN e3 (kSnd r)) (kFV e3 (kFst r))) (kIHV e3 (kFst r)))))))

def kBelowVal (mem : List KI) (i : KI) : KE :=
  (let blk := mem.map (fun j => j.iname);
   kBelowPre mem i 6 (fun e => kLam "t" (kIApp e i.ips i.iname)
    (kApps (kConstLs (i.iname ++ ".rec") [kLSucc kLM])
      (kPVars ("t" :: e) i.ips ++ mem.map (fun j => kLam "t" (kIApp ("t" :: e) j.ips j.iname) (kSortK kLM))
       ++ (kMemCtors mem).map (fun c => kBelowMinor ("t" :: e) blk c)
       ++ [kBVar 0]))))

-- F_j : ∀ (t : I_j 參數), I_j.below 參數 motives t → motive_j t
def kFTy (env : List String) (mem : List KI) (j : KI) : KE :=
  kPi "t" (kIApp env j.ips j.iname) (kPi "f" (kBelowApp ("t" :: env) mem j (kBVar 0)) (kApp (kMotN ("#" :: "t" :: env) j.iname) (kBVar 1)))

partial def kBindFs (env : List String) (mem : List KI) (ms : List KI) (k1 tag : Nat) (k : List String → KE) : KE :=
  match ms with
  | [] => k env
  | j :: r => kBindI tag ("F_" ++ toString k1) (kFTy env mem j) (kBindFs (("F:" ++ j.iname) :: env) mem r (k1 + 1) tag k) 0

def kFsV (env : List String) (mem : List KI) : List KE := mem.map (fun j => kVar env ("F:" ++ j.iname))

def kPairTy (env : List String) (mem : List KI) (n : String) (t : KE) : KE :=
  kPProd kLU kLM (kApp (kMotN env n) t) (kBelowApp env mem (kFindI mem n) t)

def kGoType (mem : List KI) (i : KI) : KE :=
  kBelowPre mem i 7 (fun e => kPi "t" (kIApp e i.ips i.iname) (kBindFs ("t" :: e) mem mem 1 7 (fun e2 =>
    kPairTy e2 mem i.iname (kVar e2 "t"))))

def kGoMinor (env : List String) (mem : List KI) (blk : List String) (j : KI) (c : KC) : KE :=
  kPiFieldsN c.cfs env c.cty 0 6 (fun e2 =>
    (let rs := kRecFields blk c.cty 0;
     kLamIHsT e2 rs (fun e fi => kPairTy e mem (kRecTy rs fi) (kFV e fi)) (fun e3 =>
       (let cv := kApps (kConst c.cn) (kPVars e3 j.ips ++ kFVars e3 c.cty.length 0);
        let ts := rs.map (fun r => kPairTy e3 mem (kSnd r) (kFV e3 (kFst r)));
        let b := kFoldPMk ts (rs.map (fun r => kIHV e3 (kFst r)));
        kApps (kConstLs "PProd.mk" [kLU, kLM]) [kApp (kMotN e3 j.iname) cv, kFoldPProd ts, kApps (kVar e3 ("F:" ++ j.iname)) [cv, b], b]))))

def kGoVal (mem : List KI) (i : KI) : KE :=
  (let blk := mem.map (fun j => j.iname);
   kBelowPre mem i 6 (fun e => kLam "t" (kIApp e i.ips i.iname) (kBindFs ("t" :: e) mem mem 1 6 (fun e2 =>
     kApps (kConstLs (i.iname ++ ".rec") [kLM])
       (kPVars e2 i.ips ++ mem.map (fun j => kLam "t" (kIApp e2 j.ips j.iname) (kPairTy ("t" :: e2) mem j.iname (kBVar 0)))
        ++ (kAllCtors mem).map (fun jc => (match jc with | (j, c) => kGoMinor e2 mem blk j c)) ++ [kVar e2 "t"])))))

def kBrecType (mem : List KI) (i : KI) : KE :=
  kBelowPre mem i 7 (fun e => kPi "t" (kIApp e i.ips i.iname) (kBindFs ("t" :: e) mem mem 1 7 (fun e2 =>
    kApp (kMotN e2 i.iname) (kVar e2 "t"))))

def kBrecVal (mem : List KI) (i : KI) : KE :=
  kBelowPre mem i 6 (fun e => kLam "t" (kIApp e i.ips i.iname) (kBindFs ("t" :: e) mem mem 1 6 (fun e2 =>
    kProj "PProd" 0 (kApps (kConstLs (i.iname ++ ".brecOn.go") [kLU]) (kPVars e2 i.ips ++ kMotsV e2 mem ++ [kVar e2 "t"] ++ kFsV e2 mem)))))

def kAbbrevDef (nm : String) (ty v : KE) : (String × OV) :=
  (nm, OV.ctor 1 (olList [OV.ctor 0 (olList [kCVal nm ["u"] ty, v.kv, OV.sc 1, kNames [nm]]) (olBytes [1])]) ByteArray.empty)

partial def kBrecGo (mem : List KI) (is : List KI) : List (String × OV) :=
  match is with
  | [] => []
  | i :: r => [kAbbrevDef (i.iname ++ ".below") (kBelowType mem i) (kBelowVal mem i),
       kAbbrevDef (i.iname ++ ".brecOn.go") (kGoType mem i) (kGoVal mem i),
       kAbbrevDef (i.iname ++ ".brecOn") (kBrecType mem i) (kBrecVal mem i)] ++ kBrecGo mem r

-- 遞迴的區塊才有（v3.5 含 mutual 區塊）
def kBrecConsts (mem : List KI) (isRec : Bool) : List (String × OV) :=
  if isRec then kBrecGo mem mem else []

-- 一個區塊的全部常數（名稱, ConstantInfo）
def kHeadPs (mem : List KI) : List String :=
  match mem with
  | i :: _ => i.ips
  | [] => []

def kBlockRec (blk : List String) (mem : List KI) : Bool :=
  (kMemCtors mem).any (fun c => !((kRecFields blk c.cty 0).isEmpty))

partial def kBlockGo (ps : List String) (mem : List KI) (blk : List String) (isRec : Bool) (is : List KI) : List (String × OV) :=
  match is with
  | [] => []
  | i :: r => ((i.iname, kIndInfo blk i isRec) :: kIdxCtors i i.ics 0) ++ ((i.iname ++ ".rec", kRecInfo ps mem blk i)
      :: (i.iname ++ ".casesOn", kCasesInfo mem blk i) :: (kStructProjs i ++ kBlockGo ps mem blk isRec r))

def kBlockConsts (mem : List KI) : List (String × OV) :=
  (let blk := mem.map (fun i => i.iname);
   kBlockGo (kHeadPs mem) mem blk (kBlockRec blk mem) mem ++ kBrecConsts mem (kBlockRec blk mem))

-- 依相依關係處理區塊：每一輪找外部相依都已決定的區塊；可寫出的加進 ok，不行的（含相依不行的）加進 bad
partial def kBlockOf (is : List KI) (n : String) : List String :=
  (let rn := kReach is [n] [];
   (is.filter (fun j => kIn rn j.iname && kIn (kReach is [j.iname] []) n)).map (fun j => j.iname))

structure KDS where
  ok : List String
  bad : List String
  out : List (String × OV)
  prog : Bool
  deriving Inhabited

partial def kExtBad (is : List KI) (bad : List String) (ext : List String) : Bool :=
  match ext with
  | [] => false
  | u :: r => kIn bad u || strEq (kFindI is u).iname "" || kExtBad is bad r

partial def kPass (is : List KI) (pend : List KI) (s : KDS) : KDS :=
  match pend with
  | [] => s
  | i :: r =>
    if kIn s.ok i.iname || kIn s.bad i.iname then kPass is r s
    else (let blk := kBlockOf is i.iname;
      let mem := blk.map (fun n => kFindI is n);
      let ext := (kIUsers (kMemCtors mem) []).filter (fun u => !(kIn blk u));
      if kExtBad is s.bad ext then kPass is r (KDS.mk s.ok (blk ++ s.bad) s.out true)
      else if kAllIn ext s.ok then
        (if kBlkOk blk s.ok i.ips mem then kPass is r (KDS.mk (blk ++ s.ok) s.bad (s.out ++ kBlockConsts mem) true)
         else kPass is r (KDS.mk s.ok (blk ++ s.bad) s.out true))
      else kPass is r s)

partial def kLoop (is : List KI) (s : KDS) : KDS :=
  (let s2 := kPass is is (KDS.mk s.ok s.bad s.out false);
   if s2.prog then kLoop is s2 else s2)

-- 程式裡可寫出的使用者型別的全部常數，以及這些型別的名稱
def kIndRes (ds : DL) : KDS := kLoop (kIndsOf ds false) (KDS.mk [] [] [] false)

-- ============ v3.4 編譯器快取（真 Lean 編譯用到這些型別的程式時要查）============
-- 真 Lean 在定義型別的模組就把這些算好存進 .olean（compileDecls → compileInductives）；
-- 匯入的型別若沒有就會說「was not compiled」。這裡照 Lean 的規則算出同樣的值：
--   trivialStructureInfoExt／impureTrivialStructureInfoExt：非遞迴、單一建構子、恰好一個欄位 → some {ctor, numParams, 0}
--   monoTypeExt：型別 := lcErased；建構子 := ∀ {參數 : lcErased}, 欄位的 mono 型別… → 結果
--   impureTypeExt：全部建構子都沒有欄位 → tagged／UInt8／UInt16；都有欄位 → obj；混合 → tobj
--   ctorLayoutExt：欄位依 IR 型別分成物件（依序編號）、usize、純量（依 8、4、2、1 位元組排位移）
def kTrivF (is : List KI) (i : KI) : Option Ty :=
  match i.ics with
  | [c] => (match c.cty with
    | [t] => if kIn (kReach is (kTyUsers t []) []) i.iname then none else some t
    | _ => none)
  | _ => none

partial def kSubLook (ps : List String) (as : List Ty) (g : String) : Ty :=
  match ps with
  | [] => Ty.gen g
  | p :: pr => (match as with
    | [] => Ty.gen g
    | a :: ar => if strEq p g then a else kSubLook pr ar g)

mutual
partial def kSubstT (ps : List String) (as : List Ty) (t : Ty) : Ty :=
  match t with
  | Ty.gen g => kSubLook ps as g
  | Ty.con n xs => Ty.con n (kSubstL ps as xs)
  | Ty.fn a b => Ty.fn (kSubstT ps as a) (kSubstT ps as b)
  | _ => t

partial def kSubstL (ps : List String) (as : List Ty) (xs : TyL) : TyL :=
  match xs with
  | TyL.nil => TyL.nil
  | TyL.cons h r => TyL.cons (kSubstT ps as h) (kSubstL ps as r)
end

-- 使用者的 trivial 結構：欄位型別（代入實際參數後）
def kTrivSub (is : List KI) (n : String) (as : TyL) : Option Ty :=
  if kInitLv n != 99 then none
  else (let i := kFindI is n;
    match kTrivF is i with
    | some t => some (kSubstT i.ips (kTyList as) t)
    | none => none)

def kLcAny : KE := kConst "lcAny"

mutual
partial def kMono (is : List KI) (t : Ty) : KE :=
  match t with
  | Ty.gen _ => kLcAny
  | Ty.fn a b => kPi "a" (kMono is a) (kMono is b)
  | Ty.con n as =>
    if strEq n "Char" then kConst "UInt32" else if strEq n "Unit" then kConst "PUnit"
    else (match kTrivSub is n as with
      | some ft => kMono is ft
      | none => kApps (kConst n) (kMonoL is as))
  | _ => kLcAny

partial def kMonoL (is : List KI) (as : TyL) : List KE :=
  match as with
  | TyL.nil => []
  | TyL.cons h r => kMono is h :: kMonoL is r
end

partial def kAnyTy (is : List KI) (t : Ty) : Bool :=
  match t with
  | Ty.gen _ => true
  | Ty.fn _ b => kAnyTy is b
  | Ty.con n as => (match kTrivSub is n as with
    | some ft => kAnyTy is ft
    | none => false)
  | _ => true

-- 型別本身的 IR 型別
def kImpDecl (i : KI) : String :=
  (let n := i.ics.length;
   let ns := (i.ics.filter (fun c => c.cty.isEmpty)).length;
   if ns == n then (if n == 1 then "tagged" else if n < 256 then "UInt8" else if n < 65536 then "UInt16" else "UInt32")
   else if ns == 0 then "obj" else "tobj")

-- 欄位的 IR 型別：obj、tobj、tagged、UInt8、UInt16、UInt32、UInt64、Float、USize
partial def kImpF (is : List KI) (t : Ty) : String :=
  match t with
  | Ty.gen _ => "tobj"
  | Ty.fn _ b => if kAnyTy is b then "tobj" else "obj"
  | Ty.con n as =>
    if strEq n "Char" || strEq n "UInt32" then "UInt32" else if strEq n "Bool" || strEq n "UInt8" then "UInt8"
    else if strEq n "UInt16" then "UInt16" else if strEq n "UInt64" then "UInt64" else if strEq n "Float" then "Float"
    else if strEq n "USize" then "USize" else if strEq n "Unit" then "tagged"
    else if strEq n "Nat" || strEq n "Int" || strEq n "List" || strEq n "Option" then "tobj"
    else if kInitLv n != 99 then "obj"
    else (match kTrivSub is n as with
      | some ft => kImpF is ft
      | none => kImpDecl (kFindI is n))
  | _ => "tobj"

def kScSz (k : String) : Nat :=
  if strEq k "UInt8" then 1 else if strEq k "UInt16" then 2 else if strEq k "UInt32" then 4
  else if strEq k "UInt64" || strEq k "Float" then 8 else 0

def kIsObjK (k : String) : Bool := strEq k "obj" || strEq k "tobj" || strEq k "tagged"

-- 純量欄位依大小 sz 排位移：offs 的 key 是欄位編號
structure KSO where
  offs : List (Nat × Nat)
  next : Nat
  deriving Inhabited

partial def kScOff (ks : List String) (sz : Nat) (i : Nat) (s : KSO) : KSO :=
  match ks with
  | [] => s
  | k :: r => if kScSz k == sz then kScOff r sz (i + 1) (KSO.mk ((i, s.next) :: s.offs) (s.next + sz)) else kScOff r sz (i + 1) s

partial def kLookN (xs : List (Nat × Nat)) (i : Nat) : Nat :=
  match xs with
  | [] => 0
  | (a, b) :: r => if a == i then b else kLookN r i

-- 每個欄位的 CtorFieldInfo：object i t = ctor 1、usize i = ctor 2、scalar sz off t = ctor 3
partial def kFieldInfos (ks : List String) (i oi ui : Nat) (offs : List (Nat × Nat)) : List OV :=
  match ks with
  | [] => []
  | k :: r =>
    if kIsObjK k then OV.ctor 1 (olList [OV.sc oi, (kConst k).kv]) ByteArray.empty :: kFieldInfos r (i + 1) (oi + 1) ui offs
    else if strEq k "USize" then OV.ctor 2 (olList [OV.sc ui]) ByteArray.empty :: kFieldInfos r (i + 1) oi (ui + 1) offs
    else OV.ctor 3 (olList [OV.sc (kScSz k), OV.sc (kLookN offs i), (kConst k).kv]) ByteArray.empty :: kFieldInfos r (i + 1) oi ui offs

def kLayout (is : List KI) (c : KC) (cidx : Nat) : OV :=
  (let ks := c.cty.map (kImpF is);
   let nObj := (ks.filter kIsObjK).length;
   let nUs := (ks.filter (fun k => strEq k "USize")).length;
   let r1 := kScOff ks 1 0 (kScOff ks 2 0 (kScOff ks 4 0 (kScOff ks 8 0 (KSO.mk [] 0))));
   OV.ctor 0 (olList [OV.ctor 0 (olList [(olName c.cn).nv, OV.sc cidx, OV.sc nObj, OV.sc nUs, OV.sc r1.next]) ByteArray.empty,
     OV.arr (olList (kFieldInfos ks 0 0 nObj r1.offs))]) ByteArray.empty)

-- 建構子的 mono 型別：∀ {參數 : lcErased}, 欄位… → 結果
partial def kMonoFields (is : List KI) (ts : List Ty) (res : KE) : KE :=
  match ts with
  | [] => res
  | t :: r => kPi "a" (kMono is t) (kMonoFields is r res)

partial def kMonoParams (ps : List String) (body : KE) : KE :=
  match ps with
  | [] => body
  | p :: r => kBindI 7 p (kConst "lcErased") (kMonoParams r body) 1

def kCtorMono (is : List KI) (i : KI) (c : KC) : KE :=
  (let res := (match kTrivF is i with
     | some ft => kMono is ft
     | none => kApps (kConst i.iname) (i.ips.map (fun _ => kLcAny)));
   kMonoParams i.ips (kMonoFields is c.cty res))

def kPairOV (n : String) (v : OV) : OV := OV.ctor 0 (olList [(olName n).nv, v]) ByteArray.empty

def kHeadCn (cs : List KC) : String :=
  match cs with
  | c :: _ => c.cn
  | [] => ""

def kTrivOV (is : List KI) (i : KI) : OV :=
  match kTrivF is i with
  | some _ => OV.ctor 1 (olList [OV.ctor 0 (olList [(olName (kHeadCn i.ics)).nv, OV.sc i.ips.length, OV.sc 0]) ByteArray.empty]) ByteArray.empty
  | none => OV.sc 0

partial def kIdxLayouts (is : List KI) (cs : List KC) (n : Nat) : List (String × OV) :=
  match cs with
  | [] => []
  | c :: r => (c.cn, kLayout is c n) :: kIdxLayouts is r (n + 1)

-- 依 Name.quickLt（先比雜湊再比名稱）排序
structure KEn where
  eh : Nat
  en : String
  ev : OV
  deriving Inhabited

def kKeyLe (a b : KEn) : Bool := a.eh < b.eh || (natEq a.eh b.eh && !(b.en < a.en))

partial def kMergeE (xs ys : List KEn) : List KEn :=
  match xs with
  | [] => ys
  | x :: xr => (match ys with
    | [] => xs
    | y :: yr => if kKeyLe x y then x :: kMergeE xr ys else y :: kMergeE xs yr)

partial def kSortE (xs : List KEn) : List KEn :=
  (let n := xs.length;
   if n < 2 then xs else kMergeE (kSortE (xs.take (n / 2))) (kSortE (xs.drop (n / 2))))

partial def kToEn (es : List (String × OV)) : List KEn :=
  match es with
  | [] => []
  | (n, v) :: r => KEn.mk (olName n).nh.toNat n v :: kToEn r

def kSortedPairs (es : List (String × OV)) : List OV :=
  (kSortE (kToEn es)).map (fun e => kPairOV e.en e.ev)

def kSortedNames (ns : List String) : List OV :=
  (kSortE (kToEn (ns.map (fun n => (n, OV.sc 0))))).map (fun e => (olName e.en).nv)

partial def kConcatP (xss : List (List (String × OV))) : List (String × OV) :=
  match xss with
  | [] => []
  | xs :: r => xs ++ kConcatP r

-- structureExt 的 StructureInfo {structName, fieldNames, fieldInfo（依名稱 quickLt 排序）, parentInfo}
-- StructureFieldInfo {fieldName, projFn, subobject?, autoParam?; binderInfo}；projectionFnInfoExt {ctorName, numParams, i; fromClass}
def kSFieldOV (sn f : String) : OV :=
  OV.ctor 0 (olList [(olName f).nv, (olName (sn ++ "." ++ f)).nv, OV.sc 0, OV.sc 0]) (olBytes [0])

def kStructOV (i : KI) : OV :=
  OV.ctor 0 (olList [(olName i.iname).nv, OV.arr (olList (i.ifs.map (fun f => (olName f).nv))),
    OV.arr (olList ((kSortE (kToEn (i.ifs.map (fun f => (f, kSFieldOV i.iname f))))).map (fun e => e.ev))), OV.arr (olList [])]) ByteArray.empty

partial def kProjInfos (i : KI) (fs : List String) (j : Nat) : List (String × OV) :=
  match fs with
  | [] => []
  | f :: r => (i.iname ++ "." ++ f, OV.ctor 0 (olList [(olName (kHeadCn i.ics)).nv, OV.sc i.ips.length, OV.sc j]) (olBytes [if i.icl then 1 else 0]))
      :: kProjInfos i r (j + 1)

-- ============ v3.4 匯出參數／回傳是使用者型別的函式 ============
-- lean0 的 IR 裡建構子的欄位一律是物件（Bool 是 box 0/1、Char 是 Nat），零欄位的建構子是 box(cidx)。
-- 真 Lean 的表示法只在下列情形相同（kAbiSafe）：型別的 IR 型別是 obj／tobj／tagged（不是 UInt8 的列舉）、
-- 不是 trivial 結構（真 Lean 會拆掉外殼），且每個欄位都是物件欄位：型別參數、Nat、String、List／Option／Array
-- （裡面的值是 box 過的，Bool、Char 也可以）、或同樣 ABI 安全的使用者型別。Bool、Char、UInt*、Unit、函式欄位不行。
-- 列舉（每個建構子都沒有欄位）：真 Lean 直接傳 UInt8，但簽名寫 tobj 時呼叫端會 box 成 box(cidx)，與 lean0 相同；
-- 放在 List 等容器裡也是 box(cidx)。只有直接當作建構子的欄位時（真 Lean 存成純量）不行。
def kIsEnumT (is : List KI) (ok : List String) (n : String) : Bool :=
  kIn ok n && (kFindI is n).ics.all (fun c => c.cty.isEmpty)

mutual
partial def kAbiSafe (is : List KI) (ok : List String) (path : List String) (n : String) : Bool :=
  if kIn path n then true
  else kIn ok n && (let i := kFindI is n;
    let k := kImpDecl i;
    (match kTrivF is i with
     | some _ => false
     | none => true)
    && (strEq k "obj" || strEq k "tobj" || strEq k "tagged")
    && i.ics.all (fun c => c.cty.all (fun t => kFieldAbi is ok (n :: path) t)))

partial def kFieldAbi (is : List KI) (ok : List String) (path : List String) (t : Ty) : Bool :=
  match t with
  | Ty.gen _ => true
  | Ty.con n as =>
    if strEq n "Nat" || strEq n "String" then kTyLLen as == 0
    else if strEq n "List" || strEq n "Option" || strEq n "Array" then kTyLLen as == 1 && kArgAbi is ok path (kTyArg as)
    else kInitLv n == 99 && kAbiSafe is ok path n && (kTyList as).all (kArgAbi is ok path)
  | _ => false

partial def kArgAbi (is : List KI) (ok : List String) (path : List String) (t : Ty) : Bool :=
  match t with
  | Ty.gen _ => true
  | Ty.con n as =>
    if strEq n "Nat" || strEq n "String" || strEq n "Bool" || strEq n "Char" then kTyLLen as == 0
    else if strEq n "List" || strEq n "Option" || strEq n "Array" then kTyLLen as == 1 && kArgAbi is ok path (kTyArg as)
    else kInitLv n == 99 && (kIsEnumT is ok n || kAbiSafe is ok path n) && (kTyList as).all (kArgAbi is ok path)
  | _ => false
end

partial def kNoGen (t : Ty) : Bool :=
  match t with
  | Ty.gen _ => false
  | Ty.con _ as => (kTyList as).all kNoGen
  | Ty.fn a b => kNoGen a && kNoGen b
  | _ => false

-- v3.5 匯出函式的參數／回傳型別：原本可匯出的、ABI 安全的使用者型別、型別變數（真 Lean 一律 box 傳遞）
def kTyX (is : List KI) (ok : List String) (t : Ty) : Bool := kTyOk t || kArgAbi is ok [] t

-- v3.5 函式型別的參數：真 Lean 傳進來的是閉包，lean0 用 lean_apply 呼叫，引數與結果都是 box 過的
partial def kFnAbi (is : List KI) (ok : List String) (t : Ty) : Bool :=
  match t with
  | Ty.fn a b => (kTyX is ok a || kFnAbi is ok a) && (kTyX is ok b || kFnAbi is ok b)
  | _ => false

def kTyXP (is : List KI) (ok : List String) (t : Ty) : Bool := kTyX is ok t || kFnAbi is ok t

-- v3.5 型別變數（依出現順序），匯出時變成隱式參數 {α : Type}
mutual
partial def kGensT (t : Ty) (acc : List String) : List String :=
  match t with
  | Ty.gen g => if kIn acc g then acc else acc ++ [g]
  | Ty.con _ as => kGensL (kTyList as) acc
  | Ty.fn a b => kGensT b (kGensT a acc)
  | _ => acc

partial def kGensL (ts : List Ty) (acc : List String) : List String :=
  match ts with
  | [] => acc
  | t :: r => kGensL r (kGensT t acc)
end

-- v3.6 universe：型別變數的層級環境（Type u 的 u；Type 0 是 zero）
def kLZ : KL := KL.mk kLvlZero 2221

def kLParam (u : String) : KL :=
  KL.mk (OV.ctor 4 (olList [(olName u).nv]) (kSc (kH32 (olMix 2239 (olName u).nh) ||| ((1 : UInt64) <<< 33)))) (kH32 (olMix 2239 (olName u).nh) ||| ((1 : UInt64) <<< 33))

-- max：去掉 zero、相同的只留一個（與真 Lean 的 #check 結果相同）
def kLMaxN (a b : KL) : KL :=
  if a.ld == 2221 then b else if b.ld == 2221 then a else if a.ld == b.ld then a else kLMax a b

partial def kLLook (lv : List (String × KL)) (g : String) : KL :=
  match lv with
  | [] => kLZ
  | (k, l) :: r => if strEq k g then l else kLLook r g

-- 型別在 Type u 的 u（Prod α β 是 max u_β u_α，與真 Lean 的單一化結果同順序）
partial def kLvOfT (lv : List (String × KL)) (t : Ty) : KL :=
  match t with
  | Ty.gen g => kLLook lv g
  | Ty.con n as =>
    if kInitLv n == 1 then kLvOfT lv (kTyArg as)
    else if kInitLv n == 2 then
      (match kTyList as with
       | [x, y] => kLMaxN (kLvOfT lv y) (kLvOfT lv x)
       | _ => kLZ)
    else kLZ
  | _ => kLZ

mutual
partial def kTyTU (lv : List (String × KL)) (env : List String) (t : Ty) : KE :=
  match t with
  | Ty.gen g => kVar env ("p:" ++ g)
  | Ty.con n as =>
    if kInitLv n == 1 || kInitLv n == 2 then kApps (kConstLs n ((kTyList as).map (kLvOfT lv))) (kTyLTU lv env as)
    else kApps (kConstL n 0) (kTyLTU lv env as)
  | Ty.fn a b => kPi "a✝" (kTyTU lv env a) (kTyTU lv ("#" :: env) b)
  | _ => kConst "Nat"

partial def kTyLTU (lv : List (String × KL)) (env : List String) (as : TyL) : List KE :=
  match as with
  | TyL.nil => []
  | TyL.cons h r => kTyTU lv env h :: kTyLTU lv env r
end

-- 型別變數的 universe 種類：0 = Type（0 層）、1 = Type u、2 = Sort u、3 = 不支援（函式型別放在容器裡）
-- 出現在使用者型別的引數裡 → Type（使用者型別都在 Type）；在 List／Option／Array／Prod／Except 裡 → Type u；其餘 Sort u
mutual
partial def kUCls (g : String) (t : Ty) (inUser : Bool) (inCon : Bool) (inFnCon : Bool) (c : Nat) : Nat :=
  match t with
  | Ty.gen h => if !(strEq g h) then c
    else if inFnCon then 3 else if inUser then (if c == 3 then 3 else 0) else if inCon then (if c == 2 then 1 else c) else c
  | Ty.con n as =>
    (let isU := kInitLv n == 99;
     let isC := kInitLv n == 1 || kInitLv n == 2;
     kUClsL g (kTyList as) (inUser || isU) (inCon || isC) inFnCon c)
  | Ty.fn a b => kUCls g b inUser inCon (inFnCon || inCon || inUser) (kUCls g a inUser inCon (inFnCon || inCon || inUser) c)
  | _ => c

partial def kUClsL (g : String) (ts : List Ty) (inUser : Bool) (inCon : Bool) (inFnCon : Bool) (c : Nat) : Nat :=
  match ts with
  | [] => c
  | t :: r => kUClsL g r inUser inCon inFnCon (kUCls g t inUser inCon inFnCon c)
end

-- "#imp:α=0,β=t," 裡 g 的種類（"" 表示沒寫）
partial def kImpKind (es : List String) (g : String) : String :=
  match es with
  | [] => "?"
  | e :: r => if startsWith e (g ++ "=") then strSub e (strLen g + 1) (strLen e) else kImpKind r g

def kGenCls (imp : List String) (ts : List Ty) (g : String) : Nat :=
  (let k := kImpKind imp g;
   if strEq k "0" then 0
   else (let c := kUClsL g ts false false false 2;
     if strEq k "t" then (if c == 2 then 1 else c) else if strEq k "s" then (if c == 3 then 3 else 2) else c))

-- 依序取名 u_1、u_2…（Type 0 的不佔名稱）
partial def kUNames (gs : List String) (cs : List Nat) (i : Nat) : List (String × String) :=
  match gs with
  | [] => []
  | g :: r => (match cs with
    | c :: cr => if c == 1 || c == 2 then (g, "u_" ++ toString i) :: kUNames r cr (i + 1) else kUNames r cr i
    | [] => [])

partial def kULook (us : List (String × String)) (g : String) : String :=
  match us with
  | [] => ""
  | (k, u) :: r => if strEq k g then u else kULook r g

-- {α : Sort u}／{α : Type u}／{α : Type}
partial def kPiParamsU (env : List String) (ps : List (String × KE)) (bi : Nat) (tag : Nat) (k : List String → KE) : KE :=
  match ps with
  | [] => k env
  | (p, t) :: r => kBindI tag p t (kPiParamsU (("p:" ++ p) :: env) r bi tag k) bi

def kValT (lv : List (String × KL)) (env : List String) (t : Ty) : Option KE :=
  match t with
  | Ty.con n as =>
    if strEq n "Nat" then some (kNatLit 0)
    else if strEq n "String" then some (kStrLit "")
    else if strEq n "Bool" then some (kConst "Bool.false")
    else if strEq n "Char" then some (kApp (kConst "Char.ofNat") (kNatLit 0))
    else if strEq n "List" then some (kApp (kConstLs "List.nil" [kLvOfT lv (kTyArg as)]) (kTyTU lv env (kTyArg as)))
    else if strEq n "Option" then some (kApp (kConstLs "Option.none" [kLvOfT lv (kTyArg as)]) (kTyTU lv env (kTyArg as)))
    else if strEq n "Array" then some (kApps (kConstLs "Array.mk" [kLvOfT lv (kTyArg as)])
      [kTyTU lv env (kTyArg as), kApp (kConstLs "List.nil" [kLvOfT lv (kTyArg as)]) (kTyTU lv env (kTyArg as))])
    else none
  | _ => none

-- 型別的預設值（opaque 常數的值）：依序找欄位都有預設值的建構子；path 上的型別不再展開（避免無窮遞迴）
mutual
partial def kDefV (is : List KI) (lv : List (String × KL)) (env : List String) (path : List String) (t : Ty) : Option KE :=
  match t with
  | Ty.con n as =>
    if kInitLv n != 99 then kValT lv env t
    else if kIn path n then none
    else (let i := kFindI is n;
      kDefCtor is lv env (n :: path) i (kTyList as) i.ics)
  | _ => none

partial def kDefCtor (is : List KI) (lv : List (String × KL)) (env : List String) (path : List String) (i : KI) (as : List Ty) (cs : List KC) : Option KE :=
  match cs with
  | [] => none
  | c :: r => (match kDefFields is lv env path (c.cty.map (kSubstT i.ips as)) with
    | some vs => some (kApps (kConst c.cn) (as.map (kTyTU lv env) ++ vs))
    | none => kDefCtor is lv env path i as r)

partial def kDefFields (is : List KI) (lv : List (String × KL)) (env : List String) (path : List String) (ts : List Ty) : Option (List KE) :=
  match ts with
  | [] => some []
  | t :: r => (match kDefV is lv env path t with
    | some v => (match kDefFields is lv env path r with
      | some vs => some (v :: vs)
      | none => none)
    | none => none)
end

-- 型別與回傳型別相同的參數（由後往前數的 de Bruijn 編號）
partial def kSameParam (ts : List Ty) (r : Ty) (i : Nat) (n : Nat) : Option Nat :=
  match ts with
  | [] => none
  | t :: rest => if strEq (showTy t) (showTy r) then some (n - 1 - i) else kSameParam rest r (i + 1) n

-- 回傳型別所在的 Sort（sorryAx 的 universe）：Sort u 的變數是 u，Type u 的是 u+1，其餘 (型別層級)+1
def kSortOfT (sv : List (String × KL)) (lv : List (String × KL)) (t : Ty) : KL :=
  match t with
  | Ty.gen g => (match sv.find? (fun e => (match e with | (k, _) => strEq k g)) with
    | some (_, l) => l
    | none => kLSucc (kLLook lv g))
  | _ => kLSucc (kLvOfT lv t)

-- 函式型別的引數與最後的回傳型別
partial def kFnArgs (t : Ty) : List Ty :=
  match t with
  | Ty.fn a b => a :: kFnArgs b
  | _ => []

partial def kFnCod (t : Ty) : Ty :=
  match t with
  | Ty.fn _ b => kFnCod b
  | _ => t

-- v3.6 造出型別 r 的值（不用 sorry）：預設值、同型別的參數、或把函式參數套用到造得出來的引數上（深度有限）
mutual
partial def kMkVal (is : List KI) (lv : List (String × KL)) (env : List String) (ts : List Ty) (r : Ty) (dep : Nat) : Option KE :=
  match kDefV is lv env [] r with
  | some v => some v
  | none => (match kSameParam ts r 0 ts.length with
    | some j => some (kBVar j)
    | none => if dep == 0 then none else kMkApp is lv env ts ts r dep 0)

partial def kMkApp (is : List KI) (lv : List (String × KL)) (env : List String) (ts : List Ty) (rest : List Ty) (r : Ty) (dep : Nat) (i : Nat) : Option KE :=
  match rest with
  | [] => none
  | t :: more =>
    (let alt := kMkApp is lv env ts more r dep (i + 1);
     match t with
     | Ty.fn _ _ => if strEq (showTy (kFnCod t)) (showTy r) then
         (match kMkArgs is lv env ts (kFnArgs t) (dep - 1) with
          | some as => some (kApps (kBVar (ts.length - 1 - i)) as)
          | none => alt)
       else alt
     | _ => alt)

partial def kMkArgs (is : List KI) (lv : List (String × KL)) (env : List String) (ts : List Ty) (as : List Ty) (dep : Nat) : Option (List KE) :=
  match as with
  | [] => some []
  | a :: r => (match kMkVal is lv env ts a dep with
    | some v => (match kMkArgs is lv env ts r dep with
      | some vs => some (v :: vs)
      | none => none)
    | none => none)
end

-- 回傳值：造得出的值（見 kMkVal），都沒有時用 sorryAx（opaque 的值只給核心檢查，執行時用 IR）
def kRetVal (is : List KI) (sv : List (String × KL)) (lv : List (String × KL)) (env : List String) (ts : List Ty) (r : Ty) : KE :=
  match kMkVal is lv env ts r 2 with
  | some v => v
  | none => kApps (kConstLs "sorryAx" [kSortOfT sv lv r]) [kTyTU lv env r, kConst "Bool.false"]

partial def kFnTyX (lv : List (String × KL)) (env : List String) (ns : SL) (ps : TyL) (r : Ty) : KE :=
  match ps with
  | TyL.nil => kTyTU lv env r
  | TyL.cons h rest => kPi (kSLHd ns) (kTyTU lv env h) (kFnTyX lv ("#" :: env) (kSLTl ns) rest r)

partial def kFnValX (is : List KI) (sv : List (String × KL)) (lv : List (String × KL)) (env : List String) (ns : SL) (ps : TyL) (ts : List Ty) (r : Ty) : KE :=
  match ps with
  | TyL.nil => kRetVal is sv lv env ts r
  | TyL.cons h rest => kLam (kSLHd ns) (kTyTU lv env h) (kFnValX is sv lv ("#" :: env) (kSLTl ns) rest ts r)

-- opaque 常數（有 universe 參數）
def kOpaqueL (nm : String) (lps : List String) (ty v : KE) : OV :=
  (let n := (olName nm).nv;
   OV.ctor 3 (olList [OV.ctor 0 (olList [OV.ctor 0 (olList [n, kListOV (lps.map (fun u => (olName u).nv)), ty.kv]) ByteArray.empty, v.kv, kListOV [n]]) (olBytes [0])]) ByteArray.empty)

-- 緊接在 funcD 之後的 "#imp:" 標記
def kImpOf (r : DL) : List String :=
  match r with
  | DL.cons (Decl.localD v) _ => if isMk v "#imp:" then (mkArg v "#imp:").splitOn "," else []
  | _ => []

-- 一個匯出函式的 universe 參數、型別與值：型別變數依 universe 種類綁定（自動繫結的與真 Lean 一樣是 u_1、u_2…）
structure KU where
  ulps : List String
  uty : KE
  uval : KE
  deriving Inhabited

def kExportU (is : List KI) (ps : SL) (ptys : TyL) (ret : Ty) (imp : List String) : Option KU :=
  (let ts := kTyList ptys ++ [ret];
   let gs := kGensL ts [];
   let cs := gs.map (kGenCls imp ts);
   if cs.any (fun c => c == 3) then none
   else
    (let us := kUNames gs cs 1;
     let lv := (gs.zip cs).map (fun e => (match e with | (g, c) => (g, if c == 1 then kLParam (kULook us g) else kLZ)));
     let sv := ((gs.zip cs).filter (fun e => (match e with | (_, c) => c == 2))).map (fun e => (match e with | (g, _) => (g, kLParam (kULook us g))));
     let bts := (gs.zip cs).map (fun e => (match e with
       | (g, c) => (g, if c == 0 then kType else if c == 1 then kSortK (kLSucc (kLParam (kULook us g))) else kSortK (kLParam (kULook us g)))));
     let ty := kPiParamsU [] bts 1 7 (fun e => kFnTyX lv e ps ptys ret);
     let v := kPiParamsU [] bts 1 6 (fun e => kFnValX is sv lv e ps ptys (kTyList ptys) ret);
     some (KU.mk (us.map (fun e => (match e with | (_, u) => u))) ty v)))

def kExportOne (is : List KI) (n : String) (ps : SL) (ptys : TyL) (ret : Ty) (imp : List String) : Option KX :=
  match kExportU is ps ptys ret imp with
  | some u => some (KX.mk n ps ptys ret (kGensL (kTyList ptys ++ [ret]) []).length (kOpaqueL n u.ulps u.uty u.uval))
  | none => none

-- 匯出的使用者函式（哨兵 __preludeEnd 之後、至少一個參數、參數與回傳型別都可匯出）
-- v3.5 型別變數成為隱式參數，IR 的別名宣告前面多出同樣個數的 ◾ 參數；v3.6 加上 universe 參數
partial def kExportsX (is : List KI) (ok : List String) (taken : List String) (ds : DL) (after : Bool) : List KX :=
  match ds with
  | DL.nil => []
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret _ =>
      if after && !(strEq n "main") && !(kIn taken n) && kTyLLen ptys > 0 && (kTyList ptys).all (kTyXP is ok) && kTyX is ok ret then
        (match kExportOne is n ps ptys ret (kImpOf r) with
         | some x => x :: kExportsX is ok taken r after
         | none => kExportsX is ok taken r after)
      else kExportsX is ok taken r (after || strEq n "__preludeEnd")
    | _ => kExportsX is ok taken r after)

-- 全部可寫出的型別的編譯器快取（ModuleData.entries 的項目）
def kCacheEntries (is0 : List KI) (ok : List String) : List OV :=
  (let is := is0.filter (fun i => kIn ok i.iname);
   if is.isEmpty then [] else
   (let triv := is.map (fun i => (i.iname, kTrivOV is i));
    let mono := is.map (fun i => (i.iname, (kConst "lcErased").kv)) ++
      kConcatP (is.map (fun i => i.ics.map (fun c => (c.cn, (kCtorMono is i c).kv))));
    let imp := is.map (fun i => (i.iname, (kConst (kImpDecl i)).kv));
    let lay := kConcatP (is.map (fun i => kIdxLayouts is i.ics 0));
    let brec := (is.filter (fun i => kIn (kReach is (kIUsers i.ics []) []) i.iname)).map (fun i => i.iname);
    [olEntry "Lean.auxRecExt" (kSortedNames (is.map (fun i => i.iname ++ ".casesOn") ++ brec.map (fun n => n ++ ".below") ++ brec.map (fun n => n ++ ".brecOn"))),
     olEntry "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt" (kSortedPairs triv),
     olEntry "Lean.Compiler.LCNF.monoTypeExt" (kSortedPairs mono),
     olEntry "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt" (kSortedPairs imp),
     olEntry "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt" (kSortedPairs triv),
     olEntry "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt" (kSortedPairs lay),
     olEntry "_private.Lean.Structure.0.Lean.structureExt"
       ((kSortE (kToEn ((is.filter (fun i => i.ist)).map (fun i => (i.iname, kStructOV i))))).map (fun e => e.ev)),
     olEntry "Lean.projectionFnInfoExt" (kSortedPairs (kConcatP ((is.filter (fun i => i.ist)).map (fun i => kProjInfos i i.ifs 0))))]))

def olModuleDataK (cnames : List OV) (consts : List OV) (extraNames : List OV) (extra : List OV) : OV :=
  OV.ctor 0 (olList [
      OV.arr (olList [olImport "Init" false, olImport "Init" true]),
      OV.arr (olList cnames), OV.arr (olList consts), OV.arr (olList extraNames),
      OV.arr (olList (extra ++ [
        olEntry "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt" [OV.sc 0],
        olEntry "Lean.deprecatedModuleExt" [OV.sc 0]]))])
    (olBytes [0])

-- ============ 11c. v3.6 .olean 讀取器（讀真 Lean 的 Init） ============
-- 惰性讀取：不展開物件圖（Expr 是大量共用的 DAG），直接依位址在位元組上取欄位。
-- 位址 = 基底 + 檔案偏移；4.36 模組系統的多檔模組（X.ir 接在 X.ir.sig 之後、X.olean.private 接在 X.olean 之後）
-- 可以指向前段檔案的物件，所以一個模組是 OF 的串列，依位址找所在的檔案。
structure OF where
  dat : ByteArray
  base : Nat
  deriving Inhabited

def ofU8 (b : ByteArray) (i : Nat) : Nat := if i < b.size then (b.get! i).toNat else 0

partial def ofLE (b : ByteArray) (i : Nat) (n : Nat) : Nat :=
  if n == 0 then 0 else ofU8 b i + 256 * ofLE b (i + 1) (n - 1)

def ofMk (b : ByteArray) : OF := OF.mk b (ofLE b 0x50 8)

def ofOk (b : ByteArray) : Bool :=
  b.size > 0x60 && ofU8 b 0 == 111 && ofU8 b 1 == 108 && ofU8 b 2 == 101 && ofU8 b 3 == 97 && ofU8 b 4 == 110

def ofRoot (fs : List OF) : Nat :=
  match fs with
  | f :: _ => ofLE f.dat 0x58 8
  | [] => 1

partial def ofFind (fs : List OF) (a : Nat) : OF :=
  match fs with
  | [] => OF.mk ByteArray.empty 0
  | f :: r => if f.base <= a && a < f.base + f.dat.size then f else ofFind r a

def ofTag (fs : List OF) (a : Nat) : Nat :=
  if a % 2 == 1 then 0 else (let f := ofFind fs a; ofU8 f.dat (a - f.base + 7))

def ofNObj (fs : List OF) (a : Nat) : Nat := (let f := ofFind fs a; ofU8 f.dat (a - f.base + 6))

def ofFld (fs : List OF) (a : Nat) (i : Nat) : Nat := (let f := ofFind fs a; ofLE f.dat (a - f.base + 8 + 8 * i) 8)

-- 建構子物件欄位之後的純量區
def ofScB (fs : List OF) (a : Nat) (k : Nat) : Nat :=
  (let f := ofFind fs a; ofU8 f.dat (a - f.base + 8 + 8 * ofU8 f.dat (a - f.base + 6) + k))

def ofArrN (fs : List OF) (a : Nat) : Nat := (let f := ofFind fs a; ofLE f.dat (a - f.base + 8) 8)

def ofArrAt (fs : List OF) (a : Nat) (i : Nat) : Nat := (let f := ofFind fs a; ofLE f.dat (a - f.base + 24 + 8 * i) 8)

partial def ofArrL (fs : List OF) (a : Nat) (i : Nat) (n : Nat) : List Nat :=
  if i >= n then [] else ofArrAt fs a i :: ofArrL fs a (i + 1) n

def ofArr (fs : List OF) (a : Nat) : List Nat := ofArrL fs a 0 (ofArrN fs a)

def ofStr (fs : List OF) (a : Nat) : String :=
  (let f := ofFind fs a;
   let o := a - f.base;
   let n := ofLE f.dat (o + 8) 8;
   String.fromUTF8! (f.dat.extract (o + 32) (o + 32 + n - 1)))

-- 小的自然數是 box 過的純量；大的（mpz）回傳 0
def ofNat (v : Nat) : Nat := if v % 2 == 1 then v / 2 else 0

-- Name：box 0 是 anonymous；1 (p, s)；2 (p, n)
partial def ofName (fs : List OF) (v : Nat) : String :=
  if v % 2 == 1 then ""
  else
    (let p := ofName fs (ofFld fs v 0);
     let c := if ofTag fs v == 1 then ofStr fs (ofFld fs v 1) else toString (ofNat (ofFld fs v 1));
     if strEq p "" then c else p ++ "." ++ c)

-- List 物件（nil = box 0，cons = 建構子 1 (h, t)）
partial def ofList (fs : List OF) (v : Nat) : List Nat :=
  if v % 2 == 1 then [] else ofFld fs v 0 :: ofList fs (ofFld fs v 1)

-- ModuleData { imports, constNames, constants, extraConstNames, entries }
def ofImports (fs : List OF) : List String := (ofArr fs (ofFld fs (ofRoot fs) 0)).map (fun i => ofName fs (ofFld fs i 0))

def ofEntries (fs : List OF) : List Nat := ofArr fs (ofFld fs (ofRoot fs) 4)

-- 某個環境擴充的項目陣列（沒有就是空的）
partial def ofExtGo (fs : List OF) (es : List Nat) (ext : String) : List Nat :=
  match es with
  | [] => []
  | e :: r => if strEq (ofName fs (ofFld fs e 0)) ext then ofArr fs (ofFld fs e 1) else ofExtGo fs r ext

def ofExt (fs : List OF) (ext : String) : List Nat := ofExtGo fs (ofEntries fs) ext

-- 模組名稱 → 路徑（lib/A/B.olean）
def ofModPath (lib : String) (m : String) (ext : String) : String :=
  lib ++ "/" ++ String.intercalate "/" (m.splitOn ".") ++ ext

-- 讀一個模組的檔案組（.ir 加上 .ir.sig；其餘單檔）
def ofOpen (path : String) : List OF :=
  (let b := baRead path;
   if !(ofOk b) then []
   else if endsWithS path ".ir" then
     (let s := baRead (path ++ ".sig");
      if ofOk s then [ofMk b, ofMk s] else [ofMk b])
   else [ofMk b])

-- --olean-info=檔案：與 ruolean inspect 相同的摘要（imports、常數數、環境擴充與項目數）
def ofInfo (path : String) : String :=
  (let fs := ofOpen path;
   if fs.isEmpty then "#error 不是 .olean 檔案：" ++ path ++ "\n"
   else
    (let im := ofImports fs;
     let es := ofEntries fs;
     "imports (" ++ toString im.length ++ "): " ++ String.intercalate " " im ++ "\n" ++
     "constants: " ++ toString (ofArrN fs (ofFld fs (ofRoot fs) 2)) ++ "\n" ++
     "extensions (" ++ toString es.length ++ "):\n" ++
     String.join (es.map (fun e => "  " ++ ofName fs (ofFld fs e 0) ++ " " ++ toString (ofArrN fs (ofFld fs e 1)) ++ "\n"))))

-- import 閉包（深度優先，被依賴的模組在前）；seen 用 4096 桶的雜湊表
def ofBucket (s : String) : Nat := olHashGo s.toUTF8 0 7 % 4096

def ofSeen (t : Array (List String)) (m : String) : Bool := kIn (t[ofBucket m]!) m

def ofMark (t : Array (List String)) (m : String) : Array (List String) := t.set! (ofBucket m) (m :: t[ofBucket m]!)

structure OCl where
  cseen : Array (List String)
  cout : List String
  deriving Inhabited

mutual
partial def ofClosure (lib : String) (m : String) (st : OCl) : OCl :=
  if ofSeen st.cseen m then st
  else
    (let fs := ofOpen (ofModPath lib m ".olean");
     match ofClosureL lib (ofImports fs) (OCl.mk (ofMark st.cseen m) st.cout) with
     | OCl.mk sn out => OCl.mk sn (m :: out))

partial def ofClosureL (lib : String) (ms : List String) (st : OCl) : OCl :=
  match ms with
  | [] => st
  | m :: r => ofClosureL lib r (ofClosure lib m st)
end

def ofModules (lib : String) (root : String) : List String :=
  List.reverse (ofClosure lib root (OCl.mk (Array.replicate 4096 []) [])).cout

-- IR 宣告的簽名字串（與 irSig 同格式）：參數 i ◾、b 借用物件、o 擁有物件、8 u8、6 u16、3 u32、L u64、z usize、f float、g float32；
-- > 之後是回傳（物件 o）
def ofIRTyCh (_fs : List OF) (t : Nat) (borrow : Bool) : String :=
  if t % 2 == 1 then
    (let k := t / 2;
     if k == 6 then "i" else if k == 1 then "8" else if k == 2 then "6" else if k == 3 then "3" else if k == 4 then "L"
     else if k == 5 then "z" else if k == 0 then "f" else if k == 9 then "g" else if borrow then "b" else "o")
  else if borrow then "b" else "o"

def ofDeclSig (fs : List OF) (d : Nat) : String :=
  String.join ((ofArr fs (ofFld fs d 1)).map (fun p => ofIRTyCh fs (ofFld fs p 1) (ofScB fs p 0 == 1)))
    ++ ">" ++ ofIRTyCh fs (ofFld fs d 2) false

-- 一個模組 .ir 檔裡全部 IR 宣告的 (名稱, 簽名)
def ofIRSigs (lib : String) (m : String) : List (String × String) :=
  (let fs := ofOpen (ofModPath lib m ".ir");
   (ofExt fs "Lean.IR.declMapExt").map (fun d => (ofName fs (ofFld fs d 0), ofDeclSig fs d)))

-- --init-sigs=LIB：Init 的 import 閉包裡每個 IR 宣告一行「名稱 簽名」
def ofInitSigs (lib : String) : String :=
  String.join ((ofModules lib "Init").map (fun m =>
    String.join ((ofIRSigs lib m).map (fun e => (match e with | (n, sg) => n ++ " " ++ sg ++ "\n")))))

-- ============ 11d. v3.6 prelude 函式換成真 Init 的函式 ============
-- 候選：prelude（哨兵 __preludeEnd 之前）裡參數與回傳型別都可匯出的函式。lean0 照匯出的規則算出它的 kernel 型別
-- （含 universe 參數），Init 裡同名常數的型別相同（不看 binder 名稱，universe 參數依位置對應）、且 Init 有同名的
-- IR 宣告時，IR 後端對它的完整呼叫改成呼叫 Init 的宣告（依 Init 的簽名補 ◾、unbox 純量），不再用 lean0 自己的版本。

partial def ovList (xs : OVL) : List OV :=
  match xs with
  | OVL.nil => []
  | OVL.cons h t => h :: ovList t

partial def ovName (v : OV) : String :=
  match v with
  | OV.ctor _ fs _ => (match ovList fs with
    | [p, x] => (let ps := ovName p;
        let c := (match x with
          | OV.str t => t
          | OV.sc k => toString k
          | _ => "?");
        if strEq ps "" then c else ps ++ "." ++ c)
    | _ => "?")
  | _ => ""

def ofEqNat (a : Nat) (v : OV) : Bool :=
  match v with
  | OV.sc k => a % 2 == 1 && a / 2 == k
  | _ => false

-- Level：zero 0、succ 1、max 2、imax 3、param 4（名稱依 lm 對應）
mutual
partial def ofEqLvl (fs : List OF) (a : Nat) (v : OV) (lm : List (String × String)) : Bool :=
  match v with
  | OV.ctor t xs _ => if a % 2 == 1 || ofTag fs a != t then false
    else (match ovList xs with
      | [] => t == 0
      | [x] => if t == 4 then strEq (kULook lm (ovName x)) (ofName fs (ofFld fs a 0))
               else t == 1 && ofEqLvl fs (ofFld fs a 0) x lm
      | [x, y] => (t == 2 || t == 3) && ofEqLvl fs (ofFld fs a 0) x lm && ofEqLvl fs (ofFld fs a 1) y lm
      | _ => false)
  | _ => false

partial def ofEqLvls (fs : List OF) (a : Nat) (v : OV) (lm : List (String × String)) : Bool :=
  match v with
  | OV.sc _ => a == 1
  | OV.ctor _ xs _ => (match ovList xs with
    | [h, t] => a % 2 == 0 && ofEqLvl fs (ofFld fs a 0) h lm && ofEqLvls fs (ofFld fs a 1) t lm
    | _ => false)
  | _ => false
end

-- Expr：bvar 0、sort 3、const 4、app 5、lam 6／forallE 7（不看 binder 名稱，比 binderInfo）、lit 9
partial def ofEqE (fs : List OF) (a : Nat) (v : OV) (lm : List (String × String)) : Bool :=
  if a % 2 == 0 && ofTag fs a == 10 then ofEqE fs (ofFld fs a 1) v lm
  else match v with
  | OV.ctor t xs sb => if a % 2 == 1 || ofTag fs a != t then false
    else (match ovList xs with
      | [x] => if t == 0 then ofEqNat (ofFld fs a 0) x
        else if t == 3 then ofEqLvl fs (ofFld fs a 0) x lm
        else if t == 9 then (match x with
          | OV.ctor lt ls _ => (let la := ofFld fs a 0;
              ofTag fs la == lt && (match ovList ls with
                | [y] => (match y with
                  | OV.str str => lt == 1 && strEq (ofStr fs (ofFld fs la 0)) str
                  | _ => lt == 0 && ofEqNat (ofFld fs la 0) y)
                | _ => false))
          | _ => false)
        else false
      | [x, y] => if t == 4 then strEq (ovName x) (ofName fs (ofFld fs a 0)) && ofEqLvls fs (ofFld fs a 1) y lm
        else t == 5 && ofEqE fs (ofFld fs a 0) x lm && ofEqE fs (ofFld fs a 1) y lm
      | [_, x, y] => (t == 6 || t == 7) && ofEqE fs (ofFld fs a 1) x lm && ofEqE fs (ofFld fs a 2) y lm
          && ofScB fs a 8 == (if sb.size > 8 then (sb.get! 8).toNat else 0)
      | _ => false)
  | _ => false

-- 候選函式：名稱、名稱雜湊、kernel 型別、universe 參數、參數個數
structure ICand where
  icn : String
  ich : Nat
  ity : KE
  ilps : List String
  iar : Nat
  deriving Inhabited

partial def icCands (ds : DL) : List ICand :=
  match ds with
  | DL.nil => []
  | DL.cons d r => (match d with
    | Decl.funcD n ps ptys ret _ =>
      if strEq n "__preludeEnd" then []
      else if kTyLLen ptys > 0 && (kTyList ptys).all (kTyXP [] []) && kTyX [] [] ret then
        (match kExportU [] ps ptys ret [] with
         | some u => ICand.mk n (olName n).nh.toNat u.uty u.ulps (kTyLLen ptys) :: icCands r
         | none => icCands r)
      else icCands r
    | _ => icCands r)

def icBk (h : Nat) : Nat := h % 4096

def icGet (t : Array (List ICand)) (k : Nat) : List ICand := t[k]!

def icTable (cs : List ICand) : Array (List ICand) :=
  cs.foldl (fun t c => (let k := icBk c.ich; t.set! k (c :: t[k]!))) (Array.replicate 4096 [])

partial def icFind (cs : List ICand) (h : Nat) (n : String) : Option ICand :=
  match cs with
  | [] => none
  | c :: r => if c.ich == h && strEq c.icn n then some c else icFind r h n

-- Name 物件的雜湊（建構子純量區的 8 位元組）
def ofNameHash (fs : List OF) (v : Nat) : Nat :=
  if v % 2 == 1 then 1723 else (let f := ofFind fs v; ofLE f.dat (v - f.base + 8 + 8 * ofU8 f.dat (v - f.base + 6)) 8)

-- ConstantInfo → ConstantVal {name, levelParams, type}
def ofCVal (fs : List OF) (c : Nat) : Nat := ofFld fs (ofFld fs c 0) 0

-- 一個模組裡型別相同的候選者名稱
def icHit (fs : List OF) (c : ICand) (cv : Nat) : Bool :=
  (let lps := (ofList fs (ofFld fs cv 1)).map (fun x => ofName fs x);
   let ty := c.ity;
   lps.length == c.ilps.length && ofEqE fs (ofFld fs cv 2) ty.kv (c.ilps.zip lps))

def icOne (fs : List OF) (bk : List ICand) (nm : Nat) (h : Nat) (cst : Nat) (i : Nat) (acc : List String) : List String :=
  (let s := ofName fs nm;
   match icFind bk h s with
   | some c => if icHit fs c (ofCVal fs (ofArrAt fs cst i)) then s :: acc else acc
   | none => acc)

partial def icScan (fs : List OF) (tbl : Array (List ICand)) (nms : Nat) (cst : Nat) (i : Nat) (n : Nat) (acc : List String) : List String :=
  if i >= n then acc
  else
    (let nm := ofArrAt fs nms i;
     let h := ofNameHash fs nm;
     let bk := icGet tbl (icBk h);
     icScan fs tbl nms cst (i + 1) n (if bk.isEmpty then acc else icOne fs bk nm h cst i acc))

-- 簽名裡 lean0 呼叫得了的：參數 i b o 8 3 L f、回傳 o 8 3 L f，非 ◾ 的參數個數等於 arity
partial def icSigOk (sg : String) (i : Nat) (cnt : Nat) (ar : Nat) : Bool :=
  if i >= strLen sg then false
  else (let ch := strByte sg i;
    if natEq ch 62 then cnt == ar && (let r := strByte sg (i + 1); natEq r 111 || natEq r 56 || natEq r 51 || natEq r 76 || natEq r 102)
    else if natEq ch 105 then icSigOk sg (i + 1) cnt ar
    else if natEq ch 98 || natEq ch 111 || natEq ch 56 || natEq ch 51 || natEq ch 76 || natEq ch 102 then icSigOk sg (i + 1) (cnt + 1) ar
    else false)

partial def icLook (xs : List (String × String)) (n : String) : String :=
  match xs with
  | [] => ""
  | (k, v) :: r => if strEq k n then v else icLook r n

partial def icArity (cs : List ICand) (n : String) : Nat :=
  match cs with
  | [] => 0
  | c :: r => if strEq c.icn n then c.iar else icArity r n

-- 每個模組：先看 .olean 的常數，有符合的才讀 .ir 取簽名
partial def icModules (lib : String) (ms : List String) (tbl : Array (List ICand)) (cs : List ICand) (acc : List (String × String)) : List (String × String) :=
  match ms with
  | [] => acc
  | m :: r =>
    (let fs := ofOpen (ofModPath lib m ".olean");
     let root := ofRoot fs;
     let nms := ofFld fs root 1;
     let hits := icScan fs tbl nms (ofFld fs root 2) 0 (ofArrN fs nms) [];
     if hits.isEmpty then icModules lib r tbl cs acc
     else
      (let sigs := ofIRSigs lib m;
       let acc2 := hits.foldl (fun a h => (let sg := icLook sigs h;
         if icSigOk sg 0 0 (icArity cs h) then (h, sg) :: a else a)) acc;
       icModules lib r tbl cs acc2))

-- 除錯：Expr／Level 印成 S 式（檔案裡的與 lean0 算出的）
mutual
partial def ofShowL (fs : List OF) (a : Nat) : String :=
  if a % 2 == 1 then "#" ++ toString (a / 2)
  else (let t := ofTag fs a;
    if t == 0 then "0" else if t == 4 then ofName fs (ofFld fs a 0)
    else "(" ++ toString t ++ String.join ((List.range (ofNObj fs a)).map (fun i => " " ++ ofShowL fs (ofFld fs a i))) ++ ")")

partial def ofShowE (fs : List OF) (a : Nat) : String :=
  if a % 2 == 1 then "#" ++ toString (a / 2)
  else (let t := ofTag fs a;
    if t == 0 then "b" ++ toString (ofNat (ofFld fs a 0))
    else if t == 3 then "(S " ++ ofShowL fs (ofFld fs a 0) ++ ")"
    else if t == 4 then ofName fs (ofFld fs a 0) ++ ".{" ++ String.intercalate "," ((ofList fs (ofFld fs a 1)).map (fun l => ofShowL fs l)) ++ "}"
    else if t == 5 then "(" ++ ofShowE fs (ofFld fs a 0) ++ " " ++ ofShowE fs (ofFld fs a 1) ++ ")"
    else if t == 6 || t == 7 then "(" ++ (if t == 6 then "λ" else "Π") ++ toString (ofScB fs a 8) ++ " " ++ ofShowE fs (ofFld fs a 1) ++ ", " ++ ofShowE fs (ofFld fs a 2) ++ ")"
    else if t == 10 then ofShowE fs (ofFld fs a 1)
    else "?" ++ toString t)
end

mutual
partial def ovShowL (v : OV) : String :=
  match v with
  | OV.ctor t xs _ => if t == 0 then "0" else if t == 4 then String.join ((ovList xs).map ovName)
    else "(" ++ toString t ++ String.join ((ovList xs).map (fun x => " " ++ ovShowL x)) ++ ")"
  | OV.sc k => "#" ++ toString k
  | _ => "?"

partial def ovShowE (v : OV) : String :=
  match v with
  | OV.ctor t xs sb => (match ovList xs with
    | [x] => if t == 0 then (match x with
        | OV.sc k => "b" ++ toString k
        | _ => "b?")
      else if t == 3 then "(S " ++ ovShowL x ++ ")" else "?" ++ toString t
    | [x, y] => if t == 4 then ovName x ++ ".{" ++ String.intercalate "," ((ovListOf y).map ovShowL) ++ "}"
      else "(" ++ ovShowE x ++ " " ++ ovShowE y ++ ")"
    | [_, x, y] => "(" ++ (if t == 6 then "λ" else "Π") ++ toString (if sb.size > 8 then (sb.get! 8).toNat else 0) ++ " " ++ ovShowE x ++ ", " ++ ovShowE y ++ ")"
    | _ => "?")
  | _ => "?"

partial def ovListOf (v : OV) : List OV :=
  match v with
  | OV.ctor _ xs _ => (match ovList xs with
    | [h, t] => h :: ovListOf t
    | _ => [])
  | _ => []
end

partial def icDiffGo (lib : String) (ms : List String) (c : ICand) : String :=
  match ms with
  | [] => "找不到 " ++ c.icn ++ "\n"
  | m :: r =>
    (let fs := ofOpen (ofModPath lib m ".olean");
     let root := ofRoot fs;
     let nms := ofFld fs root 1;
     let ix := (List.range (ofArrN fs nms)).filter (fun i => strEq (ofName fs (ofArrAt fs nms i)) c.icn);
     match ix with
     | i :: _ => (let cv := ofCVal fs (ofArrAt fs (ofFld fs root 2) i);
         let ty := c.ity;
         m ++ "\nInit : " ++ String.intercalate "," ((ofList fs (ofFld fs cv 1)).map (fun x => ofName fs x)) ++ " " ++ ofShowE fs (ofFld fs cv 2)
           ++ "\nlean0: " ++ String.intercalate "," c.ilps ++ " " ++ ovShowE ty.kv ++ "\n")
     | [] => icDiffGo lib r c)

-- --init-diff=LIB:名稱：印出 Init 與 lean0 的型別
def icDiff (arg : String) (src : String) : String :=
  match arg.splitOn ":" with
  | [lib, n] => (match (icCands (parseSrc (lexFrom (preludeSrc ++ src) 0))).filter (fun c => strEq c.icn n) with
    | c :: _ => icDiffGo lib (ofModules lib "Init") c
    | [] => "不是候選者 " ++ n ++ "\n")
  | _ => "用法 --init-diff=LIB:名稱\n"

-- prelude 名稱 → Init 的 IR 簽名
def icReplace (lib : String) (ds : DL) : List (String × String) :=
  if strEq lib "" then []
  else (let cs := icCands ds; icModules lib (ofModules lib "Init") (icTable cs) cs [])

-- --init-repl=LIB：列出會被換掉的 prelude 函式（名稱 簽名）
def icReport (lib : String) (src : String) : String :=
  String.join ((icReplace lib (parseSrc (lexFrom (preludeSrc ++ src) 0))).map (fun e => (match e with | (n, sg) => n ++ " " ++ sg ++ "\n")))

-- ============ 12. v3.1 Lean IR 後端（寫進 .olean 的 Lean.IR.declMapExt，交給 ruolean 執行） ============
-- 值的表示：全部是 tobj（Nat 用 Lean 的 Nat、Bool 是 box 0/1、String 是 Lean 字串、Char 是 Nat、
-- 建構子是 ctor 物件，零欄位的是 box(cidx)）。lean0 的 IO 已抹除，只有包裝用的 main 帶 void 世界參數。
-- 函式名稱一律加上 _lean0. 前綴，避免和 Init 的宣告相撞；沒有參數的函式多一個虛擬參數（不在載入時求值）。
-- 降階先產生下面的 IB／IX（自己的小 IR），經引用計數 pass 後再轉成 OV。
-- 引數清單用 List Nat：變數編號從 1 開始，0 代表 ◾（irrelevant）。

inductive IX where
  | fap (f : String) (as : List Nat)
  | pap (f : String) (as : List Nat)
  | ap (x : Nat) (as : List Nat)
  | ctor (nm : String) (cidx : Nat) (as : List Nat)
  | proj (i : Nat) (x : Nat)
  | lnat (n : Nat)
  | lstr (s : String)
  | box (ty : Nat) (x : Nat)
  | unbox (x : Nat)
  deriving Inhabited

mutual
inductive IB where
  | vdecl (x : Nat) (ty : Nat) (e : IX) (b : IB)
  | jdecl (j : Nat) (p : Nat) (v : IB) (b : IB)
  | cse (x : Nat) (alts : IAL)
  | ret (x : Nat)
  | jmp (j : Nat) (x : Nat)
  | inc (x : Nat) (b : IB)
  | dec (x : Nat) (b : IB)
  | unreach
  deriving Inhabited

inductive IAL where
  | nil
  | cons (cn : String) (cidx : Nat) (sz : Nat) (dflt : Bool) (b : IB) (rest : IAL)
  deriving Inhabited
end

structure IBR where
  ib : IB
  nx : Nat
  deriving Inhabited

-- 一個 IR 宣告：名稱、參數（變數編號與型別碼）、主體、最大變數編號
structure IRD where
  dn : String
  dps : List (Nat × Nat)
  dbody : IB
  dmax : Nat
  deriving Inhabited

-- v3.5 extern 宣告的 C 名稱（不是 extern 時為空字串）
def irExtSym (d : IRD) : String :=
  match d.dbody with
  | IB.vdecl _ _ e IB.unreach => (match e with
    | IX.lstr f => if startsWith f "#ext:" then strSub f 5 (strLen f) else ""
    | _ => "")
  | _ => ""

-- 外部函式（Init 的 extern／def）的呼叫慣例：參數種類 > 回傳種類
-- 參數：b 借用物件、o 擁有物件、i ◾（自動補上）、w 世界（自動補上 ◾）、8 u8、3 u32（由 box 值 unbox）
-- 回傳：o 物件、8 u8、3 u32（box 回去）、e EST.Out（取 proj[0]）
def irSig (f : String) : String :=
  if strEq f "Nat.add" || strEq f "Nat.sub" || strEq f "Nat.mul" || strEq f "Nat.div" || strEq f "Nat.mod" || strEq f "Nat.pow"
     || strEq f "Nat.land" || strEq f "Nat.lor" || strEq f "Nat.xor" || strEq f "Nat.shiftLeft" || strEq f "Nat.shiftRight" then "bb>o"
  else if strEq f "Nat.decEq" || strEq f "Nat.decLt" || strEq f "Nat.decLe" || strEq f "String.decEq" || strEq f "String.decLt" then "bb>8"
  else if strEq f "String.utf8ByteSize" || strEq f "String.length" then "b>o"
  else if strEq f "String.getUTF8Byte" then "bbi>8"
  else if strEq f "String.Pos.Raw.extract" then "bbb>o"
  else if strEq f "String.append" then "ob>o"
  else if strEq f "String.push" then "o3>o"
  else if strEq f "String.singleton" then "3>o"
  else if strEq f "Char.ofNat" then "b>3"
  else if strEq f "Nat.reprFast" then "o>o"
  else if strEq f "String.toUTF8" || strEq f "String.fromUTF8!" then "o>o"
  else if strEq f "Array.mkEmpty" then "ib>o"
  else if strEq f "Array.push" then "ioo>o"
  else if strEq f "Array.size" then "ib>o"
  else if strEq f "Array.get!Internal" then "ibbb>o"
  else if strEq f "Array.set!" then "iobo>o"
  else if strEq f "Array.pop" || strEq f "Array.toList" then "io>o"
  else if strEq f "ByteArray.push" then "o8>o"
  else if strEq f "ByteArray.size" then "b>o"
  else if strEq f "ByteArray.get!" then "bb>8"
  else if strEq f "IO.getStdout" || strEq f "IO.getStderr" then "w>o"
  else if strEq f "IO.FS.readFile" then "bw>e"
  else if strEq f "IO.FS.writeFile" then "bbw>e"
  else if strEq f "IO.getEnv" then "bw>o"
  else if strEq f "IO.monoNanosNow" then "w>o"
  else if strEq f "IO.FS.readBinFile" then "bw>e"
  else if strEq f "IO.FS.writeBinFile" then "bbw>e"
  else if strEq f "ByteArray.append" then "oo>o"
  else if strEq f "ByteArray.extract" then "bob>o"
  else if strEq f "ByteArray.emptyWithCapacity" then "b>o"
  else if strEq f "ByteArray.set!" then "ob8>o"
  else if strEq f "Float.add" || strEq f "Float.sub" || strEq f "Float.mul" || strEq f "Float.div" || strEq f "Float.pow" then "ff>f"
  else if strEq f "Float.neg" || strEq f "Float.abs" || strEq f "Float.sqrt" || strEq f "Float.floor" || strEq f "Float.ceil"
     || strEq f "Float.round" || strEq f "Float.exp" || strEq f "Float.log" || strEq f "Float.sin" || strEq f "Float.cos" then "f>f"
  else if strEq f "Float.decLt" || strEq f "Float.decLe" || strEq f "Float.beq" then "ff>8"
  else if strEq f "Float.ofNat" then "o>f"
  else if strEq f "Float.toString" then "f>o"
  else if strEq f "Float.toUInt64" then "f>L"
  else if strEq f "UInt64.toNat" then "L>o"
  else if strEq f "Float.ofScientific" then "o8o>f"
  else if strEq f "Int.ofNat" then "o>o"
  else if strEq f "Int.neg" || strEq f "Int.toNat" || strEq f "Int.natAbs" then "b>o"
  else if strEq f "Int.add" || strEq f "Int.sub" || strEq f "Int.mul" || strEq f "Int.ediv" || strEq f "Int.emod" then "bb>o"
  else if strEq f "Int.decLt" || strEq f "Int.decLe" || strEq f "Int.decEq" then "bb>8"
  else ""

-- 純量種類 → IR 型別碼（u8 1、u32 3、u64 4、float 0）；0 以外的物件種類回傳 99
def irKTy (ch : Nat) : Nat :=
  if natEq ch 56 then 1 else if natEq ch 51 then 3 else if natEq ch 76 then 4 else if natEq ch 102 then 0 else 99

def irNmL (s : String) : String := "_lean0." ++ s

-- 降階時查詢用的環境：宣告索引（withIdx 過）
structure IRC where
  ids : DL
  irep : List (String × String)
  deriving Inhabited

-- v3.6 換成真 Init 的 prelude 函式：名稱 → IR 簽名（--init=LIB）
partial def irRepLook (t : List (String × String)) (f : String) : String :=
  match t with
  | [] => ""
  | (k, v) :: r => if strEq k f then v else irRepLook r f

partial def irSigArity (sig : String) (i : Nat) (acc : Nat) : Nat :=
  if strLen sig <= i || natEq (strByte sig i) 62 then acc
  else irSigArity sig (i + 1) (if natEq (strByte sig i) 105 || natEq (strByte sig i) 119 then acc else acc + 1)

partial def irLook (env : List (String × Nat)) (x : String) : Nat :=
  match env with
  | [] => 0
  | (k, v) :: r => if strEq k x then v else irLook r x

def irErrX (msg : String) : IX := IX.fap ("#err:" ++ msg) []

def irBind (x : Nat) (ty : Nat) (e : IX) (n : Nat) (k : Nat -> Nat -> IBR) : IBR :=
  (let r := k x n;
   IBR.mk (IB.vdecl x ty e r.ib) r.nx)

-- 非尾位置的分支：把後續 k 包成 join point，各分支跳過去
def irJoin (n : Nat) (tl : Bool) (k : Nat -> Nat -> IBR) (body : Nat -> (Nat -> Nat -> IBR) -> IBR) : IBR :=
  if tl then body n k
  else
    (let r1 := k (n + 1) (n + 2);
     let r2 := body r1.nx (fun v m => IBR.mk (IB.jmp n v) m);
     IBR.mk (IB.jdecl n (n + 1) r1.ib r2.ib) r2.nx)

def irCtorIdx (c : IRC) (cn : String) : Nat :=
  if strEq cn "Bool.false" then 0
  else if strEq cn "Bool.true" then 1
  else ctorTag c.ids cn - 1

def irIsCtor (c : IRC) (cn : String) : Bool := strEq cn "Bool.false" || strEq cn "Bool.true" || 0 < ctorTag c.ids cn

-- 外部函式呼叫：依 sig 補 ◾、unbox 純量參數
partial def irExtA (sig : String) (i : Nat) (us : List Nat) (acc : List Nat) (n : Nat) (fin : List Nat -> Nat -> IBR) : IBR :=
  if strLen sig <= i || natEq (strByte sig i) 62 then fin (List.reverse acc) n
  else
    (let ch := strByte sig i;
     if natEq ch 105 || natEq ch 119 then irExtA sig (i + 1) us (0 :: acc) n fin
     else (match us with
       | [] => fin (List.reverse acc) n
       | u :: r => if irKTy ch < 99 then
           (let rr := irExtA sig (i + 1) r (n :: acc) (n + 1) fin;
            IBR.mk (IB.vdecl n (irKTy ch) (IX.unbox u) rr.ib) rr.nx)
         else irExtA sig (i + 1) r (u :: acc) n fin))

partial def irSigRet (sig : String) (i : Nat) : Nat :=
  if strLen sig <= i then 111
  else if natEq (strByte sig i) 62 then (if i + 1 < strLen sig then strByte sig (i + 1) else 111)
  else irSigRet sig (i + 1)

def irExtCallS (f : String) (sig : String) (us : List Nat) (n : Nat) (k : Nat -> Nat -> IBR) : IBR :=
  (if strEq sig "" then irBind n 8 (irErrX ("IR 後端不支援外部函式 " ++ f)) (n + 1) k
   else
     (let rk := irSigRet sig 0;
      irExtA sig 0 us [] n (fun as m =>
        if irKTy rk < 99 then
          (let ty := irKTy rk;
           let r := k (m + 1) (m + 2);
           IBR.mk (IB.vdecl m ty (IX.fap f as) (IB.vdecl (m + 1) 8 (IX.box ty m) r.ib)) r.nx)
        else if natEq rk 101 then
          (let r := k (m + 1) (m + 2);
           IBR.mk (IB.vdecl m 7 (IX.fap f as) (IB.vdecl (m + 1) 8 (IX.proj 0 m) r.ib)) r.nx)
        else irBind m 8 (IX.fap f as) (m + 1) k)))

def irExtCall (f : String) (us : List Nat) (n : Nat) (k : Nat -> Nat -> IBR) : IBR := irExtCallS f (irSig f) us n k

def irBinFn (op : String) : String :=
  if strEq op "+" then "Nat.add" else if strEq op "-" then "Nat.sub" else if strEq op "*" then "Nat.mul"
  else if strEq op "/" then "Nat.div" else if strEq op "%" then "Nat.mod"
  else if strEq op "&&&" then "Nat.land" else if strEq op "|||" then "Nat.lor" else if strEq op "^^^" then "Nat.xor"
  else if strEq op "<<<" then "Nat.shiftLeft" else if strEq op ">>>" then "Nat.shiftRight"
  else if strEq op "<" || strEq op ">" then "Nat.decLt" else if strEq op "<=" || strEq op ">=" then "Nat.decLe"
  else if strEq op "++" then "String.append" else ""

partial def irPats (vs : SL) (i : Nat) (sv : Nat) (env : List (String × Nat)) (n : Nat) (body : List (String × Nat) -> Nat -> IBR) : IBR :=
  match vs with
  | SL.nil => body env n
  | SL.cons v r => if strEq v "_" then irPats r (i + 1) sv env n body
    else (let rr := irPats r (i + 1) sv ((v, n) :: env) (n + 1) body;
          IBR.mk (IB.vdecl n 8 (IX.proj i sv) rr.ib) rr.nx)

def irFirstVar (vs : SL) : String :=
  match vs with
  | SL.cons v _ => v
  | SL.nil => "_"

-- 浮點字面值 "1.5e3"：Float.ofScientific 尾數 (指數<0) |指數|
partial def irFlScan (t : String) (i : Nat) (m : Nat) (d : Nat) (seen : Bool) : Nat × Nat × Nat :=
  if strLen t <= i then (m, d, i)
  else (let c := strByte t i;
        if natEq c 46 then irFlScan t (i + 1) m d true
        else if 48 <= c && c <= 57 then irFlScan t (i + 1) (m * 10 + (c - 48)) (if seen then d + 1 else d) seen
        else (m, d, i))

def irFloatLit (t : String) (n : Nat) (k : Nat -> Nat -> IBR) : IBR :=
  (match irFlScan t 0 0 0 false with
   | (m, d, i) =>
     (let neg := i + 1 < strLen t && natEq (strByte t (i + 1)) 45;
      let es := if i < strLen t then strSub t (if neg || natEq (strByte t (i + 1)) 43 then i + 2 else i + 1) (strLen t) else "0";
      let e := strToNat es 0 0;
      let pos := !neg && d <= e;
      let x := if neg then e + d else (if d <= e then e - d else d - e);
      irBind n 8 (IX.lnat m) (n + 1) (fun vm n1 => irBind n1 8 (IX.lnat (if pos then 0 else 1)) (n1 + 1) (fun vs n2 =>
        irBind n2 8 (IX.lnat x) (n2 + 1) (fun ve n3 => irExtCall "Float.ofScientific" [vm, vs, ve] n3 k)))))

mutual
partial def irE (c : IRC) (env : List (String × Nat)) (n : Nat) (e : Expr) (tl : Bool) (k : Nat -> Nat -> IBR) : IBR :=
  match e with
  | Expr.nat m => if m < 4611686018427387904 then irBind n 8 (IX.lnat m) (n + 1) k
    else irE c env n (Expr.bin "+" (Expr.bin "*" (Expr.nat (m / 4294967296)) (Expr.nat 4294967296)) (Expr.nat (m % 4294967296))) tl k
  | Expr.str s => irBind n 7 (IX.lstr s) (n + 1) k
  | Expr.var x => if natEq (irLook env x) 0 then irVarG c env n x tl k else k (irLook env x) n
  | Expr.call f xs => irCall c env n f xs tl k
  | Expr.bin op a b =>
    if strEq op "&&" then irE c env n (Expr.ifE a b (Expr.call "Bool.false" EL.nil)) tl k
    else if strEq op "||" then irE c env n (Expr.ifE a (Expr.call "Bool.true" EL.nil) b) tl k
    else if strEq op "!=" then irE c env n (Expr.bnot (Expr.bin "==" a b)) tl k
    else if strEq op "==" then
      irE c env n a false (fun va n1 => irE c env n1 b false (fun vb n2 =>
        irExtCall (if isStrE a || isStrE b then "String.decEq" else "Nat.decEq") [va, vb] n2 k))
    else if strEq (irBinFn op) "" then irBind n 8 (irErrX ("IR 後端不支援運算 " ++ op)) (n + 1) k
    else irE c env n a false (fun va n1 => irE c env n1 b false (fun vb n2 =>
        irExtCall (irBinFn op) (if strEq op ">" || strEq op ">=" then [vb, va] else [va, vb]) n2 k))
  | Expr.bnot a => irE c env n (Expr.ifE a (Expr.call "Bool.false" EL.nil) (Expr.call "Bool.true" EL.nil)) tl k
  | Expr.ifE cd t f => irE c env n cd false (fun vc n1 => irJoin n1 tl k (fun n2 bk =>
      (let rf := irE c env n2 f true bk;
       let rt := irE c env rf.nx t true bk;
       IBR.mk (IB.cse vc (IAL.cons "Bool.false" 0 0 false rf.ib (IAL.cons "Bool.true" 1 0 false rt.ib IAL.nil))) rt.nx)))
  | Expr.mat s arms => irE c env n s false (fun vs n1 => irJoin n1 tl k (fun n2 bk => irArms c env n2 vs arms false bk))
  | Expr.letE x v b => irE c env n v false (fun xv n1 => irE c ((x, xv) :: env) n1 b tl k)
  | Expr.clo nm _ caps => irArgsE c env n caps [] (fun vs n1 => irBind n1 7 (IX.pap (irNmL nm) vs) (n1 + 1) k)
  | _ => irBind n 8 (irErrX "IR 後端遇到未降階的運算式（lambda／do）") (n + 1) k

partial def irArgsE (c : IRC) (env : List (String × Nat)) (n : Nat) (xs : EL) (acc : List Nat) (fin : List Nat -> Nat -> IBR) : IBR :=
  match xs with
  | EL.nil => fin (List.reverse acc) n
  | EL.cons h t => irE c env n h false (fun v n1 => irArgsE c env n1 t (v :: acc) fin)

partial def irArms (c : IRC) (env : List (String × Nat)) (n : Nat) (sv : Nat) (arms : AL) (hasD : Bool) (bk : Nat -> Nat -> IBR) : IBR :=
  match arms with
  | AL.nil => if hasD then IBR.mk (IB.cse sv IAL.nil) n
    else (let rz := irBind n 8 (IX.lnat 0) (n + 1) bk;
          IBR.mk (IB.cse sv (IAL.cons "_" 0 0 true rz.ib IAL.nil)) rz.nx)
  | AL.cons cn vs body rest =>
    if strEq cn "_" then
      (let env2 := if strEq (irFirstVar vs) "_" then env else (irFirstVar vs, sv) :: env;
       let rb := irE c env2 n body true bk;
       IBR.mk (IB.cse sv (IAL.cons "_" 0 0 true rb.ib IAL.nil)) rb.nx)
    else
      (let rb := irPats vs 0 sv env n (fun env2 m => irE c env2 m body true bk);
       let rr := irArms c env rb.nx sv rest hasD bk;
       (match rr.ib with
        | IB.cse _ alts => IBR.mk (IB.cse sv (IAL.cons cn (irCtorIdx c cn) (slLen vs) false rb.ib alts)) rr.nx
        | _ => rr))

-- 非區域名稱：投影鏈 x.f.g、0 元函式、建構子
partial def irVarG (c : IRC) (env : List (String × Nat)) (n : Nat) (x : String) (tl : Bool) (k : Nat -> Nat -> IBR) : IBR :=
  match splitDot x 0 0 with
  | SL.cons h fs => if hasDot x && !(natEq (irLook env h) 0) then irProjs c (irLook env h) fs n k
    else irCall c env n x EL.nil tl k
  | SL.nil => irCall c env n x EL.nil tl k

partial def irProjs (c : IRC) (v : Nat) (fs : SL) (n : Nat) (k : Nat -> Nat -> IBR) : IBR :=
  match fs with
  | SL.nil => k v n
  | SL.cons f r =>
    (let idx := if startsWith f "#" then strToNat (strSub f 1 (strLen f)) 0 0 else fieldIdx c.ids f;
     if natEq idx 0 then irBind n 8 (irErrX ("IR 後端找不到欄位 " ++ f)) (n + 1) k
     else irBind n 8 (IX.proj (idx - 1) v) (n + 1) (fun y m => irProjs c y r m k))

partial def irCall (c : IRC) (env : List (String × Nat)) (n : Nat) (f : String) (xs : EL) (tl : Bool) (k : Nat -> Nat -> IBR) : IBR :=
  if !(natEq (irLook env f) 0) then
    (if elNil xs then k (irLook env f) n
     else irArgsE c env n xs [] (fun vs n1 => irBind n1 8 (IX.ap (irLook env f) vs) (n1 + 1) k))
  else if startsWith f "Init." then irArgsE c env n xs [] (fun vs n1 => irExtCall (strSub f 5 (strLen f)) vs n1 k)
  else if startsWith f "#F:" then irFloatLit (strSub f 3 (strLen f)) n k
  else if !(strEq (irRepLook c.irep f) "") && natEq (elLen xs) (irSigArity (irRepLook c.irep f) 0 0) && 0 < elLen xs then
    irArgsE c env n xs [] (fun vs n1 => irExtCallS f (irRepLook c.irep f) vs n1 k)
  else if strEq f "Bool.true" then irBind n 8 (IX.lnat 1) (n + 1) k
  else if strEq f "Bool.false" || strEq f "Unit.unit" then irBind n 8 (IX.lnat 0) (n + 1) k
  else if strEq f "pure" || strEq f "Char.toNat" || strEq f "Char.ofNat" then
    (match xs with
     | EL.cons a _ => irE c env n a tl k
     | EL.nil => irBind n 8 (IX.lnat 0) (n + 1) k)
  else if strEq f "toString" then irCall c env n "ir_natToStr" xs tl k
  else if 0 < fnArity c.ids ("ir_" ++ f) then irCall c env n ("ir_" ++ f) xs tl k
  else if irIsCtor c f then irArgsE c env n xs [] (fun vs n1 => irBind n1 8 (IX.ctor f (irCtorIdx c f) vs) (n1 + 1) k)
  else if 0 < fnArity c.ids f then
    (let p := fnArity c.ids f - 1;
     irArgsE c env n xs [] (fun vs n1 =>
       if natEq p 0 then irBind n1 8 (IX.fap (irNmL f) [0]) (n1 + 1) (fun r m => if elNil xs then k r m else irBind m 8 (IX.ap r vs) (m + 1) k)
       else if List.length vs <= p then irBind n1 8 (IX.fap (irNmL f) vs) (n1 + 1) k
       else irBind n1 8 (IX.fap (irNmL f) (List.take p vs)) (n1 + 1) (fun r m => irBind m 8 (IX.ap r (List.drop p vs)) (m + 1) k)))
  else if strEq f "IO.stdoutBytes" ||strEq f "IO.println" || strEq f "IO.print" || strEq f "IO.eprintln" || strEq f "IO.eprint" || strEq f "IO.FS.readFile" || strEq f "forInL" then
    irArgsE c env n xs [] (fun vs n1 => irBind n1 8 (IX.fap (irNmL f) vs) (n1 + 1) k)
  else irBind n 8 (irErrX ("IR 後端不支援 " ++ f)) (n + 1) k
end

-- v3.2 引用計數（仿 Lean 的 ExplicitRC）：所有物件變數都是自有的（owned）。
-- 由後往前算存活集合：消耗位置的最後一次使用直接移交、之後還活著才 inc；
-- 借用位置（外部函式的 @&、proj、unbox、case）用完若已死就 dec；分支裡用不到的變數在分支開頭 dec。
partial def irMem (x : Nat) (s : List Nat) : Bool :=
  match s with
  | [] => false
  | y :: r => natEq x y || irMem x r

def irAdd (x : Nat) (s : List Nat) : List Nat := if natEq x 0 || irMem x s then s else x :: s

partial def irUnion (a : List Nat) (b : List Nat) : List Nat :=
  match a with
  | [] => b
  | x :: r => irUnion r (irAdd x b)

partial def irDel (x : Nat) (s : List Nat) : List Nat :=
  match s with
  | [] => []
  | y :: r => if natEq x y then r else y :: irDel x r

partial def irMinus (a : List Nat) (b : List Nat) : List Nat :=
  match a with
  | [] => []
  | x :: r => if irMem x b then irMinus r b else x :: irMinus r b

structure IRL where
  rb : IB
  rl : List Nat
  deriving Inhabited

-- 純量變數（u8／u32／u64／float／void）不計數
mutual
partial def irScB (b : IB) (acc : List Nat) : List Nat :=
  match b with
  | IB.vdecl x ty _ r => irScB r (if natEq ty 7 || natEq ty 8 then acc else x :: acc)
  | IB.jdecl _ _ v r => irScB r (irScB v acc)
  | IB.cse _ alts => irScA alts acc
  | IB.inc _ r => irScB r acc
  | IB.dec _ r => irScB r acc
  | _ => acc

partial def irScA (alts : IAL) (acc : List Nat) : List Nat :=
  match alts with
  | IAL.nil => acc
  | IAL.cons _ _ _ _ b r => irScA r (irScB b acc)
end

-- 借用表：宣告名 → 每個參數是否借用（以 hsKey 分桶）
partial def irBLook (l : List (String × List Bool)) (f : String) : List Bool :=
  match l with
  | [] => []
  | (g, bs) :: r => if strEq f g then bs else irBLook r f

def irBorrows (bt : Array (List (String × List Bool))) (f : String) : List Bool := irBLook (bt[hsKey f]!) f

partial def irNth (bs : List Bool) (i : Nat) : Bool :=
  match bs with
  | [] => false
  | b :: r => if natEq i 0 then b else irNth r (i - 1)

def irOwnedAt (bt : Array (List (String × List Bool))) (f : String) (i : Nat) : Bool :=
  if startsWith f "_lean0." then !(irNth (irBorrows bt f) i)
  else (let sig := irSig f;
    if strEq sig "" then (let bs := irBorrows bt f; i < List.length bs && !(irNth bs i))
    else i < strLen sig && natEq (strByte sig i) 111)

-- 指令的引數：(變數, 是否消耗)
partial def irArgsF (bt : Array (List (String × List Bool))) (f : String) (as : List Nat) (i : Nat) : List (Nat × Bool) :=
  match as with
  | [] => []
  | a :: r => (a, irOwnedAt bt f i) :: irArgsF bt f r (i + 1)

partial def irArgsC (as : List Nat) : List (Nat × Bool) :=
  match as with
  | [] => []
  | a :: r => (a, true) :: irArgsC r

def irXArgs (bt : Array (List (String × List Bool))) (e : IX) : List (Nat × Bool) :=
  match e with
  | IX.fap f as => irArgsF bt f as 0
  | IX.pap _ as => irArgsC as
  | IX.ap y as => irArgsC (y :: as)
  | IX.ctor _ _ as => irArgsC as
  | IX.proj _ y => [(y, false)]
  | IX.unbox y => [(y, false)]
  | _ => []

partial def irNCons (y : Nat) (as : List (Nat × Bool)) : Nat :=
  match as with
  | [] => 0
  | (a, c) :: r => (if natEq a y && c then 1 else 0) + irNCons y r

partial def irHasB (y : Nat) (as : List (Nat × Bool)) : Bool :=
  match as with
  | [] => false
  | (a, c) :: r => (natEq a y && !c) || irHasB y r

partial def irIncN (y : Nat) (n : Nat) (b : IB) : IB := if natEq n 0 then b else IB.inc y (irIncN y (n - 1) b)

partial def irDecs (xs : List Nat) (b : IB) : IB :=
  match xs with
  | [] => b
  | x :: r => IB.dec x (irDecs r b)

-- 引數中的計數變數（去重）
partial def irArgVars (sc : List Nat) (as : List (Nat × Bool)) (acc : List Nat) : List Nat :=
  match as with
  | [] => acc
  | (a, _) :: r => irArgVars sc r (if irMem a sc then acc else irAdd a acc)

-- 指令前的 inc 與指令後的 dec
partial def irIncsBefore (bv : List Nat) (ys : List Nat) (as : List (Nat × Bool)) (live : List Nat) (b : IB) : IB :=
  match ys with
  | [] => b
  | y :: r =>
    (let nc := irNCons y as;
     let n := if irMem y bv || irMem y live || irHasB y as then nc else (if natEq nc 0 then 0 else nc - 1);
     irIncN y n (irIncsBefore bv r as live b))

partial def irDecsAfter (bv : List Nat) (ys : List Nat) (as : List (Nat × Bool)) (live : List Nat) : List Nat :=
  match ys with
  | [] => []
  | y :: r => if !(irMem y live) && irHasB y as && !(irMem y bv) then y :: irDecsAfter bv r as live else irDecsAfter bv r as live

partial def irJpLook (j : Nat) (jps : List (Nat × List Nat)) : List Nat :=
  match jps with
  | [] => []
  | (k, l) :: r => if natEq j k then l else irJpLook j r

def irIsProj (e : IX) : Bool :=
  match e with
  | IX.proj _ _ => true
  | _ => false

partial def irAllL (ra : List (IAL × IRL)) : List Nat :=
  match ra with
  | [] => []
  | (_, l) :: r => irUnion l.rl (irAllL r)

partial def irRCFix (u : List Nat) (ra : List (IAL × IRL)) : IAL :=
  match ra with
  | [] => IAL.nil
  | (h, l) :: r => (match h with
    | IAL.cons cn ci sz d _ _ => IAL.cons cn ci sz d (irDecs (irMinus u l.rl) l.rb) (irRCFix u r)
    | IAL.nil => irRCFix u r)

mutual
partial def irRCB (bt : Array (List (String × List Bool))) (bv : List Nat) (sc : List Nat) (jps : List (Nat × List Nat)) (b : IB) : IRL :=
  match b with
  | IB.vdecl x ty e r =>
    (let rr := irRCB bt bv sc jps r;
     let lr := rr.rl;
     let xl := irMem x lr;
     let rc := !(irMem x sc);
     let as := irXArgs bt e;
     let ys := irArgVars sc as [];
     let live := irDel x lr;
     let after := irDecs (irDecsAfter bv ys as live) (if rc && !xl && !(irIsProj e) then IB.dec x rr.rb else rr.rb);
     let after2 := if irIsProj e && xl then IB.inc x after else after;
     IRL.mk (irIncsBefore bv ys as live (IB.vdecl x ty e after2)) (irUnion ys live))
  | IB.jdecl j p v r =>
    (let rv := irRCB bt bv sc jps v;
     let v2 := if irMem p rv.rl then rv.rb else IB.dec p rv.rb;
     let jl := irDel p rv.rl;
     let rr := irRCB bt bv sc ((j, jl) :: jps) r;
     IRL.mk (IB.jdecl j p v2 rr.rb) rr.rl)
  | IB.cse x alts =>
    (let ra := irRCAs bt bv sc jps alts;
     let u := irUnion (irAllL ra) (if irMem x sc then [] else irAdd x []);
     IRL.mk (IB.cse x (irRCFix (irMinus u bv) ra)) u)
  | IB.ret x => IRL.mk (if irMem x bv then IB.inc x (IB.ret x) else IB.ret x) (if irMem x sc then [] else irAdd x [])
  | IB.jmp j y =>
    (let jl := irJpLook j jps;
     let rc := !(natEq y 0) && !(irMem y sc);
     IRL.mk (if rc && (irMem y jl || irMem y bv) then IB.inc y (IB.jmp j y) else IB.jmp j y) (if rc then irAdd y jl else jl))
  | IB.inc _ r => irRCB bt bv sc jps r
  | IB.dec _ r => irRCB bt bv sc jps r
  | IB.unreach => IRL.mk IB.unreach []

-- 各分支處理後的結果（主體與存活集合），以 IAL 的形式攜帶
partial def irRCAs (bt : Array (List (String × List Bool))) (bv : List Nat) (sc : List Nat) (jps : List (Nat × List Nat)) (alts : IAL) : List (IAL × IRL) :=
  match alts with
  | IAL.nil => []
  | IAL.cons cn ci sz d b r => (IAL.cons cn ci sz d IB.unreach IAL.nil, irRCB bt bv sc jps b) :: irRCAs bt bv sc jps r
end

partial def irParamDecs (bv : List Nat) (ps : List (Nat × Nat)) (live : List Nat) (b : IB) : IB :=
  match ps with
  | [] => b
  | (x, t) :: r => if (natEq t 7 || natEq t 8) && !(irMem x live) && !(irMem x bv) then IB.dec x (irParamDecs bv r live b) else irParamDecs bv r live b

partial def irBVars (ps : List (Nat × Nat)) (bs : List Bool) : List Nat :=
  match ps with
  | [] => []
  | (x, _) :: r => (match bs with
    | [] => []
    | b :: br => if b then x :: irBVars r br else irBVars r br)

def irRCD (bt : Array (List (String × List Bool))) (d : IRD) : IRD :=
  if !(strEq (irExtSym d) "") then d else
  match d with
  | IRD.mk nm ps body mx =>
    (let bv := irBVars ps (irBorrows bt nm);
     let r := irRCB bt bv (irScB body []) [] body;
     IRD.mk nm ps (irParamDecs bv ps r.rl r.rb) mx)

partial def irConsArgs (as : List (Nat × Bool)) (acc : List Nat) : List Nat :=
  match as with
  | [] => acc
  | (a, c) :: r => irConsArgs r (if c then irAdd a acc else acc)

-- 借用推斷（仿 Lean 的 inferBorrow）：從「全部借用」開始，被放到消耗位置、回傳或跳到 join point 的參數改為自有，
-- 反覆到不再變化。被當成閉包（pap）的宣告與 main 一律自有。
mutual
partial def irConsB (bt : Array (List (String × List Bool))) (b : IB) (acc : List Nat) : List Nat :=
  match b with
  | IB.vdecl _ _ e r => irConsB bt r (irConsArgs (irXArgs bt e) acc)
  | IB.jdecl _ _ v r => irConsB bt r (irConsB bt v acc)
  | IB.cse _ alts => irConsA bt alts acc
  | IB.ret x => irAdd x acc
  | IB.jmp _ y => irAdd y acc
  | IB.inc _ r => irConsB bt r acc
  | IB.dec _ r => irConsB bt r acc
  | IB.unreach => acc

partial def irConsA (bt : Array (List (String × List Bool))) (alts : IAL) (acc : List Nat) : List Nat :=
  match alts with
  | IAL.nil => acc
  | IAL.cons _ _ _ _ b r => irConsA bt r (irConsB bt b acc)
end

mutual
partial def irPapsB (b : IB) (acc : List String) : List String :=
  match b with
  | IB.vdecl _ _ e r => irPapsB r (match e with
    | IX.pap f _ => f :: acc
    | _ => acc)
  | IB.jdecl _ _ v r => irPapsB r (irPapsB v acc)
  | IB.cse _ alts => irPapsA alts acc
  | IB.inc _ r => irPapsB r acc
  | IB.dec _ r => irPapsB r acc
  | _ => acc

partial def irPapsA (alts : IAL) (acc : List String) : List String :=
  match alts with
  | IAL.nil => acc
  | IAL.cons _ _ _ _ b r => irPapsA r (irPapsB b acc)
end

partial def irPapsD (ds : List IRD) (acc : List String) : List String :=
  match ds with
  | [] => acc
  | d :: r => irPapsD r (irPapsB d.dbody acc)

-- 尾呼叫保持：`let z := g ys; ret z` 中傳入自有變數的參數位置，g 的那個參數必須是自有的，
-- 否則呼叫後還要 dec，尾呼叫就沒了（仿 Lean 的 preserveTailCall）
partial def irTailArgs (g : String) (bv : List Nat) (as : List Nat) (i : Nat) (acc : List (String × Nat)) : List (String × Nat) :=
  match as with
  | [] => acc
  | a :: r => irTailArgs g bv r (i + 1) (if natEq a 0 || irMem a bv then acc else (g, i) :: acc)

mutual
partial def irTailB (bv : List Nat) (b : IB) (acc : List (String × Nat)) : List (String × Nat) :=
  match b with
  | IB.vdecl z _ e r =>
    (let acc2 := (match e with
       | IX.fap g as => (match r with
         | IB.ret z2 => if natEq z z2 && startsWith g "_lean0." then irTailArgs g bv as 0 acc else acc
         | _ => acc)
       | _ => acc);
     irTailB bv r acc2)
  | IB.jdecl _ _ v r => irTailB bv r (irTailB bv v acc)
  | IB.cse _ alts => irTailA bv alts acc
  | IB.inc _ r => irTailB bv r acc
  | IB.dec _ r => irTailB bv r acc
  | _ => acc

partial def irTailA (bv : List Nat) (alts : IAL) (acc : List (String × Nat)) : List (String × Nat) :=
  match alts with
  | IAL.nil => acc
  | IAL.cons _ _ _ _ b r => irTailA bv r (irTailB bv b acc)
end

partial def irTailD (bt : Array (List (String × List Bool))) (ds : List IRD) (acc : List (String × Nat)) : List (String × Nat) :=
  match ds with
  | [] => acc
  | d :: r => irTailD bt r (irTailB (irBVars d.dps (irBorrows bt d.dn)) d.dbody acc)

partial def irForced (nm : String) (i : Nat) (fs : List (String × Nat)) : Bool :=
  match fs with
  | [] => false
  | (g, k) :: r => (natEq i k && strEq nm g) || irForced nm i r

partial def irStrMem (x : String) (xs : List String) : Bool :=
  match xs with
  | [] => false
  | y :: r => strEq x y || irStrMem x r

partial def irPsB (ps : List (Nat × Nat)) (cons : List Nat) (elig : Bool) (nm : String) (fs : List (String × Nat)) (i : Nat) : List Bool :=
  match ps with
  | [] => []
  | (x, t) :: r => (elig && (natEq t 7 || natEq t 8) && !(irMem x cons) && !(irForced nm i fs)) :: irPsB r cons elig nm fs (i + 1)

partial def irBCount (bs : List Bool) : Nat :=
  match bs with
  | [] => 0
  | b :: r => (if b then 1 else 0) + irBCount r

partial def irBStep (bt : Array (List (String × List Bool))) (paps : List String) (fs : List (String × Nat)) (ds : List IRD) (acc : Array (List (String × List Bool))) (n : Nat) : Array (List (String × List Bool)) × Nat :=
  match ds with
  | [] => (acc, n)
  | d :: r =>
    (let elig := startsWith d.dn "_lean0." && !(irStrMem d.dn paps) && strEq (irExtSym d) "";
     let bs := irPsB d.dps (if elig then irConsB bt d.dbody [] else []) elig d.dn fs 0;
     let k := hsKey d.dn;
     irBStep bt paps fs r (acc.set! k ((d.dn, bs) :: acc[k]!)) (n + irBCount bs))

partial def irBIter (bt : Array (List (String × List Bool))) (paps : List String) (ds : List IRD) (n : Nat) : Array (List (String × List Bool)) :=
  match irBStep bt paps (irTailD bt ds []) ds (Array.replicate hsSize []) 0 with
  | (bt2, n2) => if natEq n2 n then bt2 else irBIter bt2 paps ds n2

def icGetB (t : Array (List (String × List Bool))) (k : Nat) : List (String × List Bool) := t[k]!

partial def irBInit (ds : List IRD) (acc : Array (List (String × List Bool))) : Array (List (String × List Bool)) :=
  match ds with
  | [] => acc
  | d :: r => (let k := hsKey d.dn; irBInit r (acc.set! k ((d.dn, irPsB d.dps [] true d.dn [] 0) :: acc[k]!)))

def irBorrowTable (ds : List IRD) : Array (List (String × List Bool)) :=
  irBIter (irBInit ds (Array.replicate hsSize [])) (irPapsD ds ["main"]) ds 999999999

-- v3.6 換成 Init 的函式：依 IR 簽名記下每個參數是否借用（'o' 以外都不消耗）
partial def irSigBs (sig : String) (i : Nat) : List Bool :=
  if strLen sig <= i || natEq (strByte sig i) 62 then [] else (!(natEq (strByte sig i) 111)) :: irSigBs sig (i + 1)

partial def irBtAdd (bt : Array (List (String × List Bool))) (rp : List (String × String)) : Array (List (String × List Bool)) :=
  match rp with
  | [] => bt
  | (n, sg) :: r => (let k := hsKey n; irBtAdd (bt.set! k ((n, irSigBs sg 0) :: icGetB bt k)) r)

-- 第一個錯誤（降階時以 #err: 名稱的 fap 標記）
mutual
partial def irErrB (b : IB) : String :=
  match b with
  | IB.vdecl _ _ e r => (match e with
    | IX.fap f _ => if startsWith f "#err:" then strSub f 5 (strLen f) else irErrB r
    | _ => irErrB r)
  | IB.jdecl _ _ v r => (let a := irErrB v; if strEq a "" then irErrB r else a)
  | IB.cse _ alts => irErrA alts
  | IB.inc _ r => irErrB r
  | IB.dec _ r => irErrB r
  | _ => ""

partial def irErrA (alts : IAL) : String :=
  match alts with
  | IAL.nil => ""
  | IAL.cons _ _ _ _ b r => (let a := irErrB b; if strEq a "" then irErrA r else a)
end

-- IB／IX → OV（Lean.Compiler.IR.Basic 的建構子編號）
def irTy (t : Nat) : OV := OV.sc t

def irArgOV (x : Nat) : OV := if natEq x 0 then OV.sc 1 else OV.ctor 0 (olList [OV.sc x]) ByteArray.empty

partial def irArgsL (xs : List Nat) : List OV :=
  match xs with
  | [] => []
  | x :: r => irArgOV x :: irArgsL r

def irArgsOV (xs : List Nat) : OV := OV.arr (olList (irArgsL xs))

def irNmOV (s : String) : OV := (olName s).nv

def irCtorInfoOV (nm : String) (cidx sz : Nat) : OV := OV.ctor 0 (olList [irNmOV nm, OV.sc cidx, OV.sc sz, OV.sc 0, OV.sc 0]) ByteArray.empty

def irXOV (e : IX) : OV :=
  match e with
  | IX.fap f as => OV.ctor 6 (olList [irNmOV f, irArgsOV as]) ByteArray.empty
  | IX.pap f as => OV.ctor 7 (olList [irNmOV f, irArgsOV as]) ByteArray.empty
  | IX.ap x as => OV.ctor 8 (olList [OV.sc x, irArgsOV as]) ByteArray.empty
  | IX.ctor nm ci as => OV.ctor 0 (olList [irCtorInfoOV nm ci (List.length as), irArgsOV as]) ByteArray.empty
  | IX.proj i x => OV.ctor 3 (olList [OV.sc i, OV.sc x]) ByteArray.empty
  | IX.lnat m => OV.ctor 11 (olList [OV.ctor 0 (olList [OV.sc m]) ByteArray.empty]) ByteArray.empty
  | IX.lstr s => OV.ctor 11 (olList [OV.ctor 1 (olList [OV.str s]) ByteArray.empty]) ByteArray.empty
  | IX.box ty x => OV.ctor 9 (olList [irTy ty, OV.sc x]) ByteArray.empty
  | IX.unbox x => OV.ctor 10 (olList [OV.sc x]) ByteArray.empty

mutual
partial def irBOV (b : IB) : OV :=
  match b with
  | IB.vdecl x ty e r => OV.ctor 0 (olList [OV.sc x, irTy ty, irXOV e, irBOV r]) ByteArray.empty
  | IB.jdecl j p v r => OV.ctor 1 (olList [OV.sc j, OV.arr (olList [OV.ctor 0 (olList [OV.sc p, irTy 8]) (olBytes [0])]), irBOV v, irBOV r]) ByteArray.empty
  | IB.cse x alts => OV.ctor 9 (olList [irNmOV "_lean0", OV.sc x, irTy 8, OV.arr (olList (irAOV alts))]) ByteArray.empty
  | IB.ret x => OV.ctor 10 (olList [irArgOV x]) ByteArray.empty
  | IB.jmp j x => OV.ctor 11 (olList [OV.sc j, irArgsOV [x]]) ByteArray.empty
  | IB.inc x r => OV.ctor 6 (olList [OV.sc x, OV.sc 1, irBOV r]) (olBytes [1, 0])
  | IB.dec x r => OV.ctor 7 (olList [OV.sc x, OV.sc 1, irBOV r]) (olBytes [1, 0])
  | IB.unreach => OV.sc 12

partial def irAOV (alts : IAL) : List OV :=
  match alts with
  | IAL.nil => []
  | IAL.cons cn ci sz d b r =>
    (if d then OV.ctor 1 (olList [irBOV b]) ByteArray.empty
     else OV.ctor 0 (olList [irCtorInfoOV cn ci sz, irBOV b]) ByteArray.empty) :: irAOV r
end

partial def irParamsOV (ps : List (Nat × Nat)) (bs : List Bool) : List OV :=
  match ps with
  | [] => []
  | (x, t) :: r => OV.ctor 0 (olList [OV.sc x, irTy t]) (olBytes [if irNth bs 0 then 1 else 0]) :: irParamsOV r (List.drop 1 bs)

def irDeclOV (bt : Array (List (String × List Bool))) (d : IRD) : OV :=
  if !(strEq (irExtSym d) "") then
    OV.ctor 1 (olList [irNmOV d.dn, OV.arr (olList (irParamsOV d.dps [])), irTy 8,
      kListOV [OV.ctor 2 (olList [irNmOV "all", OV.str (irExtSym d)]) ByteArray.empty]]) ByteArray.empty
  else OV.ctor 0 (olList [irNmOV d.dn, OV.arr (olList (irParamsOV d.dps (irBorrows bt d.dn))), irTy 7, irBOV d.dbody,
    OV.ctor 0 (olList [OV.sc 0, OV.sc d.dmax, OV.sc d.dmax]) ByteArray.empty]) ByteArray.empty

-- lean0 宣告 → IR 宣告
partial def irParamEnv (ps : SL) (i : Nat) (env : List (String × Nat)) : List (String × Nat) :=
  match ps with
  | SL.nil => env
  | SL.cons p r => irParamEnv r (i + 1) ((p, i) :: env)

partial def irParamTys (k : Nat) (i : Nat) : List (Nat × Nat) :=
  if natEq k 0 then [] else (i, 8) :: irParamTys (k - 1) (i + 1)

def irFn (c : IRC) (nm : String) (ps : SL) (body : Expr) : IRD :=
  (let np := slLen ps;
   let np2 := if natEq np 0 then 1 else np;
   let r := irE c (irParamEnv ps 1 []) (np2 + 1) body true (fun v m => IBR.mk (IB.ret v) m);
   IRD.mk (irNmL nm) (irParamTys np2 1) r.ib r.nx)

-- v3.5 @[extern "c"] 的宣告：寫成 IR 的 Decl.extern（參數都是自有的 tobj，回傳 tobj），
-- C 端以 lean.h 的 ABI 實作（runtime/lean0_ffi.h 定義 LEAN0_FFI_LEAN_H 時對應到 lean.h）。
-- 內部用主體 `let _ := "#ext:c"; unreachable` 標記，輸出時換成 extern 宣告。
-- ExternAttrData 只有 entries 一個欄位，執行期表示就是 List ExternEntry 本身（[standard `all "c"]）。
def irExtD (nm : String) (ps : SL) (f : String) : IRD :=
  (let np := slLen ps;
   let np2 := if natEq np 0 then 1 else np;
   IRD.mk (irNmL nm) (irParamTys np2 1) (IB.vdecl (np2 + 1) 8 (IX.lstr f) IB.unreach) (np2 + 1))

partial def irDecls (c : IRC) (ds : DL) : List IRD :=
  match ds with
  | DL.nil => []
  | DL.cons d r => (match d with
    | Decl.funcD nm ps _ _ body => (match body with
      | Expr.call f _ => if startsWith f "#ext:" then irExtD nm ps f :: irDecls c r else irFn c nm ps body :: irDecls c r
      | _ => irFn c nm ps body :: irDecls c r)
    | Decl.lamD nm caps ps body => irFn c nm (slAppend caps ps) body :: irDecls c r
    | _ => irDecls c r)

-- 手寫的輔助宣告（需要 proj／ap／case 於 IO 結果，lean0 原始碼寫不出來）
def irPrintD (nm : String) (getter : String) (nl : Bool) : IRD :=
  if nl then
    IRD.mk (irNmL nm) [(1, 8)] (IB.vdecl 2 7 (IX.lstr "\n") (IB.inc 1 (IB.vdecl 3 7 (IX.fap "String.append" [1, 2])
      (IB.vdecl 4 8 (IX.fap (irNmL (if strEq getter "IO.getStdout" then "IO.print" else "IO.eprint")) [3]) (IB.ret 4))))) 4
  else
    IRD.mk (irNmL nm) [(1, 8)] (IB.vdecl 2 7 (IX.fap getter [0]) (IB.vdecl 3 7 (IX.proj 4 2) (IB.inc 3 (IB.inc 1
      (IB.vdecl 4 7 (IX.ap 3 [1, 0]) (IB.vdecl 5 8 (IX.lnat 0) (IB.ret 5))))))) 5

-- for x in e：e 是 List 時原樣、Array 時轉成 List（Array 物件落到預設分支）
def irForInD : IRD :=
  IRD.mk (irNmL "forInL") [(1, 8)] (IB.cse 1 (IAL.cons "List.nil" 0 0 false (IB.inc 1 (IB.ret 1))
    (IAL.cons "List.cons" 1 2 false (IB.inc 1 (IB.ret 1))
      (IAL.cons "_" 0 0 true (IB.inc 1 (IB.vdecl 2 8 (IX.fap "Array.toList" [0, 1]) (IB.ret 2))) IAL.nil)))) 2

def irReadFileD : IRD :=
  IRD.mk (irNmL "IO.FS.readFile") [(1, 8)] (IB.vdecl 2 7 (IX.fap "IO.FS.readFile" [1, 0]) (IB.cse 2
    (IAL.cons "EST.Out.ok" 0 1 false (IB.vdecl 3 8 (IX.proj 0 2) (IB.inc 3 (IB.ret 3)))
      (IAL.cons "EST.Out.error" 1 1 false (IB.vdecl 4 7 (IX.lstr "") (IB.ret 4)) IAL.nil)))) 4

-- 位元組直接寫到標準輸出（Stream.write 是欄位 2）
def irStdoutBytesD : IRD :=
  IRD.mk (irNmL "IO.stdoutBytes") [(1, 8)] (IB.vdecl 2 7 (IX.fap "IO.getStdout" [0]) (IB.vdecl 3 7 (IX.proj 2 2)
    (IB.vdecl 4 7 (IX.ap 3 [1, 0]) (IB.vdecl 5 8 (IX.lnat 0) (IB.ret 5))))) 5

def irHandDecls : List IRD :=
  [irStdoutBytesD, irPrintD "IO.print" "IO.getStdout" false, irPrintD "IO.eprint" "IO.getStderr" false,
   irPrintD "IO.println" "IO.getStdout" true, irPrintD "IO.eprintln" "IO.getStderr" true,
   irForInD, irReadFileD]

-- 以 lean0 原始碼寫的內建函式（Init. 開頭的名稱直接呼叫 Lean 的外部函式）
def irPreludeSrc : String :=
"def ir_natEq (a : Nat) (b : Nat) : Bool := Init.Nat.decEq a b\n" ++
"def ir_strEq (a : String) (b : String) : Bool := Init.String.decEq a b\n" ++
"def ir_strLen (s : String) : Nat := Init.String.utf8ByteSize s\n" ++
"def ir_strByte (s : String) (i : Nat) : Nat := if i < Init.String.utf8ByteSize s then Init.String.getUTF8Byte s i else 0\n" ++
"def ir_strSub (s : String) (i : Nat) (j : Nat) : String := irStrSub s i (if Init.String.utf8ByteSize s < j then Init.String.utf8ByteSize s else j)\n" ++
"def irStrSub (s : String) (i : Nat) (j : Nat) : String := if i < j then Init.String.Pos.Raw.extract s i j else \"\"\n" ++
"def ir_natToStr (n : Nat) : String := Init.Nat.reprFast n\n" ++
"def ir_byteStr (b : Nat) : String := Init.String.singleton (Init.Char.ofNat b)\n" ++
"def ir_utf8Str (n : Nat) : String := Init.String.singleton (Init.Char.ofNat n)\n" ++
"def ir_strConcat (xs : List String) : String := irStrConcat xs \"\"\n" ++
"def irStrConcat (xs : List String) (acc : String) : String :=\n  match xs with\n  | List.nil => acc\n  | List.cons h t => irStrConcat t (acc ++ h)\n" ++
"def ir_arrEmpty : Nat := Init.Array.mkEmpty 0\n" ++
"def ir_arrPush (a : Nat) (x : Nat) : Nat := Init.Array.push a x\n" ++
"def ir_arrSize (a : Nat) : Nat := Init.Array.size a\n" ++
"def ir_arrGet (a : Nat) (i : Nat) : Nat := if i < Init.Array.size a then Init.Array.get!Internal 0 a i else 0\n" ++
"def ir_arrSet (a : Nat) (i : Nat) (x : Nat) : Nat := if i < Init.Array.size a then Init.Array.set! a i x else a\n" ++
"def ir_arrPop (a : Nat) : Nat := Init.Array.pop a\n" ++
"def ir_arrToList (a : Nat) : Nat := Init.Array.toList a\n" ++
"def irDriver (args : List String) : Nat := irEmit (irOutArg args) (compileBin (IO.FS.readFile (irLast args \"\")) (irDeps (irStripO args)) (ir_sysEnvStr \"LEAN0_OPTS\"))\n" ++
"def irEmit (o : String) (b : Nat) : Nat := if ir_strEq o \"\" then IO.stdoutBytes b else ir_baWrite o b\n" ++
"partial def irOutArg (xs : List String) : String :=\n" ++
"  match xs with\n" ++
"  | List.nil => \"\"\n" ++
"  | List.cons a t => if ir_strEq a \"-o\" then irFirst t else irOutArg t\n" ++
"def irFirst (xs : List String) : String :=\n" ++
"  match xs with\n" ++
"  | List.nil => \"\"\n" ++
"  | List.cons a _ => a\n" ++
"partial def irStripO (xs : List String) : List String :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons a t => if ir_strEq a \"-o\" then irStripO (irRest t) else List.cons a (irStripO t)\n" ++
"def irRest (xs : List String) : List String :=\n" ++
"  match xs with\n" ++
"  | List.nil => List.nil\n" ++
"  | List.cons _ t => t\n" ++
"partial def irLast (xs : List String) (d : String) : String :=\n" ++
"  match xs with\n" ++
"  | List.nil => d\n" ++
"  | List.cons h t => irLast t h\n" ++
"def irDeps (args : List String) : String := irDeps2 args\n" ++
"partial def irDeps2 (xs : List String) : String :=\n" ++
"  match xs with\n" ++
"  | List.nil => \"\"\n" ++
"  | List.cons a t => (match t with\n" ++
"    | List.nil => \"\"\n" ++
"    | List.cons _ t2 => (match t2 with\n" ++
"      | List.nil => IO.FS.readFile a\n" ++
"      | List.cons _ _ => irDeps2 t))\n" ++
"def ir_strLt (a : String) (b : String) : Bool := irStrLtGo a b 0\n" ++
"partial def irStrLtGo (a : String) (b : String) (i : Nat) : Bool :=\n" ++
"  if ir_strLen a <= i then i < ir_strLen b else if ir_strLen b <= i then false\n" ++
"  else if ir_strByte a i == ir_strByte b i then irStrLtGo a b (i + 1) else ir_strByte a i < ir_strByte b i\n" ++
"def ir_hsKey (s : String) : Nat := irHsGo s 0 7 % 4096\n" ++
"partial def irHsGo (s : String) (i : Nat) (h : Nat) : Nat := if i < ir_strLen s then irHsGo s (i + 1) ((h * 31 + ir_strByte s i) % 1048573) else h\n" ++
"def ir_layoutPos (s : String) (p : Nat) : Nat := irLayGo s (if ir_strLen s < p then ir_strLen s else p) 0 1\n" ++
"partial def irLayGo (s : String) (i : Nat) (col : Nat) (blank : Nat) : Nat :=\n" ++
"  if i == 0 then col * 2 + blank\n" ++
"  else (let c := ir_strByte s (i - 1);\n" ++
"        if c == 10 then col * 2 + blank\n" ++
"        else irLayGo s (i - 1) (col + 1) (if c == 32 || c == 9 then blank else 0))\n" ++
"def ir_sysEnvHas (k : String) : Bool := irOptSome (Init.IO.getEnv k)\n" ++
"def ir_sysEnvStr (k : String) : String := irOptStr (Init.IO.getEnv k)\n" ++
"def irOptSome (o : Nat) : Bool :=\n" ++
"  match o with\n" ++
"  | Option.none => false\n" ++
"  | Option.some _ => true\n" ++
"def irOptStr (o : Nat) : String :=\n" ++
"  match o with\n" ++
"  | Option.none => \"\"\n" ++
"  | Option.some v => v\n" ++
"def ir_sysMonoNs (u : Nat) : Nat := Init.IO.monoNanosNow\n" ++
"def ir_strWrite (p : String) (s : String) : Nat := irUnit (Init.IO.FS.writeFile p s)\n" ++
"def ir_baWrite (p : String) (b : Nat) : Nat := irUnit (Init.IO.FS.writeBinFile p b)\n" ++
"def ir_baRead (p : String) : Nat := Init.IO.FS.readBinFile p\n" ++
"def irUnit (x : Nat) : Nat := 0\n" ++
"def ir_baEmpty : Nat := Init.ByteArray.emptyWithCapacity 0\n" ++
"def ir_baPush (a : Nat) (x : Nat) : Nat := Init.ByteArray.push a x\n" ++
"def ir_baSize (a : Nat) : Nat := Init.ByteArray.size a\n" ++
"def ir_baGet (a : Nat) (i : Nat) : Nat := Init.ByteArray.get! a i\n" ++
"def ir_baSet (a : Nat) (i : Nat) (x : Nat) : Nat := Init.ByteArray.set! a i x\n" ++
"def ir_baAppend (a : Nat) (b : Nat) : Nat := irBaAppGo a b 0 (ir_baSize b)\n" ++
"partial def irBaAppGo (a : Nat) (b : Nat) (i : Nat) (n : Nat) : Nat := if i < n then irBaAppGo (ir_baPush a (ir_baGet b i)) b (i + 1) n else a\n" ++
"def ir_baExtract (a : Nat) (s : Nat) (e : Nat) : Nat := Init.ByteArray.extract a s e\n" ++
"def ir_baOfStr (s : String) : Nat := Init.String.toUTF8 s\n" ++
"def ir_baToStr (a : Nat) : String := Init.String.fromUTF8! a\n" ++
"def ir_baEq (a : Nat) (b : Nat) : Bool := irBaEqGo a b 0 (ir_baSize a) && ir_baSize a == ir_baSize b\n" ++
"partial def irBaEqGo (a : Nat) (b : Nat) (i : Nat) (n : Nat) : Bool := if i < n then (ir_baGet a i == ir_baGet b i) && irBaEqGo a b (i + 1) n else true\n" ++
"def ir_uOfNat (bits : Nat) (n : Nat) : Nat := n &&& irUMask bits\n" ++
"def irUMask (bits : Nat) : Nat := Init.Nat.pow 2 bits - 1\n" ++
"def ir_uCast (x : Nat) : Nat := x\n" ++
"def ir_uArith (op : Nat) (bits : Nat) (a : Nat) (b : Nat) : Nat :=\n" ++
"  (let m := irUMask bits;\n" ++
"   let a2 := a &&& (Init.Nat.pow 2 64 - 1);\n" ++
"   let b2 := b &&& (Init.Nat.pow 2 64 - 1);\n" ++
"   if op == 0 then (a2 + b2) &&& m\n" ++
"   else if op == 1 then (a2 + (m + 1) - (b2 &&& m)) &&& m\n" ++
"   else if op == 2 then (a2 * b2) &&& m\n" ++
"   else if op == 3 then (if b2 == 0 then 0 else a2 / b2) &&& m\n" ++
"   else if op == 4 then (if b2 == 0 then a2 else a2 % b2) &&& m\n" ++
"   else if op == 5 then a2 &&& b2 &&& m\n" ++
"   else if op == 6 then (a2 ||| b2) &&& m\n" ++
"   else if op == 7 then (a2 ^^^ b2) &&& m\n" ++
"   else if op == 8 then (a2 <<< (b2 % bits)) &&& m\n" ++
"   else if op == 9 then (a2 >>> (b2 % bits)) &&& m\n" ++
"   else 0)\n" ++
"def ir_iOfNat (n : Nat) : Nat := Init.Int.ofNat n\n" ++
"def ir_iNeg (z : Nat) : Nat := Init.Int.neg z\n" ++
"def ir_iToNat (z : Nat) : Nat := Init.Int.toNat z\n" ++
"def ir_iNatAbs (z : Nat) : Nat := Init.Int.natAbs z\n" ++
"def ir_iToStr (z : Nat) : String := if Init.Int.decLt z 0 then \"-\" ++ ir_natToStr (Init.Int.natAbs z) else ir_natToStr z\n" ++
"def ir_iCmp (op : Nat) (a : Nat) (b : Nat) : Bool := if op == 0 then Init.Int.decLt a b else if op == 1 then Init.Int.decLe a b else Init.Int.decEq a b\n" ++
"def ir_iArith (op : Nat) (a : Nat) (b : Nat) : Nat :=\n" ++
"  if op == 0 then Init.Int.add a b else if op == 1 then Init.Int.sub a b else if op == 2 then Init.Int.mul a b\n" ++
"  else if Init.Int.decEq b 0 then (if op == 3 then 0 else a)\n" ++
"  else if op == 3 then Init.Int.ediv a b else Init.Int.emod a b\n" ++
"def ir_fArith (op : Nat) (a : Nat) (b : Nat) : Nat :=\n" ++
"  if op == 0 then Init.Float.add a b else if op == 1 then Init.Float.sub a b else if op == 2 then Init.Float.mul a b else Init.Float.div a b\n" ++
"def ir_fCmp (op : Nat) (a : Nat) (b : Nat) : Bool :=\n" ++
"  if op == 0 then Init.Float.decLt a b else if op == 1 then Init.Float.decLe a b else Init.Float.beq a b\n" ++
"def ir_fNeg (a : Nat) : Nat := Init.Float.neg a\n" ++
"def ir_fAbs (a : Nat) : Nat := Init.Float.abs a\n" ++
"def ir_fSqrt (a : Nat) : Nat := Init.Float.sqrt a\n" ++
"def ir_fFloor (a : Nat) : Nat := Init.Float.floor a\n" ++
"def ir_fCeil (a : Nat) : Nat := Init.Float.ceil a\n" ++
"def ir_fRound (a : Nat) : Nat := Init.Float.round a\n" ++
"def ir_fExp (a : Nat) : Nat := Init.Float.exp a\n" ++
"def ir_fLog (a : Nat) : Nat := Init.Float.log a\n" ++
"def ir_fSin (a : Nat) : Nat := Init.Float.sin a\n" ++
"def ir_fCos (a : Nat) : Nat := Init.Float.cos a\n" ++
"def ir_fPow (a : Nat) (b : Nat) : Nat := Init.Float.pow a b\n" ++
"def ir_fOfNat (n : Nat) : Nat := Init.Float.ofNat n\n" ++
"def ir_fToStr (a : Nat) : String := Init.Float.toString a\n" ++
"def ir_fToU64 (a : Nat) : Nat := Init.UInt64.toNat (Init.Float.toUInt64 a)\n" ++
"partial def irDSkip (d : String) (i : Nat) : Nat :=\n" ++
"  (let c := ir_strByte d i;\n" ++
"   if c == 80 then irDSkip d (irDSkip d (i + 1))\n" ++
"   else if c == 76 || c == 65 || c == 79 then irDSkip d (i + 1)\n" ++
"   else i + 1)\n" ++
"def ir_showD (d : String) (a : Nat) : String := irShowAt d 0 a\n" ++
"partial def irShowAt (d : String) (i : Nat) (a : Nat) : String :=\n" ++
"  (let c := ir_strByte d i;\n" ++
"   if c == 78 then ir_natToStr a\n" ++
"   else if c == 66 then (if a == 0 then \"false\" else \"true\")\n" ++
"   else if c == 83 then a\n" ++
"   else if c == 67 then ir_utf8Str a\n" ++
"   else if c == 85 then \"()\"\n" ++
"   else if c == 70 then ir_fToStr a\n" ++
"   else if c == 73 then ir_iToStr a\n" ++
"   else if c == 80 then irShowP d i a\n" ++
"   else if c == 76 then \"[\" ++ irShowL d (i + 1) a true ++ \"]\"\n" ++
"   else if c == 65 then \"#[\" ++ irShowL d (i + 1) (ir_arrToList a) true ++ \"]\"\n" ++
"   else if c == 79 then irShowO d i a\n" ++
"   else if c == 89 then \"[\" ++ irShowY a 0 (ir_baSize a) ++ \"]\"\n" ++
"   else \"\")\n" ++
"def irShowP (d : String) (i : Nat) (a : Nat) : String :=\n" ++
"  match a with\n" ++
"  | Prod.mk x y => \"(\" ++ irShowAt d (i + 1) x ++ \", \" ++ irShowAt d (irDSkip d (i + 1)) y ++ \")\"\n" ++
"def irShowO (d : String) (i : Nat) (a : Nat) : String :=\n" ++
"  match a with\n" ++
"  | Option.none => \"none\"\n" ++
"  | Option.some x => \"(some \" ++ irShowAt d (i + 1) x ++ \")\"\n" ++
"partial def irShowL (d : String) (i : Nat) (xs : Nat) (first : Bool) : String :=\n" ++
"  match xs with\n" ++
"  | List.nil => \"\"\n" ++
"  | List.cons h t => (if first then \"\" else \", \") ++ irShowAt d i h ++ irShowL d i t false\n" ++
"partial def irShowY (a : Nat) (i : Nat) (n : Nat) : String :=\n" ++
"  if i < n then (if i == 0 then \"\" else \", \") ++ ir_natToStr (ir_baGet a i) ++ irShowY a (i + 1) n else \"\"\n" ++
"def ir_eqD (d : String) (a : Nat) (b : Nat) : Bool := irEqAt d 0 a b\n" ++
"partial def irEqAt (d : String) (i : Nat) (a : Nat) (b : Nat) : Bool :=\n" ++
"  (let c := ir_strByte d i;\n" ++
"   if c == 78 || c == 66 || c == 67 then a == b\n" ++
"   else if c == 83 then ir_strEq a b\n" ++
"   else if c == 85 then true\n" ++
"   else if c == 73 then Init.Int.decEq a b\n" ++
"   else if c == 70 then Init.Float.beq a b\n" ++
"   else if c == 89 then ir_baEq a b\n" ++
"   else if c == 80 then irEqP d i a b\n" ++
"   else if c == 76 then irEqL d (i + 1) a b\n" ++
"   else if c == 65 then ir_arrSize a == ir_arrSize b && irEqL d (i + 1) (ir_arrToList a) (ir_arrToList b)\n" ++
"   else if c == 79 then irEqO d i a b\n" ++
"   else a == b)\n" ++
"def irEqP (d : String) (i : Nat) (a : Nat) (b : Nat) : Bool :=\n" ++
"  match a with\n" ++
"  | Prod.mk a1 a2 => (match b with\n" ++
"    | Prod.mk b1 b2 => irEqAt d (i + 1) a1 b1 && irEqAt d (irDSkip d (i + 1)) a2 b2)\n" ++
"def irEqO (d : String) (i : Nat) (a : Nat) (b : Nat) : Bool :=\n" ++
"  match a with\n" ++
"  | Option.none => (match b with\n" ++
"    | Option.none => true\n" ++
"    | Option.some _ => false)\n" ++
"  | Option.some x => (match b with\n" ++
"    | Option.none => false\n" ++
"    | Option.some y => irEqAt d (i + 1) x y)\n" ++
"partial def irEqL (d : String) (i : Nat) (a : Nat) (b : Nat) : Bool :=\n" ++
"  match a with\n" ++
"  | List.nil => (match b with\n" ++
"    | List.nil => true\n" ++
"    | List.cons _ _ => false)\n" ++
"  | List.cons x xs => (match b with\n" ++
"    | List.nil => false\n" ++
"    | List.cons y ys => irEqAt d i x y && irEqL d i xs ys)\n"

-- main 的包裝：main (w : void) 或 main (args : List String) (w : void)，回傳 EST.Out.ok
def irMainD (c : IRC) : List IRD :=
  if natEq (fnArity c.ids "main") 0 then
    (if natEq (fnArity c.ids "compile") 4 then
      [IRD.mk "main" [(1, 8), (2, 13)] (IB.inc 1 (IB.vdecl 3 8 (IX.fap (irNmL "irDriver") [1])
        (IB.vdecl 4 8 (IX.lnat 0) (IB.vdecl 5 7 (IX.ctor "EST.Out.ok" 0 [4]) (IB.ret 5))))) 5]
     else [])
  else if natEq (fnArity c.ids "main") 1 then
    (let tail := IB.vdecl 4 8 (IX.lnat 0) (IB.vdecl 5 7 (IX.ctor "EST.Out.ok" 0 [4]) (IB.ret 5));
     [IRD.mk "main" [(1, 13)] (IB.vdecl 2 8 (IX.fap (irNmL "main") [0])
       (if mainUnit c.ids then tail
        else IB.inc 2 (IB.vdecl 3 8 (IX.fap (irNmL "ir_natToStr") [2]) (IB.inc 3 (IB.vdecl 6 8 (IX.fap (irNmL "IO.println") [3]) tail))))) 6])
  else
    [IRD.mk "main" [(1, 8), (2, 13)] (IB.inc 1 (IB.vdecl 3 8 (IX.fap (irNmL "main") [1])
      (if mainUnit c.ids then IB.vdecl 4 8 (IX.lnat 0) (IB.vdecl 5 7 (IX.ctor "EST.Out.ok" 0 [4]) (IB.ret 5))
       else IB.inc 3 (IB.vdecl 5 7 (IX.ctor "EST.Out.ok" 0 [3]) (IB.ret 5))))) 5]


-- 只保留從 main 可達的 IR 宣告（prelude 裡用到不支援原語的函式若沒被用到就不報錯）
mutual
partial def irRefsB (b : IB) (acc : List String) : List String :=
  match b with
  | IB.vdecl _ _ e r => (match e with
    | IX.fap f _ => irRefsB r (f :: acc)
    | IX.pap f _ => irRefsB r (f :: acc)
    | _ => irRefsB r acc)
  | IB.jdecl _ _ v r => irRefsB r (irRefsB v acc)
  | IB.cse _ alts => irRefsA alts acc
  | IB.inc _ r => irRefsB r acc
  | IB.dec _ r => irRefsB r acc
  | _ => acc

partial def irRefsA (alts : IAL) (acc : List String) : List String :=
  match alts with
  | IAL.nil => acc
  | IAL.cons _ _ _ _ b r => irRefsA r (irRefsB b acc)
end

partial def irFindD (ds : List IRD) (n : String) : List IRD :=
  match ds with
  | [] => []
  | d :: r => if strEq d.dn n then [d] else irFindD r n

partial def irHasS (xs : List String) (x : String) : Bool :=
  match xs with
  | [] => false
  | y :: r => strEq x y || irHasS r x

partial def irReachGo (ds : List IRD) (work : List String) (seen : List String) (out : List IRD) : List IRD :=
  match work with
  | [] => List.reverse out
  | w :: r => if irHasS seen w then irReachGo ds r seen out
    else (match irFindD ds w with
      | [] => irReachGo ds r (w :: seen) out
      | d :: _ => irReachGo ds (irRefsB d.dbody r) (w :: seen) (d :: out))

partial def irDeclsErr (ds : List IRD) : String :=
  match ds with
  | [] => ""
  | d :: r => (let a := irErrB d.dbody; if strEq a "" then irDeclsErr r else d.dn ++ "：" ++ a)

partial def irDeclsOV (bt : Array (List (String × List Bool))) (ds : List IRD) : List OV :=
  match ds with
  | [] => []
  | d :: r => irDeclOV bt d :: irDeclsOV bt r

-- v3.2 宣告依 Name.quickLt（先比雜湊，相同再比名稱）排序：真 Lean 對匯入模組的 IR 是二分搜尋，
-- 沒排序就找不到（Lean 的 IR 直譯器會說 unknown declaration）
def irKeyLe (a b : Nat × IRD) : Bool :=
  match a with
  | (ha, da) => (match b with
    | (hb, db) => ha < hb || (natEq ha hb && !(db.dn < da.dn)))

partial def irMergeK (xs ys : List (Nat × IRD)) : List (Nat × IRD) :=
  match xs with
  | [] => ys
  | x :: xr => (match ys with
    | [] => xs
    | y :: yr => if irKeyLe x y then x :: irMergeK xr ys else y :: irMergeK xs yr)

partial def irSortK (xs : List (Nat × IRD)) : List (Nat × IRD) :=
  (let n := xs.length;
   if n < 2 then xs else irMergeK (irSortK (xs.take (n / 2))) (irSortK (xs.drop (n / 2))))

partial def irKeyD (ds : List IRD) : List (Nat × IRD) :=
  match ds with
  | [] => []
  | d :: r => ((olName d.dn).nh.toNat, d) :: irKeyD r

partial def irUnKey (xs : List (Nat × IRD)) : List IRD :=
  match xs with
  | [] => []
  | (_, d) :: r => d :: irUnKey r

def irSortDecls (ds : List IRD) : List IRD := irUnKey (irSortK (irKeyD ds))

-- v3.3 IR 宣告的名稱放進 ModuleData.extraConstNames：真 Lean 靠 const2ModIdx 找宣告所在的模組，
-- 沒有常數（ConstantInfo）的輔助宣告就是放在這裡（和 Lean 自己的 _boxed、_lam 等相同）
partial def irDeclNamesOV (ds : List IRD) : List OV :=
  match ds with
  | [] => []
  | d :: r => irNmOV d.dn :: irDeclNamesOV r

-- 整個程式（已 lift 的 DL）→ .olean 位元組；錯誤時回傳 "#error ..." 文字的位元組
partial def irRCDs (bt : Array (List (String × List Bool))) (ds : List IRD) : List IRD :=
  match ds with
  | [] => []
  | d :: r => irRCD bt d :: irRCDs bt r

-- v3.3 LCNF 的 impure 簽名（Lean.Compiler.LCNF.impureSigExt）：真 Lean 的 #eval 編譯呼叫端時要查被呼叫者的
-- 參數型別與借用旗標。Signature { name, levelParams, type（回傳的 IR 型別）, params, safe }，
-- Param { fvarId, binderName, type, borrow }；IR 型別寫成常數 obj／tobj／tagged／lcVoid。
def kIRTyE (t : Nat) : KE :=
  if t == 7 then kConst "obj" else if t == 8 then kConst "tobj" else if t == 13 then kConst "lcVoid" else if t == 6 then kConst "lcErased"
  else if t == 1 then kConst "UInt8" else kConst "tagged"

partial def kSigParams (ps : List (Nat × Nat)) (bs : List Bool) (i : Nat) : List OV :=
  match ps with
  | [] => []
  | (_, t) :: r => OV.ctor 0 (olList [(olNameNum (olNameStr olNameAnon "_uniq") i).nv, (olNameNum (olNameStr olNameAnon "x") i).nv, (kIRTyE t).kv])
      (olBytes [if irNth bs 0 then 1 else 0]) :: kSigParams r (List.drop 1 bs) (i + 1)

-- 回傳型別：main 回傳 EST.Out 物件（obj），匯出的函式可能回傳 box 過的純量（tobj）
def kSigOV (bt : Array (List (String × List Bool))) (d : IRD) : OV :=
  OV.ctor 0 (olList [irNmOV d.dn, OV.sc 0, (kConst (if strEq d.dn "main" then "obj" else "tobj")).kv,
    OV.arr (olList (kSigParams d.dps (irBorrows bt d.dn) 1))]) (olBytes [1])

partial def kSigsOV (bt : Array (List (String × List Bool))) (ds : List IRD) (keep : List String) : List OV :=
  match ds with
  | [] => []
  | d :: r => if kIn keep d.dn then kSigOV bt d :: kSigsOV bt r keep else kSigsOV bt r keep

-- v3.3 IR 的 main 包裝有幾個參數（0 表示沒有 main）
partial def irMainParams (ds : List IRD) : Nat :=
  match ds with
  | [] => 0
  | d :: r => if strEq d.dn "main" then d.dps.length else irMainParams r

-- v3.3 匯出函式的別名宣告：foo x1 … xn := _lean0.foo x1 … xn（常數名稱就是使用者寫的名稱）
partial def kAliasPs (i n : Nat) : List (Nat × Nat) := if i > n then [] else (i, 8) :: kAliasPs (i + 1) n

partial def kRange1 (i n : Nat) : List Nat := if i > n then [] else i :: kRange1 (i + 1) n

partial def kErasedPs (i n : Nat) : List (Nat × Nat) := if i > n then [] else (i, 6) :: kErasedPs (i + 1) n

-- v3.5 型別參數在前面（◾，不傳給 lean0 的函式）
def kAliasD (x : KX) : IRD :=
  (let g := x.xg;
   let n := kTyLLen x.xps;
   IRD.mk x.xn (kErasedPs 1 g ++ kAliasPs (g + 1) (g + n)) (IB.vdecl (g + n + 1) 8 (IX.fap (irNmL x.xn) (kRange1 (g + 1) (g + n))) (IB.ret (g + n + 1))) (g + n + 1))

partial def kHasD (ds : List IRD) (nm : String) (n : Nat) : Bool :=
  match ds with
  | [] => false
  | d :: r => (strEq d.dn nm && d.dps.length == n) || kHasD r nm n

-- 只匯出確實產生了 IR、參數個數相符的函式
partial def kXsHave (ds : List IRD) (xs : List KX) : List KX :=
  match xs with
  | [] => []
  | x :: r => if kHasD ds (irNmL x.xn) (kTyLLen x.xps) then x :: kXsHave ds r else kXsHave ds r

def kXNames (xs : List KX) : List String := xs.map (fun x => x.xn)

def kXConst (x : KX) : OV := x.xk

partial def irDropNames (ds : List IRD) (ns : List String) : List IRD :=
  match ds with
  | [] => []
  | d :: r => if kIn ns d.dn then irDropNames r ns else d :: irDropNames r ns

def irOlean (modName : String) (rp : List (String × String)) (prog : DL) (xs0 : List KX) (ics : List (String × OV)) (iex : List OV) : ByteArray :=
  (let all := appendDL prog (parseSrc (lexFrom irPreludeSrc 0));
   let c := IRC.mk (withIdx all) rp;
   let base := irDecls c all ++ irHandDecls ++ irMainD c;
   let xs := kXsHave base xs0;
   let ds0 := irReachGo (base ++ xs.map kAliasD) ("main" :: kXNames xs) [] [];
   let bt := irBtAdd (irBorrowTable ds0) rp;
   let ds := irRCDs bt ds0;
   let err := irDeclsErr ds;
   if strEq err "" then (let sds := irSortDecls ds;
      let mp := irMainParams sds;
      let cnl := (if mp == 0 then [] else ["main"]) ++ kXNames xs;
      let cs := (if mp == 0 then [] else [kMainConst mp]) ++ xs.map kXConst;
      let inl := ics.map (fun c => (match c with | (n, _) => n));
      let inc := ics.map (fun c => (match c with | (_, v) => v));
      olFile modName (olModuleDataK ((cnl ++ inl).map irNmOV) (cs ++ inc) (irDeclNamesOV (irDropNames sds cnl))
        ([olEntry "Lean.IR.declMapExt" (irDeclsOV bt sds), olEntry "Lean.Compiler.LCNF.impureSigExt" (kSigsOV bt sds cnl)] ++ iex)))
   else ("#error " ++ err ++ "\n").toUTF8)


def irErrBytes (s : String) : ByteArray := ("#error " ++ s ++ "\n").toUTF8

def compileExpIR (modName : String) (rp : List (String × String)) (ds0 : DL) : ByteArray :=
  (let ds := pruneProg ds0;
   match elabProgram ds with
   | SD.mk st out => (match st with
     | TSt.mk _ _ e _ => if strEq e "" then (let kr := kIndRes ds0; let is := kIndsOf ds0 false; irOlean modName rp (liftProg (balProg out)) (kExportsX is kr.ok (kr.out.map (fun c => (match c with | (n, _) => n))) ds0 false) kr.out (kCacheEntries is kr.ok)) else irErrBytes e))

-- v3.1 LEAN0_OPTS=--olean-ir=<Mod>：與 compileDL 相同的前段，最後輸出含 IR 的 .olean
def compileIR (lib : String) (modName : String) (ds0 : DL) : ByteArray :=
  if hasErrD ds0 then irErrBytes "syntax error"
  else if strEq (mutProgErr ds0) "" then
    (let rn := resolveNs ds0;
     let de := dupDeclErr rn (countDL (parseSrc (lexFrom preludeSrc 0)));
     if strEq de "" then compileExpIR modName (icReplace lib ds0) (desugarProg (expandAll rn)) else irErrBytes de)
  else irErrBytes (mutProgErr ds0)

-- v2.10 除錯：LEAN0_OPTS=--tokens 印出前處理（abbrev／let rec）之後的記號（行:欄 記號）
def tokDump1 (t : Tok) : String :=
  match t with
  | Tok.id s => s
  | Tok.num n => natToStr n
  | Tok.str s => "\"" ++ s ++ "\""
  | Tok.sym s => s
  | Tok.eof => "<eof>"

partial def tokDumpL (ts : TL) (off : Nat) : List String :=
  match ts with
  | TL.nil => []
  | TL.cons t p r => if p / 1048576 < off then tokDumpL r off
    else (natToStr (p / 1048576 - off + 1) ++ ":" ++ natToStr (p % 1048576 / 2) ++ " " ++ tokDump1 t ++ "\n") :: tokDumpL r off

def tokDump (src : String) : String :=
  strConcat (tokDumpL (letRecPass (abbrevPass (lexFrom (preludeSrc ++ src) 0))) (countNL preludeSrc 0 (strLen preludeSrc)))

-- v3.5 LEAN0_OPTS=--ffi-glue：真 Lean 的直譯器用 Lean 的名稱編碼（l_ 加上 Name.mangle）找 extern 宣告的原生實作，
-- 這裡為每個 @[extern "c"] 宣告產生轉接函式（含 _boxed 版本），與使用者的 C 檔（-DLEAN0_FFI_LEAN_H）一起編成
-- .so，交給 lean --load-dynlib。ruolean 直接用 extern 宣告裡的 C 名稱，不需要這個檔。
partial def mglHex (n : Nat) (k : Nat) : String := if natEq k 0 then "" else mglHex (n / 16) (k - 1) ++ hexDigit (n % 16)

def mglChar (c : Nat) : String :=
  if isLower c || isUpper c || isDigit c then byteStr c
  else if natEq c 95 then "__"
  else if c < 256 then "_x" ++ mglHex c 2
  else if c < 65536 then "_u" ++ mglHex c 4
  else "_U" ++ mglHex c 8

partial def mglGo (s : String) (i : Nat) (acc : String) : String :=
  if strLen s <= i then acc
  else (let b := strByte s i;
    if natEq b 46 then mglGo s (i + 1) (acc ++ "_")
    else if b < 128 then mglGo s (i + 1) (acc ++ mglChar b)
    else if b < 224 then mglGo s (i + 2) (acc ++ mglChar ((b % 32) * 64 + strByte s (i + 1) % 64))
    else if b < 240 then mglGo s (i + 3) (acc ++ mglChar ((b % 16) * 4096 + (strByte s (i + 1) % 64) * 64 + strByte s (i + 2) % 64))
    else mglGo s (i + 4) (acc ++ mglChar ((b % 8) * 262144 + (strByte s (i + 1) % 64) * 4096 + (strByte s (i + 2) % 64) * 64 + strByte s (i + 3) % 64)))

def leanMangle (s : String) : String := "l_" ++ mglGo s 0 ""

partial def glueArgs (i n : Nat) (ty : Bool) : String :=
  if n < i then "" else (if 1 < i then ", " else "") ++ (if ty then "lean_object *" else "") ++ "x" ++ natToStr i ++ glueArgs (i + 1) n ty

def glueOne (nm : String) (np : Nat) (c : String) : String :=
  (let n := if natEq np 0 then 1 else np;
   let m := leanMangle (irNmL nm);
   let ps := glueArgs 1 n true;
   let as := if natEq np 0 then "" else glueArgs 1 n false;
   "lean_object *" ++ c ++ "(" ++ (if natEq np 0 then "void" else ps) ++ ");\n" ++
   "LEAN_EXPORT lean_object *" ++ m ++ "(" ++ ps ++ ") { return " ++ c ++ "(" ++ as ++ "); }\n" ++
   "LEAN_EXPORT lean_object *" ++ m ++ "___boxed(" ++ ps ++ ") { return " ++ c ++ "(" ++ as ++ "); }\n")

partial def glueDecls (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => (match d with
    | Decl.funcD n ps _ _ body => (match body with
      | Expr.call f _ => (if startsWith f "#ext:" then glueOne n (slLen ps) (strSub f 5 (strLen f)) else "") ++ glueDecls r
      | _ => glueDecls r)
    | _ => glueDecls r)

def ffiGlue (src : String) : String :=
  "/* lean0 --ffi-glue：真 Lean（--load-dynlib）呼叫 @[extern] 宣告用的轉接函式 */\n#include <lean/lean.h>\n"
    ++ glueDecls (desugarProg (expandAll (resolveNs (parseSrc (lexFrom (preludeSrc ++ src) 0)))))

-- ============ 13. v3.7 依值型別核心（Elab I）：LEAN0_OPTS=--check=LIB ============
-- 讀真 Init 的 kernel 常數（型別、定義的值），把 `#check` 的項 elaborate 成依值型別的 Expr：
-- 隱式參數與 universe 用 metavariable，一階 unification（beta、delta、zeta、eta），
-- 最後照真 Lean 的 delaborator 印出 `e : T`（隱式參數、欄位記法、∀／→、常見記法、簽名格式）。

inductive QL where
  | zero
  | succ (l : QL)
  | max (a : QL) (b : QL)
  | imax (a : QL) (b : QL)
  | param (n : String)
  | mv (i : Nat)
  deriving Inhabited

inductive QLs where
  | nil
  | cons (h : QL) (t : QLs)
  deriving Inhabited

inductive QE where
  | bv (i : Nat)
  | fv (i : Nat)
  | mv (i : Nat)
  | sort (l : QL)
  | cn (n : String) (ls : QLs)
  | app (f : QE) (a : QE)
  | lam (n : String) (bi : Nat) (t : QE) (b : QE)
  | pi (n : String) (bi : Nat) (t : QE) (b : QE)
  | lit (n : Nat)
  | lstr (s : String)
  | lete (n : String) (t : QE) (v : QE) (b : QE)
  | proj (s : String) (i : Nat) (e : QE)
  deriving Inhabited

partial def qlsOf (ls : List QL) : QLs :=
  match ls with
  | [] => QLs.nil
  | l :: r => QLs.cons l (qlsOf r)

partial def qlsL (ls : QLs) : List QL :=
  match ls with
  | QLs.nil => []
  | QLs.cons l r => l :: qlsL r

-- ---- 讀 .olean 的 Level／Expr ----
partial def qlOf (fs : List OF) (a : Nat) : QL :=
  if a % 2 == 1 then QL.zero
  else
    (let t := ofTag fs a;
     if t == 1 then QL.succ (qlOf fs (ofFld fs a 0))
     else if t == 2 then QL.max (qlOf fs (ofFld fs a 0)) (qlOf fs (ofFld fs a 1))
     else if t == 3 then QL.imax (qlOf fs (ofFld fs a 0)) (qlOf fs (ofFld fs a 1))
     else if t == 4 then QL.param (ofName fs (ofFld fs a 0))
     else QL.zero)

def qLitOf (fs : List OF) (a : Nat) : QE :=
  (let l := ofFld fs a 0;
   if ofTag fs l == 0 then QE.lit (ofNat (ofFld fs l 0)) else QE.lstr (ofStr fs (ofFld fs l 0)))

partial def qeOf (fs : List OF) (a : Nat) : QE :=
  (let t := ofTag fs a;
   if t == 0 then QE.bv (ofNat (ofFld fs a 0))
   else if t == 3 then QE.sort (qlOf fs (ofFld fs a 0))
   else if t == 4 then QE.cn (ofName fs (ofFld fs a 0)) (qlsOf ((ofList fs (ofFld fs a 1)).map (fun l => qlOf fs l)))
   else if t == 5 then QE.app (qeOf fs (ofFld fs a 0)) (qeOf fs (ofFld fs a 1))
   else if t == 6 then QE.lam (ofName fs (ofFld fs a 0)) (ofScB fs a 8) (qeOf fs (ofFld fs a 1)) (qeOf fs (ofFld fs a 2))
   else if t == 7 then QE.pi (ofName fs (ofFld fs a 0) ++ (if ofTag fs (ofFld fs a 1) == 10 then "⁂" else "")) (ofScB fs a 8) (qeOf fs (ofFld fs a 1)) (qeOf fs (ofFld fs a 2))
   else if t == 8 then QE.lete (ofName fs (ofFld fs a 0) ++ (if ofScB fs a 8 != 0 then "⁑" else "")) (qeOf fs (ofFld fs a 1)) (qeOf fs (ofFld fs a 2)) (qeOf fs (ofFld fs a 3))
   else if t == 9 then qLitOf fs a
   else if t == 10 then qeOf fs (ofFld fs a 1)
   else if t == 11 then QE.proj (ofName fs (ofFld fs a 0)) (ofNat (ofFld fs a 1)) (qeOf fs (ofFld fs a 2))
   else QE.sort QL.zero)

-- v3.10：使用者檔案裡 elaborate 出來的常數（種類同 ConstantInfo：0 axiom 1 defn 2 thm 3 opaque）
structure QLD where
  ldn : String
  ldk : Nat
  ldps : List String
  ldt : QE
  ldv : QE
  deriving Inhabited

-- v3.12：結構遞迴的資訊（Lean.Elab.Structural.eqnInfoExt 的 EqnInfo）；qperm：0 = 變動，k+1 = 第 k 個固定參數
structure QSRI where
  qn : String
  qlps : List String
  qty : QE
  qval : QE
  qrp : Nat
  qnf : Nat
  qperm : List Nat
  qdeps : List (List Nat)
  deriving Inhabited

-- ---- 環境：Init 全部模組的常數，依 Name 雜湊分桶 ----
structure QIx where
  ih : Nat
  im : Nat
  ic : Nat
  deriving Inhabited

-- v3.15：simp 定理（從 .olean 解出或由 simp [h] 產生）
structure QSL where
  sk : List String
  sn : String
  sv : QE
  sp : Nat
  spost : Bool
  sperm : Bool
  srfl : Bool
  deriving Inhabited

structure QEnv where
  mods : Array (List OF)
  idx : Array (List QIx)
  als : List (String × String)
  coes : List (String × List Nat)
  sts : List (String × List (String × String))
  anons : List String
  mats : List (String × (List Nat × List String))
  insts : List (String × (String × (Nat × List Nat)))
  dfls : List (String × (String × Nat))
  reds : Array (List Nat)
  locs : List QLD
  cns : String
  opens : List String
  univs : List String
  isrc : String
  knm : List String
  mdn : String
  lcls : List String
  lins : List String
  nsr : List String
  abbs : List String
  srecs : List QSRI
  uops : List (String × String)
  unts : List (String × (List String × String))
  unxs : List (String × (List String × List Nat))
  usyn : List (String × String)
  sims : Array (List (Nat × Nat))
  usim : List QSL
  dfqs : List String
  bdfqs : List String
  qkc : List (String × OV)
  qkent : List String
  deriving Inhabited

def qBk (h : Nat) : Nat := h % 65536

def qIxGet (t : Array (List QIx)) (k : Nat) : List QIx := t[k]!

def qModGet (t : Array (List OF)) (k : Nat) : List OF := t[k]!

partial def qIdxMod (fs : List OF) (mi : Nat) (nms : Nat) (cst : Nat) (i : Nat) (n : Nat) (t : Array (List QIx)) : Array (List QIx) :=
  if i >= n then t
  else
    (let h := ofNameHash fs (ofArrAt fs nms i);
     let k := qBk h;
     let old := qIxGet t k;
     qIdxMod fs mi nms cst (i + 1) n (t.set! k (QIx.mk h mi (ofArrAt fs cst i) :: old)))

-- export 的別名（Lean.aliasExtension 的項目：(別名, 原名)）
def qAliases (fs : List OF) : List (String × String) :=
  (ofExt fs "Lean.aliasExtension").map (fun p => (ofName fs (ofFld fs p 0), ofName fs (ofFld fs p 1)))

-- @[coe] 函數（Lean.Meta.coeExt 的 global 項目：(名稱, {numArgs, coercee, type})）
def qCoes (fs : List OF) : List (String × List Nat) :=
  ((ofExt fs "Lean.Meta.coeExt").filter (fun e => ofTag fs e == 0)).map (fun e =>
    (let pr := ofFld fs e 0;
     let info := ofFld fs pr 1;
     (ofName fs (ofFld fs pr 0), [ofNat (ofFld fs info 0), ofNat (ofFld fs info 1), ofScB fs info 0])))

-- 結構的欄位（structureExt：名稱 → [(欄位名, 子物件的父結構名或 "")]，依欄位順序）
def qStructs (fs : List OF) : List (String × List (String × String)) :=
  (ofExt fs "_private.Lean.Structure.0.Lean.structureExt").map (fun si =>
    (let fis := (ofArr fs (ofFld fs si 2)).map (fun fi =>
       (ofName fs (ofFld fs fi 0), (let o := ofFld fs fi 2; if o % 2 == 1 then "" else ofName fs (ofFld fs o 0))));
     (ofName fs (ofFld fs si 0), (ofArr fs (ofFld fs si 1)).map (fun fnm =>
       (let nm := ofName fs fnm;
        (nm, (match fis.filter (fun q => (match q with
           | (a, _) => strEq a nm)) with
          | (_, par) :: _ => par
          | [] => "")))))))

-- @[pp_using_anonymous_constructor] 的結構
def qAnons (fs : List OF) : List String :=
  (ofExt fs "Lean.ppUsingAnonymousConstructorAttr").map (fun n => ofName fs n)

-- match 輔助函數（Match.Extension：名稱 → ([numParams, numDiscrs, 各分支參數個數…], 各 discr 的 h 名稱或 "")）
def qOptName (fs : List OF) (o : Nat) : String :=
  if o % 2 == 1 then "" else if ofTag fs o == 1 then ofName fs (ofFld fs o 0) else ""

def qDiscrH (fs : List OF) (d : Nat) : String :=
  if d % 2 == 1 then "" else if ofTag fs d == 0 then qOptName fs (ofFld fs d 0) else qOptName fs d

def qMatchers (fs : List OF) : List (String × (List Nat × List String)) :=
  (ofExt fs "Lean.Meta.Match.Extension.extension").map (fun en =>
    (let mi := ofFld fs en 1;
     let hs := (ofArr fs (ofFld fs mi 4)).map (fun d => qDiscrH fs d);
     let neq := (hs.filter (fun h => !(strEq h ""))).length;
     let alts := (ofArr fs (ofFld fs mi 2)).map (fun ai =>
       ofNat (ofFld fs ai 0) + ofNat (ofFld fs ai 1) + ofScB fs ai 0 + neq);
     (ofName fs (ofFld fs en 0), ([ofNat (ofFld fs mi 0), ofNat (ofFld fs mi 1)] ++ alts, hs))))

-- instance（instanceExtension 的 global 項目：keys[0] 是類別（DiscrTree.Key.const 的 tag 是 4）；(類別, (instance 名稱, (優先序, synthOrder)))），檔案內後宣告的在前
def qInstKey (fs : List OF) (ks : Nat) : String :=
  if ofArrN fs ks == 0 then ""
  else (let k := ofArrAt fs ks 0; if k % 2 == 1 then "" else if ofTag fs k == 4 then ofName fs (ofFld fs k 0) else "")

-- scoped 擴充的 global 項目（tag 0 的第 0 欄）
def qGlobalEnts (fs : List OF) (ext : String) : List Nat :=
  ((ofExt fs ext).filter (fun e0 => ofTag fs e0 == 0)).map (fun e0 => ofFld fs e0 0)

def qInsts (fs : List OF) : List (String × (String × (Nat × List Nat))) :=
  (((qGlobalEnts fs "Lean.Meta.instanceExtension").map (fun e =>
    (qInstKey fs (ofFld fs e 0), (qOptName fs (ofFld fs e 3), (ofNat (ofFld fs e 2), (ofArr fs (ofFld fs e 4)).map (fun x => ofNat x)))))).filter
    (fun p => (match p with
      | (c, (n, _)) => !(strEq c "") && !(strEq n "")))).reverse


-- v3.15：simp 定理（simpExtension 的 SimpEntry.thm）依 LHS 的根鍵分桶：(模組編號, SimpTheorem 位址)，新的在前；根鍵是 * 的在第 4096 桶
def qSimBkN (n : String) : Nat := (olName n).nh.toNat % 4096

def qSimBk (fs : List OF) (ks : Nat) : Nat :=
  if ofArrN fs ks == 0 then 4096
  else
    (let k := ofArrAt fs ks 0;
     if k % 2 == 1 then (if k / 2 == 0 then 4096 else if k / 2 == 1 then qSimBkN "‹other›" else qSimBkN "‹arrow›")
     else
       (let t := ofTag fs k;
        if t == 4 || t == 6 then ofNameHash fs (ofFld fs k 0) % 4096
        else if t == 2 then qSimBkN "‹lit›"
        else qSimBkN "‹fvar›"))

partial def qSimsAdd (fs : List OF) (mi : Nat) (es : List Nat) (t : Array (List (Nat × Nat))) : Array (List (Nat × Nat)) :=
  match es with
  | [] => t
  | e :: r =>
    if ofTag fs e != 0 then qSimsAdd fs mi r t
    else
      (let st := ofFld fs e 0;
       let b := qSimBk fs (ofFld fs st 0);
       qSimsAdd fs mi r (t.set! b ((mi, st) :: t[b]!)))

-- 預設 instance（defaultInstanceExtension：(類別, (instance, 優先序))）
def qDfls (fs : List OF) : List (String × (String × Nat)) :=
  (ofExt fs "Lean.Meta.defaultInstanceExtension").map (fun e =>
    (ofName fs (ofFld fs e 0), (ofName fs (ofFld fs e 1), ofNat (ofFld fs e 2))))

def qRedGet0 (t : Array (List Nat)) (k : Nat) : List Nat := t[k]!

-- @[reducible] 的常數（reducibilityCore：(名稱, 狀態)，reducible 是 0）：依名稱雜湊分桶
partial def qRedsAdd (fs : List OF) (es : List Nat) (t : Array (List Nat)) : Array (List Nat) :=
  match es with
  | [] => t
  | e :: r =>
    (let st := ofFld fs e 1;
     if st % 2 == 1 && st / 2 == 0 then
       (let h := ofNameHash fs (ofFld fs e 0); qRedsAdd fs r (t.set! (h % 4096) (h :: qRedGet0 t (h % 4096))))
     else qRedsAdd fs r t)

partial def qLoad (lib : String) (ms : List String) (mi : Nat) (mods : Array (List OF)) (t : Array (List QIx)) (als : List (String × String)) (cs : List (String × List Nat)) (sts : List (String × List (String × String))) (ans : List String) (mts : List (String × (List Nat × List String))) (ins : List (String × (String × (Nat × List Nat)))) (dfs : List (String × (String × Nat))) (rds : Array (List Nat)) (sms : Array (List (Nat × Nat))) : QEnv :=
  match ms with
  | [] => QEnv.mk mods t als cs sts ans mts ins dfs rds [] "" [] [] "" [] "" [] [] [] [] [] [] [] [] [] sms [] [] [] [] []
  | m :: r =>
    (let fs := ofOpen (ofModPath lib m ".olean");
     let root := ofRoot fs;
     let nms := ofFld fs root 1;
     let t2 := qIdxMod fs mi nms (ofFld fs root 2) 0 (ofArrN fs nms) t;
     qLoad lib r (mi + 1) (mods.push fs) t2 (qAliases fs ++ als) (qCoes fs ++ cs) (qStructs fs ++ sts) (qAnons fs ++ ans) (qMatchers fs ++ mts) (qInsts fs ++ ins) (qDfls fs ++ dfs) (qRedsAdd fs (ofExt fs "reducibilityCore") rds) (qSimsAdd fs mi (qGlobalEnts fs "Lean.Meta.simpExtension") sms))

def qEnvLoad (lib : String) : QEnv :=
  qLoad lib (ofModules lib "Init") 0 Array.empty (Array.replicate 65536 []) [] [] [] [] [] [] [] (Array.replicate 4096 []) (Array.replicate 4097 [])


-- v3.11：記憶體裡的模組（kernel 常數的 .olean 位元組）加進環境：索引、structureExt
def qAddMod (env : QEnv) (fs : List OF) : QEnv :=
  (let root := ofRoot fs;
   let nms := ofFld fs root 1;
   { env with mods := env.mods.push fs, idx := qIdxMod fs env.mods.size nms (ofFld fs root 2) 0 (ofArrN fs nms) env.idx, sts := qStructs fs ++ env.sts })

-- v3.11：檔案裡到目前為止的 inductive／structure（原始碼）交給 v3.4 的 kernel 常數產生器
def kMarkCls (is : List KI) (cls : List String) : List KI :=
  is.map (fun i => if kIn cls i.iname then { i with icl := true } else i)

def qIndRes (src : String) (cls : List String) : KDS := kLoop (kMarkCls (kIndsOf (parseSrc (lexFrom src 0)) true) cls) (KDS.mk [] [] [] false)

def qIndEntries (src : String) (cls : List String) : List OV :=
  (let is := kMarkCls (kIndsOf (parseSrc (lexFrom src 0)) true) cls; kCacheEntries is (kLoop is (KDS.mk [] [] [] false)).ok)

-- inductive／structure 命令：新產生的常數做成模組加進環境
def qIndAdd (env : QEnv) (c : String) : (QEnv × String) :=
  (let src := env.isrc ++ c ++ "\n";
   let r := qIndRes src env.lcls;
   let nw := r.out.filter (fun p => (match p with | (n, _) => !(kIn env.knm n)));
   if nw.isEmpty then (env, "錯誤: 無法產生 inductive 的常數\n")
   else
     (let bs := olFile "_lean0_ind" (olModuleDataK (nw.map (fun p => (match p with | (n, _) => (olName n).nv))) (nw.map (fun p => (match p with | (_, v) => v))) [] (qIndEntries src env.lcls));
      (qAddMod { env with isrc := src, knm := env.knm ++ nw.map (fun p => (match p with | (n, _) => n)) } [ofMk bs], "")))

-- 找到的常數：所在檔案與 ConstantInfo 的位址
structure QC where
  qfs : List OF
  qa : Nat
  qok : Bool
  qloc : List QLD
  deriving Inhabited

partial def qFindL (env : QEnv) (bk : List QIx) (h : Nat) (n : String) : QC :=
  match bk with
  | [] => QC.mk [] 0 false []
  | x :: r =>
    (if x.ih == h then
       (let fs := qModGet env.mods x.im;
        if strEq (ofName fs (ofFld fs (ofCVal fs x.ic) 0)) n then QC.mk fs x.ic true [] else qFindL env r h n)
     else qFindL env r h n)

partial def qFindLoc (xs : List QLD) (n : String) : List QLD :=
  match xs with
  | [] => []
  | d :: r => if strEq d.ldn n then [d] else qFindLoc r n

def qFind (env : QEnv) (n : String) : QC :=
  match qFindLoc env.locs n with
  | d :: _ => QC.mk [] 0 true [d]
  | [] => (let h := (olName n).nh.toNat;
    qFindL env (qIxGet env.idx (qBk h)) h n)

-- ConstantInfo 的種類：0 axiom 1 defn 2 thm 3 opaque 4 quot 5 induct 6 ctor 7 rec
def qCKind (c : QC) : Nat :=
  match c.qloc with
  | d :: _ => d.ldk
  | [] => ofTag c.qfs c.qa

-- namespace 裡的 inductive：原始碼的名稱補上 namespace 前綴（宣告的名稱，以及 namespace 裡已有的型別）
def qCharsS (cs : List Char) : String := cs.foldl (fun a c => a.push c) ""

def qNsIdS (c : Char) : Bool :=
  c.isAlpha || c == '_' || (c.toNat >= 0x391 && c.toNat <= 0x3C9 && c.toNat != 0x3BB)

def qNsIdC (c : Char) : Bool :=
  qNsIdS c || c.isDigit || c == '\'' || c == '.' || c == '!' || c == '?'

def qNsQual (env : QEnv) (dn : String) (w : String) : String :=
  if strEq w dn then env.cns ++ "." ++ w
  else if (w.splitOn ".").length > 1 then w
  else
    (let c := qFind env (env.cns ++ "." ++ w);
     if c.qok && qCKind c == 5 then env.cns ++ "." ++ w else w)

partial def qNsRw (env : QEnv) (dn : String) (cs : List Char) (prev : Char) (acc : List String) : String :=
  match cs with
  | [] => String.join acc.reverse
  | c :: r =>
    if qNsIdS c then
      (let w := qCharsS (cs.takeWhile qNsIdC);
       let rest := cs.dropWhile qNsIdC;
       qNsRw env dn rest 'x' ((if prev == '.' then w else qNsQual env dn w) :: acc))
    else qNsRw env dn r c (String.singleton c :: acc)

def qNsWrap (env : QEnv) (dn : String) (c : String) : String :=
  if strEq env.cns "" then c else qNsRw env dn c.toList ' ' []

def qCLps (c : QC) : List String :=
  match c.qloc with
  | d :: _ => d.ldps
  | [] => (ofList c.qfs (ofFld c.qfs (ofCVal c.qfs c.qa) 1)).map (fun x => ofName c.qfs x)

def qCType (c : QC) : QE :=
  match c.qloc with
  | d :: _ => d.ldt
  | [] => qeOf c.qfs (ofFld c.qfs (ofCVal c.qfs c.qa) 2)

-- 建構子：[歸納型別名稱] 與 [numParams, numFields]
def qCtorInd (c : QC) : String := ofName c.qfs (ofFld c.qfs (ofFld c.qfs c.qa 0) 1)
def qCtorNums (c : QC) : List Nat := [ofNat (ofFld c.qfs (ofFld c.qfs c.qa 0) 3), ofNat (ofFld c.qfs (ofFld c.qfs c.qa 0) 4)]

def qIndCtors (c : QC) : List String := (ofList c.qfs (ofFld c.qfs (ofFld c.qfs c.qa 0) 4)).map (fun x => ofName c.qfs x)

def qCValue (c : QC) : QE :=
  match c.qloc with
  | d :: _ => d.ldv
  | [] => qeOf c.qfs (ofFld c.qfs (ofFld c.qfs c.qa 0) 1)

-- ---- Level ----
partial def qlLook (ps : List String) (us : List QL) (n : String) : QL :=
  match ps with
  | [] => QL.param n
  | p :: r => (match us with
    | [] => QL.param n
    | u :: ur => if strEq p n then u else qlLook r ur n)

partial def qlInst (l : QL) (ps : List String) (us : List QL) : QL :=
  match l with
  | QL.succ a => QL.succ (qlInst a ps us)
  | QL.max a b => QL.max (qlInst a ps us) (qlInst b ps us)
  | QL.imax a b => QL.imax (qlInst a ps us) (qlInst b ps us)
  | QL.param n => qlLook ps us n
  | _ => l

partial def qlEqS (a : QL) (b : QL) : Bool :=
  match a with
  | QL.zero => (match b with | QL.zero => true | _ => false)
  | QL.succ x => (match b with | QL.succ y => qlEqS x y | _ => false)
  | QL.max x y => (match b with | QL.max u v => qlEqS x u && qlEqS y v | _ => false)
  | QL.imax x y => (match b with | QL.imax u v => qlEqS x u && qlEqS y v | _ => false)
  | QL.param n => (match b with | QL.param m => strEq n m | _ => false)
  | QL.mv i => (match b with | QL.mv j => i == j | _ => false)

-- ---- Lean 的 level 化簡與正規化（Level.lean：mkLevelMax'、mkLevelIMax'、normalize） ----
partial def qlOff (l : QL) : Nat :=
  match l with
  | QL.succ a => qlOff a + 1
  | _ => 0

partial def qlBase (l : QL) : QL :=
  match l with
  | QL.succ a => qlBase a
  | _ => l

def qlIsZ (l : QL) : Bool :=
  match l with
  | QL.zero => true
  | _ => false

def qlIsExpl (l : QL) : Bool := qlIsZ (qlBase l)

partial def qlNZ (l : QL) : Bool :=
  match l with
  | QL.succ _ => true
  | QL.max a b => qlNZ a || qlNZ b
  | QL.imax _ b => qlNZ b
  | _ => false

partial def qlAddOff (l : QL) (k : Nat) : QL := if k == 0 then l else qlAddOff (QL.succ l) (k - 1)

def qlSubsumes (u : QL) (v : QL) : Bool :=
  if qlIsExpl v && qlOff u >= qlOff v then true
  else (match u with
    | QL.max u1 u2 => qlEqS v u1 || qlEqS v u2
    | _ => false)

def qlMax2 (u : QL) (v : QL) : QL :=
  if qlEqS u v then u
  else if qlIsZ u then v
  else if qlIsZ v then u
  else if qlSubsumes u v then u
  else if qlSubsumes v u then v
  else if qlEqS (qlBase u) (qlBase v) then (if qlOff u >= qlOff v then u else v)
  else QL.max u v

def qlIMax2 (u : QL) (v : QL) : QL :=
  if qlNZ v then qlMax2 u v
  else if qlIsZ v then v
  else if qlIsZ u then v
  else if qlEqS u v then u
  else QL.imax u v

-- instantiateLevelMVars 的化簡：由下而上套 mkLevelMax'、mkLevelIMax'
partial def qlSimp (l : QL) : QL :=
  match l with
  | QL.succ a => QL.succ (qlSimp a)
  | QL.max a b => qlMax2 (qlSimp a) (qlSimp b)
  | QL.imax a b => qlIMax2 (qlSimp a) (qlSimp b)
  | _ => l

partial def qStrLtGo (a : String) (b : String) (i : Nat) : Bool :=
  if i >= strLen b then false
  else if i >= strLen a then true
  else if strByte a i < strByte b i then true
  else if strByte a i > strByte b i then false
  else qStrLtGo a b (i + 1)

def qStrLt (a : String) (b : String) : Bool := qStrLtGo a b 0

def qlCtorN (l : QL) : Nat :=
  match l with
  | QL.zero => 0
  | QL.param _ => 1
  | QL.mv _ => 2
  | QL.succ _ => 3
  | QL.max _ _ => 4
  | QL.imax _ _ => 5

partial def qlNormLt (a : QL) (k1 : Nat) (b : QL) (k2 : Nat) : Bool :=
  match a with
  | QL.succ a1 => qlNormLt a1 (k1 + 1) b k2
  | _ => (match b with
    | QL.succ b1 => qlNormLt a k1 b1 (k2 + 1)
    | QL.max b1 b2 => (match a with
      | QL.max a1 a2 => if qlEqS a b then k1 < k2 else if !(qlEqS a1 b1) then qlNormLt a1 0 b1 0 else qlNormLt a2 0 b2 0
      | _ => if qlEqS a b then k1 < k2 else qlCtorN a < qlCtorN b)
    | QL.imax b1 b2 => (match a with
      | QL.imax a1 a2 => if qlEqS a b then k1 < k2 else if !(qlEqS a1 b1) then qlNormLt a1 0 b1 0 else qlNormLt a2 0 b2 0
      | _ => if qlEqS a b then k1 < k2 else qlCtorN a < qlCtorN b)
    | QL.param m => (match a with
      | QL.param n => if strEq n m then k1 < k2 else qStrLt n m
      | _ => if qlEqS a b then k1 < k2 else qlCtorN a < qlCtorN b)
    | QL.mv j => (match a with
      | QL.mv i => if i == j then k1 < k2 else i < j
      | _ => if qlEqS a b then k1 < k2 else qlCtorN a < qlCtorN b)
    | _ => if qlEqS a b then k1 < k2 else qlCtorN a < qlCtorN b)

partial def qlInsS (x : QL) (l : List QL) : List QL :=
  match l with
  | [] => [x]
  | y :: r => if qlNormLt y 0 x 0 then y :: qlInsS x r else x :: l

partial def qlSortS (l : List QL) (acc : List QL) : List QL :=
  match l with
  | [] => acc
  | x :: r => qlSortS r (qlInsS x acc)

partial def qlCheapN (l : QL) : Bool :=
  match l with
  | QL.zero => true
  | QL.param _ => true
  | QL.mv _ => true
  | QL.succ a => qlCheapN a
  | _ => false

def qlNthL (l : List QL) (i : Nat) : QL :=
  match l.drop i with
  | x :: _ => x
  | [] => QL.zero

def qlAccMax (res : QL) (prev : QL) (k : Nat) : QL :=
  if qlIsZ res then qlAddOff prev k else QL.max res (qlAddOff prev k)

partial def qlMkMaxAux (ls : List QL) (ek : Nat) (prev : QL) (pk : Nat) (res : QL) : QL :=
  match ls with
  | [] => qlAccMax res prev (ek + pk)
  | x :: r =>
    (let cur := qlBase x; let ck := qlOff x;
     if qlEqS cur prev then qlMkMaxAux r ek cur ck res
     else qlMkMaxAux r ek cur ck (qlAccMax res prev (ek + pk)))

partial def qlSkipExpl (ls : List QL) (i : Nat) : Nat :=
  match ls with
  | [] => i
  | x :: r => if qlIsZ (qlBase x) then qlSkipExpl r (i + 1) else i

def qlExplSub (ls : List QL) (fne : Nat) : Bool :=
  if fne == 0 then false
  else (let mx := qlOff (qlNthL ls (fne - 1)); (ls.drop fne).any (fun x => qlOff x >= mx))

def qlIMaxAux (u : QL) (v : QL) : QL :=
  if qlIsZ v then QL.zero
  else if qlIsZ u then v
  else if qlEqS u (QL.succ QL.zero) then v
  else if qlEqS u v then u
  else QL.imax u v

mutual
partial def qlNorm (l : QL) : QL :=
  if qlCheapN l then l
  else
    (let k := qlOff l;
     match qlBase l with
     | QL.max a b =>
       (let ls := qlSortS (qlMaxArgs b false (qlMaxArgs a false [])).reverse [];
        let fne := qlSkipExpl ls 0;
        let i := if qlExplSub ls fne then fne else fne - 1;
        let l1 := qlNthL ls i;
        qlMkMaxAux (ls.drop (i + 1)) k (qlBase l1) (qlOff l1) QL.zero)
     | QL.imax a b =>
       if qlNZ b then qlAddOff (qlNorm (QL.max a b)) k
       else qlAddOff (qlIMaxAux (qlNorm a) (qlNorm b)) k
     | _ => l)

-- acc 是反序累積
partial def qlMaxArgs (l : QL) (nd : Bool) (acc : List QL) : List QL :=
  match l with
  | QL.max a b => qlMaxArgs b nd (qlMaxArgs a nd acc)
  | _ => if nd then l :: acc else qlMaxArgs (qlNorm l) true acc
end

def qlEquiv (a : QL) (b : QL) : Bool := qlEqS a b || qlEqS (qlNorm a) (qlNorm b)

-- ---- Expr 的基本運算 ----
partial def qeInstL (e : QE) (ps : List String) (us : List QL) : QE :=
  match e with
  | QE.sort l => QE.sort (qlInst l ps us)
  | QE.cn n ls => QE.cn n (qlsOf ((qlsL ls).map (fun l => qlInst l ps us)))
  | QE.app f a => QE.app (qeInstL f ps us) (qeInstL a ps us)
  | QE.lam n bi t b => QE.lam n bi (qeInstL t ps us) (qeInstL b ps us)
  | QE.pi n bi t b => QE.pi n bi (qeInstL t ps us) (qeInstL b ps us)
  | QE.lete n t v b => QE.lete n (qeInstL t ps us) (qeInstL v ps us) (qeInstL b ps us)
  | QE.proj s i x => QE.proj s i (qeInstL x ps us)
  | _ => e

-- bv k 換成 v（v 沒有鬆散的 bvar），更外層的 bvar 減一
partial def qeInst (e : QE) (k : Nat) (v : QE) : QE :=
  match e with
  | QE.bv i => if i == k then v else if i > k then QE.bv (i - 1) else e
  | QE.app f a => QE.app (qeInst f k v) (qeInst a k v)
  | QE.lam n bi t b => QE.lam n bi (qeInst t k v) (qeInst b (k + 1) v)
  | QE.pi n bi t b => QE.pi n bi (qeInst t k v) (qeInst b (k + 1) v)
  | QE.lete n t x b => QE.lete n (qeInst t k v) (qeInst x k v) (qeInst b (k + 1) v)
  | QE.proj s i x => QE.proj s i (qeInst x k v)
  | _ => e

-- fv i 換成 bv k
partial def qeAbst (e : QE) (i : Nat) (k : Nat) : QE :=
  match e with
  | QE.fv j => if i == j then QE.bv k else e
  | QE.app f a => QE.app (qeAbst f i k) (qeAbst a i k)
  | QE.lam n bi t b => QE.lam n bi (qeAbst t i k) (qeAbst b i (k + 1))
  | QE.pi n bi t b => QE.pi n bi (qeAbst t i k) (qeAbst b i (k + 1))
  | QE.lete n t x b => QE.lete n (qeAbst t i k) (qeAbst x i k) (qeAbst b i (k + 1))
  | QE.proj s j x => QE.proj s j (qeAbst x i k)
  | _ => e

partial def qeHasBv (e : QE) (k : Nat) : Bool :=
  match e with
  | QE.bv i => i == k
  | QE.app f a => qeHasBv f k || qeHasBv a k
  | QE.lam _ _ t b => qeHasBv t k || qeHasBv b (k + 1)
  | QE.pi _ _ t b => qeHasBv t k || qeHasBv b (k + 1)
  | QE.lete _ t x b => qeHasBv t k || qeHasBv x k || qeHasBv b (k + 1)
  | QE.proj _ _ x => qeHasBv x k
  | _ => false

partial def qeHasMv (e : QE) (m : Nat) : Bool :=
  match e with
  | QE.mv i => i == m
  | QE.app f a => qeHasMv f m || qeHasMv a m
  | QE.lam _ _ t b => qeHasMv t m || qeHasMv b m
  | QE.pi _ _ t b => qeHasMv t m || qeHasMv b m
  | QE.lete _ t x b => qeHasMv t m || qeHasMv x m || qeHasMv b m
  | QE.proj _ _ x => qeHasMv x m
  | _ => false

partial def qlsEqS (a : List QL) (b : List QL) : Bool :=
  match a with
  | [] => b.isEmpty
  | x :: r => (match b with
    | [] => false
    | y :: q => qlEqS x y && qlsEqS r q)

partial def qeEqS (a : QE) (b : QE) : Bool :=
  match a with
  | QE.bv i => (match b with | QE.bv j => i == j | _ => false)
  | QE.fv i => (match b with | QE.fv j => i == j | _ => false)
  | QE.mv i => (match b with | QE.mv j => i == j | _ => false)
  | QE.sort l => (match b with | QE.sort m => qlEquiv l m | _ => false)
  | QE.cn n ls => (match b with | QE.cn m ms => strEq n m && qlsEqS (qlsL ls) (qlsL ms) | _ => false)
  | QE.app f x => (match b with | QE.app g y => qeEqS f g && qeEqS x y | _ => false)
  | QE.lam _ bi t c => (match b with | QE.lam _ bj u d => bi == bj && qeEqS t u && qeEqS c d | _ => false)
  | QE.pi _ bi t c => (match b with | QE.pi _ bj u d => bi == bj && qeEqS t u && qeEqS c d | _ => false)
  | QE.lit n => (match b with | QE.lit m => n == m | _ => false)
  | QE.lstr s => (match b with | QE.lstr t => strEq s t | _ => false)
  | QE.lete _ t x c => (match b with | QE.lete _ u y d => qeEqS t u && qeEqS x y && qeEqS c d | _ => false)
  | QE.proj s i x => (match b with | QE.proj t j y => strEq s t && i == j && qeEqS x y | _ => false)

partial def qeHead (e : QE) : QE :=
  match e with
  | QE.app f _ => qeHead f
  | _ => e

partial def qeArgsGo (e : QE) (acc : List QE) : List QE :=
  match e with
  | QE.app f a => qeArgsGo f (a :: acc)
  | _ => acc

def qeArgs (e : QE) : List QE := qeArgsGo e []

-- (fun x => b) a … → b[a] …
partial def qeBetaHead (e : QE) : QE :=
  match qeHead e with
  | QE.lam _ _ _ _ =>
    (match e with
     | QE.app f a => (match qeBetaHead f with
       | QE.lam _ _ _ b => qeBetaHead (qeInst b 0 a)
       | g => QE.app g a)
     | _ => e)
  | _ => e

-- 跟 qeInst 一樣，但被代換的 bv 是函式套用的頭時順便 β 化簡（Lean 的 instantiate 也這樣）
partial def qeInstB (e : QE) (k : Nat) (v : QE) : QE :=
  match e with
  | QE.bv i => if i == k then v else if i > k then QE.bv (i - 1) else e
  | QE.app f a =>
    (let r := QE.app (qeInstB f k v) (qeInstB a k v);
     match qeHead e with
     | QE.bv i => if i == k then qeBetaHead r else r
     | _ => r)
  | QE.lam n bi t b => QE.lam n bi (qeInstB t k v) (qeInstB b (k + 1) v)
  | QE.pi n bi t b => QE.pi n bi (qeInstB t k v) (qeInstB b (k + 1) v)
  | QE.lete n t x b => QE.lete n (qeInstB t k v) (qeInstB x k v) (qeInstB b (k + 1) v)
  | QE.proj s i x => QE.proj s i (qeInstB x k v)
  | _ => e

partial def qPiBody (t : QE) : QE :=
  match t with
  | QE.pi _ _ _ b => qPiBody b
  | _ => t

partial def qNthE (xs : List QE) (i : Nat) : QE :=
  match xs with
  | [] => QE.sort QL.zero
  | x :: r => if i == 0 then x else qNthE r (i - 1)

-- 除錯用：簡單的文字形式
partial def qeDbg (e : QE) : String :=
  match e with
  | QE.bv i => "#" ++ toString i
  | QE.fv i => "f" ++ toString i
  | QE.mv i => "?" ++ toString i
  | QE.sort _ => "Sort"
  | QE.cn n _ => n
  | QE.app f a => "(" ++ qeDbg f ++ " " ++ qeDbg a ++ ")"
  | QE.lam _ _ _ b => "(fun " ++ qeDbg b ++ ")"
  | QE.pi _ _ t b => "(" ++ qeDbg t ++ " -> " ++ qeDbg b ++ ")"
  | QE.lit n => toString n
  | QE.lstr t => "\"" ++ t ++ "\""
  | QE.proj n i x => "(" ++ qeDbg x ++ ")." ++ n ++ "." ++ toString i
  | QE.lete _ t v b => "(let " ++ qeDbg t ++ " := " ++ qeDbg v ++ "; " ++ qeDbg b ++ ")"

partial def qeMkApp (f : QE) (ags : List QE) : QE :=
  match ags with
  | [] => f
  | a :: r => qeMkApp (QE.app f a) r

-- ---- 狀態：區域變數（fvar）、metavariable 的型別與指派、level metavariable 的指派 ----
structure QD where
  did : Nat
  dn : String
  dbi : Nat
  dty : QE
  deriving Inhabited

-- 延後的 coercion：?pm 是對區域變數抽象過的 metavariable（Lean 的 delayed assignment）
structure QPC where
  pm : Nat
  pe : QE
  pet : QE
  pxt : QE
  pctx : List QD
  deriving Inhabited

-- v3.14：tactic 的延後指派：dk = 0 時 ?dg := fun dd => ?dg2（intro），dk = 1 時 ?dg := ?dg2[dd := dv]（rw … at h）
structure QDly where
  dg : Nat
  dg2 : Nat
  dd : QD
  dk : Nat
  dv : QE
  deriving Inhabited

structure QS where
  env : QEnv
  mty : List (Nat × QE)
  asg : List (Nat × QE)
  lasg : List (Nat × QL)
  ctx : List QD
  nx : Nat
  err : String
  pend : List Nat
  ro : Nat
  stk : Bool
  fuel : Nat
  trans : Nat
  pco : List QPC
  pprf : Bool
  dnm : String
  dthm : Bool
  mcnt : Nat
  tdly : List QDly
  deriving Inhabited

partial def qAsgLook (xs : List (Nat × QE)) (i : Nat) : Option QE :=
  match xs with
  | [] => none
  | (k, v) :: r => if k == i then some v else qAsgLook r i

partial def qLAsgLook (xs : List (Nat × QL)) (i : Nat) : Option QL :=
  match xs with
  | [] => none
  | (k, v) :: r => if k == i then some v else qLAsgLook r i

partial def qCtxLook (xs : List QD) (i : Nat) : QD :=
  match xs with
  | [] => QD.mk i "?" 0 (QE.sort QL.zero)
  | d :: r => if d.did == i then d else qCtxLook r i

partial def qCtxName (xs : List QD) (n : String) : Option QD :=
  match xs with
  | [] => none
  | d :: r => if strEq d.dn n then some d else qCtxName r n

def qErr (s : QS) (m : String) : QS := if strEq s.err "" then { s with err := m } else s

-- 加一個區域變數，回傳新狀態（變數編號是舊的 nx）
-- 上標數字（x✝¹、x✝²…）
partial def qSup (k : Nat) : String :=
  (let ds := ["⁰", "¹", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"];
   if k < 10 then String.join (ds.drop k |>.take 1) else qSup (k / 10) ++ qSup (k % 10))

partial def qCountPre (xs : List QD) (pre : String) (k : Nat) : Nat :=
  match xs with
  | [] => k
  | d :: r => qCountPre r pre (if startsWith d.dn pre then k + 1 else k)

-- 有巨集範圍的名稱（x._@.M._hyg.N）顯示成 x✝、x✝¹…（依加入的順序，跟 Lean 的 sanitizeNames 一樣）
def qAddLocal (s : QS) (n : String) (bi : Nat) (t : QE) : QS :=
  (let dn := (match n.splitOn "._@." with
     | a :: _ :: _ =>
       (let mk := if endsWithS n "⁂" then "⁂" else "";
        a ++ "✝" ++ (if qCountPre s.ctx (a ++ "✝") 0 == 0 then "" else qSup (qCountPre s.ctx (a ++ "✝") 0)) ++ mk)
     | _ => n);
   { s with ctx := QD.mk s.nx dn bi t :: s.ctx, nx := s.nx + 1 })

def qNewMv (s : QS) (t : QE) : QS := { s with mty := (s.nx, t) :: s.mty, nx := s.nx + 1 }

def qNewLMv (s : QS) : QS := { s with nx := s.nx + 1 }

partial def qlIM (s : QS) (l : QL) : QL :=
  match l with
  | QL.mv i => (match qLAsgLook s.lasg i with
    | some v => qlIM s v
    | none => l)
  | QL.succ a => QL.succ (qlIM s a)
  | QL.max a b => QL.max (qlIM s a) (qlIM s b)
  | QL.imax a b => QL.imax (qlIM s a) (qlIM s b)
  | _ => l

partial def qlHasMv (l : QL) : Bool :=
  match l with
  | QL.mv _ => true
  | QL.succ a => qlHasMv a
  | QL.max a b => qlHasMv a || qlHasMv b
  | QL.imax a b => qlHasMv a || qlHasMv b
  | _ => false

-- Lean 的 instantiateLevelMVars：沒有 metavariable 就原樣傳回，否則由下而上化簡
partial def qlIMS (s : QS) (l : QL) : QL :=
  if !(qlHasMv l) then l
  else (match l with
    | QL.mv i => (match qLAsgLook s.lasg i with
      | some v => qlIMS s v
      | none => l)
    | QL.succ a => QL.succ (qlIMS s a)
    | QL.max a b => qlMax2 (qlIMS s a) (qlIMS s b)
    | QL.imax a b => qlIMax2 (qlIMS s a) (qlIMS s b)
    | _ => l)

partial def qeIM (s : QS) (e : QE) : QE :=
  match e with
  | QE.mv i => (match qAsgLook s.asg i with
    | some v => qeIM s v
    | none => e)
  | QE.sort l => QE.sort (qlIMS s l)
  | QE.cn n ls => QE.cn n (qlsOf ((qlsL ls).map (fun l => qlIMS s l)))
  | QE.app f a => (let f2 := qeIM s f; let a2 := qeIM s a;
    match f with
    | QE.lam _ _ _ _ => QE.app f2 a2
    | _ => (match f2 with
      | QE.lam _ _ _ b => qeIM s (qeInst b 0 a2)
      | _ => QE.app f2 a2))
  | QE.lam n bi t b => QE.lam n bi (qeIM s t) (qeIM s b)
  | QE.pi n bi t b => QE.pi n bi (qeIM s t) (qeIM s b)
  | QE.lete n t v b => QE.lete n (qeIM s t) (qeIM s v) (qeIM s b)
  | QE.proj n i x => QE.proj n i (qeIM s x)
  | _ => e

-- 常數的型別（代入 level 引數）
def qConstType (s : QS) (n : String) (ls : QLs) : QE :=
  (let c := qFind s.env n;
   if c.qok then qeInstL (qCType c) (qCLps c) (qlsL ls) else QE.sort QL.zero)

def qRedGet (t : Array (List Nat)) (k : Nat) : List Nat := t[k]!

def qIsRed (env : QEnv) (n : String) : Bool :=
  (let h := (olName n).nh.toNat; (qRedGet env.reds (h % 4096)).any (fun x => x == h))

-- 頭部是可以展開的定義（defn）時，換成它的值（trans = 1 時只展開 @[reducible]，型別類別合成用）
def qUnfold (s : QS) (e : QE) : Option QE :=
  match qeHead e with
  | QE.cn n ls =>
    (let c := qFind s.env n;
     if c.qok && qCKind c == 1 && (s.trans == 0 || qIsRed s.env n) then some (qeMkApp (qeInstL (qCValue c) (qCLps c) (qlsL ls)) (qeArgs e)) else none)
  | _ => none

-- lazy delta 用的高度（ReducibilityHints：opaque 0、regular h、abbrev 最高）
def qHintH (s : QS) (e : QE) : Nat :=
  match qeHead e with
  | QE.cn n _ =>
    (let c := qFind s.env n;
     if !c.qok || qCKind c != 1 then 0
     else (match c.qloc with
       | _ :: _ => 1
       | [] =>
         (let h := ofFld c.qfs (ofFld c.qfs c.qa 0) 2;
          if h % 2 == 1 then (if h / 2 == 1 then 1000000000 else 0)
          else if ofTag c.qfs h != 2 then 0
          else ofScB c.qfs h 0 + 256 * ofScB c.qfs h 1 + 65536 * ofScB c.qfs h 2 + 16777216 * ofScB c.qfs h 3)))
  | _ => 0

-- 自然數字面值（原始的 lit 或 OfNat.ofNat Nat n _）
def qNatV0 (e : QE) : Option Nat :=
  match e with
  | QE.lit n => some n
  | _ => (match qeHead e with
    | QE.cn n _ => if strEq n "OfNat.ofNat" then
        (match qeArgs e with
         | [QE.cn tn _, QE.lit k, _] => if strEq tn "Nat" then some k else none
         | _ => none)
      else none
    | _ => none)

partial def qNatPow (a : Nat) (b : Nat) : Nat := if b == 0 then 1 else a * qNatPow a (b - 1)

-- Nat.add 2 3 之類（兩個引數都是字面值）直接算出來（跟 Lean 的 reduceNat? 一樣）
def qNatRed (e : QE) : QE :=
  match e with
  | QE.app (QE.app (QE.cn f _) a) b =>
    (match qNatV0 a with
     | some x => (match qNatV0 b with
       | some y =>
         if strEq f "Nat.add" then QE.lit (x + y)
         else if strEq f "Nat.sub" then QE.lit (x - y)
         else if strEq f "Nat.mul" then QE.lit (x * y)
         else if strEq f "Nat.div" then QE.lit (if y == 0 then 0 else x / y)
         else if strEq f "Nat.mod" then QE.lit (if y == 0 then x else x % y)
         else if strEq f "Nat.pow" then QE.lit (qNatPow x y)
         else if strEq f "Nat.beq" then QE.cn (if x == y then "Bool.true" else "Bool.false") QLs.nil
         else if strEq f "Nat.ble" then QE.cn (if x <= y then "Bool.true" else "Bool.false") QLs.nil
         else e
       | none => e)
     | none => e)
  | QE.app (QE.cn f _) a =>
    if strEq f "Nat.succ" then (match qNatV0 a with
      | some x => QE.lit (x + 1)
      | none => e) else e
  | _ => e

mutual
-- beta、zeta、已指派的 metavariable、自然數字面值的運算
partial def qWhnfCore (s : QS) (e : QE) : QE :=
  match e with
  | QE.mv i => (match qAsgLook s.asg i with
    | some v => qWhnfCore s v
    | none => e)
  | QE.lete _ _ v b => qWhnfCore s (qeInst b 0 v)
  | QE.app f a => (match qWhnfCore s f with
    | QE.lam _ _ _ b => qWhnfCore s (qeInst b 0 a)
    | f2 => qNatRed (QE.app f2 (qNatArg s f2 a)))
  | _ => e

-- Nat 運算的引數也先化簡（讓 Nat.add (Nat.add 1 2) 3 算得出來）
partial def qNatArg (s : QS) (f : QE) (a : QE) : QE :=
  match qeHead f with
  | QE.cn n _ => if startsWith n "Nat." then (let a2 := qWhnfCore s a; match qNatV0 a2 with
      | some _ => a2
      | none => a) else a
  | _ => a
end

-- 自然數字面量 → Nat.zero／Nat.succ k
def qNatToCtor (e : QE) : QE :=
  match qNatV0 e with
  | some k => if k == 0 then QE.cn "Nat.zero" QLs.nil else QE.app (QE.cn "Nat.succ" QLs.nil) (QE.lit (k - 1))
  | none => e

-- 投影化簡：結構引數化簡成建構子時，取出對應的欄位
mutual
partial def qProjRed (s : QS) (c : QE) : Option QE :=
  match qeHead c with
  | QE.proj _ i x =>
    (let y := qWhnf s x;
     match qeHead y with
     | QE.cn k _ =>
       (let d := qFind s.env k;
        if d.qok && qCKind d == 6 then
          (let ags := qeArgs y;
           let p := (match qCtorNums d with
             | a :: _ => a
             | [] => 0);
           if ags.length > p + i then some (qeMkApp (qNthE ags (p + i)) (qeArgs c)) else none)
        else none)
     | _ => none)
  | _ => none

-- v3.10：遞迴子的 iota 化簡：主引數化簡成建構子（自然數字面量當成 zero／succ）時，換成對應規則的右邊
partial def qIotaRed (s : QS) (c : QE) : Option QE :=
  match qeHead c with
  | QE.cn n ls =>
    (let r := qFind s.env n;
     if !(r.qok && r.qloc.isEmpty && qCKind r == 7) then none
     else
       (let v := ofFld r.qfs r.qa 0;
        let np := ofNat (ofFld r.qfs v 2);
        let ni := ofNat (ofFld r.qfs v 3);
        let nm := ofNat (ofFld r.qfs v 4);
        let nmi := ofNat (ofFld r.qfs v 5);
        let ags := qeArgs c;
        let mi := np + nm + nmi + ni;
        if ags.length <= mi then none
        else
          (let maj := qNatToCtor (qWhnf s (qNthE ags mi));
           match qeHead maj with
           | QE.cn k _ =>
             (match (ofList r.qfs (ofFld r.qfs v 6)).filter (fun a => strEq (ofName r.qfs (ofFld r.qfs a 0)) k) with
              | a :: _ =>
                (let nf := ofNat (ofFld r.qfs a 1);
                 let rhs := qeInstL (qeOf r.qfs (ofFld r.qfs a 2)) (qCLps r) (qlsL ls);
                 let margs := qeArgs maj;
                 some (qeMkApp rhs (ags.take (np + nm + nmi) ++ margs.drop (margs.length - nf) ++ ags.drop (mi + 1))))
              | [] => none)
           | _ =>
             (let m0 := qNthE ags mi;
              let mw := qWhnf s m0;
              if qeEqS m0 mw then none
              else some (qeMkApp (qeHead c) (ags.take mi ++ [mw] ++ ags.drop (mi + 1)))))))
  | _ => none

partial def qWhnf (s : QS) (e : QE) : QE :=
  (let c := qWhnfCore s e;
   match qProjRed s c with
   | some d => qWhnf s d
   | none => (match qIotaRed s c with
     | some d => qWhnf s d
     | none => (match qUnfold s c with
       | some d => qWhnf s d
       | none => c)))
end

def qSortOf (s : QS) (t : QE) : QL :=
  match qWhnf s t with
  | QE.sort l => l
  | _ => QL.zero

-- 型別推導（不產生新的 metavariable）
mutual
partial def qInfer (s : QS) (e : QE) : QE :=
  match e with
  | QE.fv i => (qCtxLook s.ctx i).dty
  | QE.mv i => (match qAsgLook s.mty i with
    | some t => t
    | none => QE.sort QL.zero)
  | QE.sort l => QE.sort (QL.succ l)
  | QE.cn n ls => qConstType s n ls
  | QE.app f a => (match qWhnf s (qInfer s f) with
    | QE.pi _ _ _ b => qeInstB b 0 a
    | _ => QE.sort QL.zero)
  | QE.lam n bi t b =>
    (let x := s.nx;
     let s2 := qAddLocal s n bi t;
     QE.pi n bi t (qeAbst (qeIM s2 (qInfer s2 (qeInst b 0 (QE.fv x)))) x 0))
  | QE.pi _ _ _ _ => QE.sort (qlNorm (qPiLvl s e))
  | QE.lit _ => QE.cn "Nat" QLs.nil
  | QE.lstr _ => QE.cn "String" QLs.nil
  | QE.lete _ _ v b => qInfer s (qeInst b 0 v)
  | _ => QE.sort QL.zero

-- Lean 的 inferForallType：由內而外 mkLevelIMax'，最後才正規化
partial def qPiLvl (s : QS) (e : QE) : QL :=
  match e with
  | QE.pi n bi t b =>
    (let x := s.nx;
     let s2 := qAddLocal s n bi t;
     qlIMax2 (qSortOf s (qInfer s t)) (qPiLvl s2 (qeInst b 0 (QE.fv x))))
  | _ => qSortOf s (qInfer s e)
end

-- ---- definitional equality（一階 unification） ----
structure QB where
  ok : Bool
  st : QS
  deriving Inhabited

def qKeepStk (s : QS) (t : QS) : QS := if t.stk then { s with stk := true } else s

partial def qlOccurs (u : QL) (v : QL) : Bool :=
  if qlEqS u v then true
  else (match v with
    | QL.succ a => qlOccurs u a
    | QL.max a b => qlOccurs u a || qlOccurs u b
    | QL.imax a b => qlOccurs u a || qlOccurs u b
    | _ => false)

def qlMvId (l : QL) : Nat :=
  match l with
  | QL.mv i => i
  | _ => 0

def qlMvGt (v : QL) (i : Nat) : Bool :=
  match v with
  | QL.mv j => j > i
  | _ => false

-- 兩邊都是 level metavariable 時指派較新的那個（lean0 的 unification 順序和 Lean 不同，這樣 normalize 的排序才會和 Lean 一樣）
def qlIsMv (l : QL) : Bool :=
  match l with
  | QL.mv _ => true
  | _ => false

-- 型別類別合成時可以指派外層的 level metavariable（Lean 的 withNewMCtxDepth (allowLevelAssignments := true)）
def qlRo (s : QS) : Nat := if s.trans == 1 then 0 else s.ro

partial def qlHasAMv (s : QS) (l : QL) : Bool :=
  match l with
  | QL.mv i => i >= (qlRo s)
  | QL.succ a => qlHasAMv s a
  | QL.max a b => qlHasAMv s a || qlHasAMv s b
  | QL.imax a b => qlHasAMv s a || qlHasAMv s b
  | _ => false

structure QLDc where
  dok : Bool
  dl : QL
  dst : QS
  deriving Inhabited

-- Lean 的 decLevel?：ca 為真時可把 ?m 指派成 ?n+1
partial def qlDec (s : QS) (ca : Bool) (l : QL) : QLDc :=
  match l with
  | QL.mv i => (match qLAsgLook s.lasg i with
    | some v => qlDec s ca v
    | none =>
      if !ca || i < (qlRo s) then QLDc.mk false l s
      else (let n := s.nx; let s1 := qNewLMv s;
        QLDc.mk true (QL.mv n) { s1 with lasg := (i, QL.succ (QL.mv n)) :: s1.lasg }))
  | QL.succ a => QLDc.mk true a s
  | QL.max a b =>
    (let r1 := qlDec s false a;
     if !r1.dok then QLDc.mk false l s
     else (let r2 := qlDec r1.dst false b;
       if !r2.dok then QLDc.mk false l s else QLDc.mk true (qlMax2 r1.dl r2.dl) r2.dst))
  | QL.imax a b =>
    (let r1 := qlDec s false a;
     if !r1.dok then QLDc.mk false l s
     else (let r2 := qlDec r1.dst false b;
       if !r2.dok then QLDc.mk false l s else QLDc.mk true (qlMax2 r1.dl r2.dl) r2.dst))
  | _ => QLDc.mk false l s

-- solve 的結果：0 未定、1 成功、2 失敗
structure QLSv where
  sr : Nat
  sst : QS
  deriving Inhabited

def qlSvOf (b : QB) : QLSv := QLSv.mk (if b.ok then 1 else 2) b.st

-- Lean 的 isLevelDefEqAux（LevelDefEq.lean）；無法決定又有可指派的 metavariable 時（Lean 會延後），退回逐項比對
mutual
partial def qlDefEq (s : QS) (a : QL) (b : QL) : QB :=
  match a with
  | QL.succ a1 => (match b with
    | QL.succ b1 => qlDefEq s a1 b1
    | _ => qlDefEqG s a b)
  | _ => qlDefEqG s a b

partial def qlDefEqG (s : QS) (a : QL) (b : QL) : QB :=
  if qlEqS (qlBase a) (qlBase b) then QB.mk (qlOff a == qlOff b) s
  else
    (let a1 := qlNorm (qlIMS s a); let b1 := qlNorm (qlIMS s b);
     if !(qlEqS a a1) || !(qlEqS b b1) then qlDefEq s a1 b1
     else (let r := qlSolve s a b;
       if r.sr != 0 then QB.mk (r.sr == 1) r.sst
       else (let r2 := qlSolve s b a;
         if r2.sr != 0 then QB.mk (r2.sr == 1) r2.sst
         else if !(qlHasAMv s a) && !(qlHasAMv s b) then
           QB.mk false (if qlIsMv a || qlIsMv b then { s with stk := true } else s)
         else qlDefEqSt s a b)))

partial def qlSolve (s : QS) (u : QL) (v : QL) : QLSv :=
  match u with
  | QL.mv i =>
    if i < (qlRo s) then QLSv.mk 0 s
    else if qlMvGt v i then QLSv.mk 1 { s with lasg := (qlMvId v, u) :: s.lasg }
    else if !(qlOccurs u v) then QLSv.mk 1 { s with lasg := (i, v) :: s.lasg }
    else QLSv.mk 0 s
  | _ => (match v with
    | QL.mv _ => QLSv.mk 0 s
    | _ => (match u with
      | QL.zero => (match v with
        | QL.max v1 v2 => (let r := qlDefEq s QL.zero v1; if r.ok then qlSvOf (qlDefEq r.st QL.zero v2) else QLSv.mk 2 r.st)
        | QL.imax _ v2 => qlSvOf (qlDefEq s QL.zero v2)
        | QL.succ _ => QLSv.mk 2 s
        | _ => QLSv.mk 0 s)
      | QL.succ u1 => (match v with
        | QL.param _ => QLSv.mk 2 s
        | _ =>
          if qlIsMv u1 && qlOccurs u1 v then QLSv.mk 0 s
          else (let d := qlDec s true v; if d.dok then qlSvOf (qlDefEq d.dst u1 d.dl) else QLSv.mk 0 s))
      | _ => QLSv.mk 0 s))

-- 逐項比對（代替 Lean 的延後）
partial def qlDefEqSt (s : QS) (x : QL) (y : QL) : QB :=
  match x with
  | QL.max x1 x2 => (match y with
    | QL.max y1 y2 => (let r := qlDefEq s x1 y1; if r.ok then qlDefEq r.st x2 y2 else QB.mk false (qKeepStk s r.st))
    | _ => QB.mk false s)
  | QL.imax x1 x2 => (match y with
    | QL.imax y1 y2 => (let r := qlDefEq s x1 y1; if r.ok then qlDefEq r.st x2 y2 else QB.mk false (qKeepStk s r.st))
    | _ => QB.mk false s)
  | QL.succ x1 => (match y with
    | QL.succ y1 => qlDefEq s x1 y1
    | _ => QB.mk false s)
  | _ => QB.mk false s
end

partial def qlsDefEq (s : QS) (a : List QL) (b : List QL) : QB :=
  match a with
  | [] => QB.mk b.isEmpty s
  | x :: r => (match b with
    | [] => QB.mk false s
    | y :: q => (let t := qlDefEq s x y; if t.ok then qlsDefEq t.st r q else QB.mk false (qKeepStk s t.st)))

-- 失敗時保留「卡住」的標記
-- 未指派而且可以指派（不是外層的唯讀 metavariable）
def qIsMvA (s : QS) (e : QE) : Bool :=
  match e with
  | QE.mv i => i >= s.ro && (match qAsgLook s.asg i with
    | some _ => false
    | none => true)
  | _ => false

def qIsMvU (s : QS) (e : QE) : Bool :=
  match e with
  | QE.mv i => (match qAsgLook s.asg i with
    | some _ => false
    | none => true)
  | _ => false

def qMvId (e : QE) : Nat :=
  match e with
  | QE.mv i => i
  | _ => 0

-- Nat 的字面量與 a + k（Lean 的 isDefEqOffsetNat）
def qNatV (s : QS) (e : QE) : Option Nat :=
  match e with
  | QE.lit n => some n
  | _ => (match qeHead e with
    | QE.cn n _ => if strEq n "OfNat.ofNat" then
        (match qeArgs e with
         | [t, QE.lit k, _] => (match qWhnfCore s t with
           | QE.cn tn _ => if strEq tn "Nat" then some k else none
           | _ => none)
         | _ => none)
      else none
    | _ => none)

def qOptN (o : Option Nat) (d : Nat) : Nat :=
  match o with
  | some n => n
  | none => d

structure QOff where
  ob : QE
  ok : Nat
  deriving Inhabited

def qNatOff (s : QS) (e : QE) : Option QOff :=
  match qeHead e with
  | QE.cn n _ =>
    if strEq n "Nat.succ" then (match qeArgs e with
      | [a] => some (QOff.mk a 1)
      | _ => none)
    else if strEq n "HAdd.hAdd" then (match qeArgs e with
      | [t, _, _, _, a, b] => (match qWhnfCore s t with
        | QE.cn tn _ => if strEq tn "Nat" then (match qNatV s (qWhnfCore s b) with
            | some k => some (QOff.mk a k)
            | none => none) else none
        | _ => none)
      | _ => none)
    else none
  | _ => none

def qMkNatLit (n : Nat) : QE :=
  qeMkApp (QE.cn "OfNat.ofNat" (QLs.cons QL.zero QLs.nil)) [QE.cn "Nat" QLs.nil, QE.lit n, QE.app (QE.cn "instOfNatNat" QLs.nil) (QE.lit n)]

def qNatOffOk (s : QS) (x : QE) (y : QE) : Bool :=
  (match qNatOff s x with
   | some _ => true
   | none => false) && (match qNatOff s y with
   | some _ => false
   | none => (match qNatV s y with
     | some _ => true
     | none => false)) ||
  (match qNatOff s y with
   | some _ => true
   | none => false) && (match qNatOff s x with
   | some _ => false
   | none => (match qNatV s x with
     | some _ => true
     | none => false))

-- 兩邊都是 a + k、b + k（k 相同）：比較 a、b（Lean 的 isDefEqOffsetNat）
def qNatOffBoth (s : QS) (x : QE) (y : QE) : Bool :=
  match qNatOff s x, qNatOff s y with
  | some a, some b => a.ok == b.ok
  | _, _ => false

def qOffBase (s : QS) (x : QE) : QE :=
  match qNatOff s x with
  | some a => a.ob
  | none => x

mutual
partial def qDefEqOff (s : QS) (x : QE) (y : QE) : QB :=
  match qNatOff s x with
  | some o => (match qNatV s y with
    | some v => if v >= o.ok then qDefEq s o.ob (qMkNatLit (v - o.ok)) else QB.mk false s
    | none => QB.mk false s)
  | none => (match qNatOff s y with
    | some o => (match qNatV s x with
      | some v => if v >= o.ok then qDefEq s (qMkNatLit (v - o.ok)) o.ob else QB.mk false s
      | none => QB.mk false s)
    | none => QB.mk false s)

partial def qDefEq (s : QS) (a : QE) (b : QE) : QB :=
  (let x := qWhnfCore s a; let y := qWhnfCore s b;
   if qeEqS x y then QB.mk true s
   else if qIsMvA s x then qAssign s (qMvId x) y
   else if qIsMvA s y then qAssign s (qMvId y) x
   else if qIsMvU s x || qIsMvU s y then QB.mk false { s with stk := true }
   else if (match qNatV s x with
     | some _ => true
     | none => false) && (match qNatV s y with
     | some _ => true
     | none => false) then QB.mk (qOptN (qNatV s x) 0 == qOptN (qNatV s y) 1) s
   else if qNatOffBoth s x y then qDefEq s (qOffBase s x) (qOffBase s y)
   else if qNatOffOk s x y then qDefEqOff s x y
   else
     (let r := qDefEqStruct s x y;
      if r.ok then r
      else if r.st.stk then QB.mk false (qKeepStk s r.st)
      else (match qUnfold s x with
        | some x2 => (match qUnfold s y with
          | some y2 => (let hx := qHintH s x; let hy := qHintH s y;
            if hx < hy then qDefEq s x y2 else if hx > hy then qDefEq s x2 y else qDefEq s x2 y2)
          | none => qDefEq s x2 y)
        | none => (match qUnfold s y with
          | some y2 => qDefEq s x y2
          | none => (match qProjRed s x with
            | some x2 => qDefEq s x2 y
            | none => (match qProjRed s y with
              | some y2 => qDefEq s x y2
              | none => (match qIotaRed s x with
                | some x2 => qDefEq s x2 y
                | none => (match qIotaRed s y with
                  | some y2 => qDefEq s x y2
                  | none => qDefEqEta s x y))))))))

partial def qAssign (s : QS) (m : Nat) (v : QE) : QB :=
  (let w := qeIM s v;
   if qeHasMv w m then QB.mk false s
   else
     (let s2 := { s with asg := (m, w) :: s.asg };
      match qAsgLook s.mty m with
      | some t => (let r := qDefEq s2 t (qInfer s2 w); if r.ok then r else QB.mk true s2)
      | none => QB.mk true s2))

partial def qDefEqArgs (s : QS) (ags : List QE) (bs : List QE) : QB :=
  match ags with
  | [] => QB.mk bs.isEmpty s
  | x :: r => (match bs with
    | [] => QB.mk false s
    | y :: q => (let t := qDefEq s x y; if t.ok then qDefEqArgs t.st r q else QB.mk false (qKeepStk s t.st)))

partial def qDefEqBind (s : QS) (n : String) (bi : Nat) (t1 : QE) (b1 : QE) (t2 : QE) (b2 : QE) : QB :=
  (let r := qDefEq s t1 t2;
   if r.ok then
     (let x := r.st.nx;
      let s2 := qAddLocal r.st n bi t1;
      let r2 := qDefEq s2 (qeInst b1 0 (QE.fv x)) (qeInst b2 0 (QE.fv x));
      QB.mk r2.ok { r2.st with ctx := r.st.ctx })
   else QB.mk false (qKeepStk s r.st))

partial def qDefEqStruct (s : QS) (x : QE) (y : QE) : QB :=
  match x with
  | QE.sort l => (match y with
    | QE.sort m => qlDefEq s l m
    | _ => QB.mk false s)
  | QE.lam n bi t b => (match y with
    | QE.lam _ _ u c => qDefEqBind s n bi t b u c
    | _ => QB.mk false s)
  | QE.pi n bi t b => (match y with
    | QE.pi _ _ u c => qDefEqBind s n bi t b u c
    | _ => QB.mk false s)
  | QE.cn n ls => (match y with
    | QE.cn m ms => if strEq n m then qlsDefEq s (qlsL ls) (qlsL ms) else QB.mk false s
    | _ => QB.mk false s)
  | QE.app _ _ => (match y with
    | QE.app _ _ =>
      (let hx := qeHead x; let hy := qeHead y;
       let ax := qeArgs x; let ay := qeArgs y;
       if ax.length == ay.length then
         (let r := qDefEq s hx hy;
          if r.ok then (let r2 := qDefEqArgs r.st ax ay; if r2.ok then r2 else QB.mk false (qKeepStk s r2.st)) else QB.mk false (qKeepStk s r.st))
       else if qIsMvA s hx && ax.length < ay.length then qDefEqFO s hx ax y ay
       else if qIsMvA s hy && ay.length < ax.length then qDefEqFO s hy ay x ax
       else QB.mk false s)
    | _ => QB.mk false s)
  | QE.proj n i a => (match y with
    | QE.proj m j b => if strEq n m && i == j then qDefEq s a b else QB.mk false s
    | _ => QB.mk false s)
  | _ => QB.mk false s

-- first-order 近似：?m a₁…aₖ =?= g b₁…bₙ（k < n）→ ?m := g b₁…bₙ₋ₖ，再逐一比對引數
partial def qDefEqFO (s : QS) (m : QE) (ax : List QE) (y : QE) (ay : List QE) : QB :=
  (let n := ay.length - ax.length;
   let pre := qeMkApp (qeHead y) (ay.take n);
   let r := qDefEq s m pre;
   if r.ok then (let r2 := qDefEqArgs r.st ax (ay.drop n); if r2.ok then r2 else QB.mk false (qKeepStk s r2.st))
   else QB.mk false (qKeepStk s r.st))

-- eta：(fun x => f x) 與 f
partial def qDefEqEta (s : QS) (x : QE) (y : QE) : QB :=
  match x with
  | QE.lam n bi t _ => (match y with
    | QE.lam _ _ _ _ => QB.mk false s
    | _ => qDefEq s x (QE.lam n bi t (QE.app y (QE.bv 0))))
  | _ => (match y with
    | QE.lam n bi t _ => qDefEq s (QE.lam n bi t (QE.app x (QE.bv 0))) y
    | _ => QB.mk false s)
end

-- ---- `#check` 的表層語法 ----
mutual
inductive QX where
  | id (n : String) (expl : Bool)
  | app (f : QX) (a : QX)
  | fn (n : String) (bi : Nat) (t : QX) (b : QX)
  | pi (n : String) (bi : Nat) (t : QX) (b : QX)
  | sort (ty : Bool) (lv : QL)
  | num (n : Nat)
  | str (s : String)
  | hole
  | ascr (e : QX) (t : QX)
  | dot (e : QX) (f : String)
  | pre (e : QE) (t : QE)
  | err (m : String)
  | bop (k : Nat) (f : String) (a : QX) (b : QX)
  | uop (f : String) (a : QX)
  | sci (m : Nat) (sg : Bool) (e : Nat)
  | lt (n : String) (t : QX) (v : QX) (b : QX)
  | mt (ds : QXs) (alts : QAl)
  | dob (es : QXs) (k : QDK) (lc : QDK) (ms : List String)
  | tac (ts : TL)
  deriving Inhabited

-- v3.12 do 區塊的接續：pur 是整個區塊的結果、jmp 跳到 join point、rst 直接接上後面的元素、lp 是迴圈本體（yield）
inductive QDK where
  | pur
  | jmp (jp : String) (ms : List String) (rn : String) (rt : QX)
  | rst (es : QXs) (k : QDK) (ms : List String) (rn : String) (rt : QX)
  | lp (ms : List String) (ret : Bool) (rt : QX)
  deriving Inhabited

inductive QXs where
  | nil
  | cons (h : QX) (t : QXs)
  deriving Inhabited

-- match 的分支：各判別式的 pattern、右邊
inductive QAl where
  | nil
  | cons (pats : QXs) (rhs : QX) (rest : QAl)
  deriving Inhabited
end

partial def qxsL (xs : QXs) : List QX :=
  match xs with
  | QXs.nil => []
  | QXs.cons h t => h :: qxsL t

partial def qxsOf (xs : List QX) : QXs :=
  match xs with
  | [] => QXs.nil
  | h :: t => QXs.cons h (qxsOf t)

structure QP where
  px : QX
  pr : TL
  deriving Inhabited

-- 綁定子：名稱、binderInfo、型別
structure QBd where
  bn : String
  bb : Nat
  bt : QX
  deriving Inhabited

structure QPB where
  pbs : List QBd
  pbr : TL
  deriving Inhabited

def qTok (ts : TL) (s : String) : Bool := isSym (tokOf ts) s || isKw (tokOf ts) s

def qTokStr (t : Tok) : String :=
  match t with
  | Tok.id s => s
  | Tok.sym s => s
  | Tok.num n => toString n
  | Tok.str s => "\"" ++ s ++ "\""
  | Tok.eof => "<eof>"

def qIsKwd (s : String) : Bool :=
  strEq s "fun" || strEq s "λ" || strEq s "Type" || strEq s "Sort" || strEq s "Prop" || strEq s "∀" || strEq s "forall"

def qIsTermKw (s : String) : Bool :=
  strEq s "if" || strEq s "then" || strEq s "else" || strEq s "let" || strEq s "have" || strEq s "show" || strEq s "from" || strEq s "in" || strEq s "do" || strEq s "with" || strEq s "by" || strEq s "match" || strEq s "where" || strEq s "for" || strEq s "unless" || strEq s "return" || strEq s "mut" || strEq s "break" || strEq s "continue"

def qIsOpSym (s : String) : Bool :=
  strEq s "⋀" || strEq s "⋁" || strEq s "≭" || strEq s "↔" || strEq s "∘" || strEq s "×" || strEq s "∣" || strEq s "∈" || strEq s "≍" || strEq s "•" || startsWith s "⁅"

-- v3.14：tactic 區塊。位置 p = 行 * 2^20 + 欄 * 2 + （是一行的第一個記號時 1）
def qTPos (ts : TL) : Nat :=
  match ts with
  | TL.cons _ p _ => p
  | TL.nil => 0

def qTCol (ts : TL) : Nat := (qTPos ts % 1048576) / 2

def qTLineStart (ts : TL) : Bool := (qTPos ts % 2) == 1

def qTOpen (ts : TL) : Bool := qTok ts "(" || qTok ts "[" || qTok ts "⟨" || qTok ts "{"

def qTClose (ts : TL) : Bool := qTok ts ")" || qTok ts "]" || qTok ts "⟩" || qTok ts "}"

partial def qTRevGo (acc : TL) (out : TL) : TL :=
  match acc with
  | TL.nil => out
  | TL.cons t p r => qTRevGo r (TL.cons t p out)

-- by 之後的記號：到檔尾、深度 0 的右括號或逗號、或換行後欄位小於第一個 tactic 的記號為止
partial def qTacBlkGo (ts : TL) (col : Nat) (d : Nat) (acc : TL) : (TL × TL) :=
  if isEof (tokOf ts) then (qTRevGo acc TL.nil, ts)
  else if d == 0 && (qTClose ts || qTok ts ",") then (qTRevGo acc TL.nil, ts)
  else if d == 0 && qTLineStart ts && qTCol ts < col then (qTRevGo acc TL.nil, ts)
  else
    (match ts with
     | TL.cons t p r => qTacBlkGo r col (if qTOpen ts then d + 1 else if qTClose ts then d - 1 else d) (TL.cons t p acc)
     | TL.nil => (qTRevGo acc TL.nil, ts))

def qTacBlk (ts : TL) : (TL × TL) := qTacBlkGo ts (qTCol ts) 0 TL.nil

-- v3.13：使用者記法的佔位記號（詞法分析前把符號換成 ⁅uL…⁆／⁅uT…⁆／⁅us…⁆）
-- ⁅uL｜uT＋優先序 4 位＋編號＋x＋形狀⁆；形狀：a＋優先序 4 位（引數）、s＋符號編號 4 位（後面的符號）
def qNtDig (cs : List Char) : Nat := cs.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

def qNtBody (t : String) : List Char := ((t.toList.drop 3).takeWhile (fun c => c != '⁆'))

def qNtPrec (t : String) : Nat := qNtDig ((qNtBody t).take 4)

def qNtIdx (t : String) : String := qCharsS (((qNtBody t).drop 4).takeWhile (fun c => c != 'x'))

-- 記法裡當作一般記號（不替換成佔位記號）的標點
def qNtPlain : List String := ["(", ")", "[", "]", ",", ":", "|", "=>", ":=", "{", "}", "⟨", "⟩", "."]

def qNtPlainAt (xs : List String) (i : Nat) : String :=
  match xs.drop i with
  | x :: _ => x
  | [] => ""

def qNtShape (t : String) : List Char := (((qNtBody t).drop 4).dropWhile (fun c => c != 'x')).drop 1

def qTokText (ts : TL) : String :=
  match tokOf ts with
  | Tok.id s => s
  | Tok.sym s => s
  | _ => ""

def qStartsAtom (ts : TL) : Bool :=
  match tokOf ts with
  | Tok.id s => startsWith s "⁅uL" || !(strEq s "fun" || strEq s "λ" || strEq s "∀" || strEq s "∃" || strEq s "forall" || strEq s "⌐" || qIsOpSym s || qIsTermKw s)
  | Tok.num _ => true
  | Tok.str _ => true
  | Tok.sym s => strEq s "(" || strEq s "@" || strEq s "_" || strEq s "[" || strEq s "·" || strEq s "{"
  | Tok.eof => false

-- 中綴運算子：符號、優先序、右邊的優先序、種類、函式
-- 種類：0 binop%、1 binop_lazy%、2 leftact%、3 rightact%、4 binrel%、5 binrel_no_prop%、6 一般記法、7 →、8 一般記法（引數對調）
structure QOpI where
  osym : String
  oprec : Nat
  orhs : Nat
  okind : Nat
  ofn : String
  deriving Inhabited

def qOps : List QOpI :=
  [QOpI.mk "+" 65 66 0 "HAdd.hAdd", QOpI.mk "-" 65 66 0 "HSub.hSub", QOpI.mk "*" 70 71 0 "HMul.hMul",
   QOpI.mk "/" 70 71 0 "HDiv.hDiv", QOpI.mk "%" 70 71 0 "HMod.hMod", QOpI.mk "^" 75 75 3 "HPow.hPow",
   QOpI.mk "++" 65 66 0 "HAppend.hAppend", QOpI.mk "•" 73 73 2 "HSMul.hSMul",
   QOpI.mk "=" 50 51 4 "Eq", QOpI.mk "≭" 50 51 4 "Ne", QOpI.mk "<" 50 51 4 "LT.lt", QOpI.mk "<=" 50 51 4 "LE.le",
   QOpI.mk ">" 50 51 4 "GT.gt", QOpI.mk ">=" 50 51 4 "GE.ge", QOpI.mk "==" 50 51 5 "BEq.beq", QOpI.mk "!=" 50 51 5 "bne",
   QOpI.mk "⋀" 35 35 6 "And", QOpI.mk "⋁" 30 30 6 "Or", QOpI.mk "↔" 20 21 6 "Iff", QOpI.mk "&&" 35 36 6 "and",
   QOpI.mk "||" 30 31 6 "or", QOpI.mk "::" 67 67 6 "List.cons", QOpI.mk "∘" 90 90 6 "Function.comp",
   QOpI.mk "×" 35 35 6 "Prod", QOpI.mk "∣" 50 51 6 "Dvd.dvd", QOpI.mk "∈" 50 51 8 "Membership.mem",
   QOpI.mk "≍" 50 51 6 "HEq", QOpI.mk "->" 25 25 7 "",
   QOpI.mk "⁅bor⁆" 55 56 0 "HOr.hOr", QOpI.mk "⁅bxor⁆" 58 59 0 "HXor.hXor", QOpI.mk "⁅band⁆" 60 61 0 "HAnd.hAnd",
   QOpI.mk "⁅shl⁆" 75 76 6 "HShiftLeft.hShiftLeft", QOpI.mk "⁅shr⁆" 75 76 6 "HShiftRight.hShiftRight",
   QOpI.mk "⁅fmap⁆" 100 100 6 "Functor.map", QOpI.mk "⁅bind⁆" 55 56 6 "Bind.bind"]

def qFindOp (ts : TL) : Option QOpI :=
  (let t := (match tokOf ts with
     | Tok.sym s => s
     | Tok.id s => s
     | _ => "");
   if strEq t "" then none else (qOps.filter (fun o => strEq o.osym t)).head?)

def qMkOp (o : QOpI) (a : QX) (b : QX) : QX :=
  if o.okind == 6 then QX.app (QX.app (QX.id o.ofn false) a) b
  else if o.okind == 8 then QX.app (QX.app (QX.id o.ofn false) b) a
  else if o.okind == 7 then QX.pi "" 0 a b
  else QX.bop o.okind o.ofn a b

-- 科學記號字面量 2.50 → 尾數 250、小數位數 2
partial def qBraceEnd (r : String) (i : Nat) : Nat :=
  if i >= strLen r || strByte r i == 125 then i else qBraceEnd r (i + 1)

partial def qDigits (t : String) (i : Nat) (acc : Nat) : Nat :=
  if i >= strLen t then acc else qDigits t (i + 1) (acc * 10 + (strByte t i - 48))

-- 科學記號：m × 10^(±e)，跟 Lean 的 decodeScientificLitVal? 一樣（sg = true 表示負指數）
def qSciOf (t0 : String) : QX :=
  (let t := String.intercalate "e" (t0.splitOn "E");
   let ps := t.splitOn "e";
   let mant := (match ps with
     | a :: _ => a
     | [] => t);
   let ex := (match ps with
     | [_, x] => x
     | _ => "");
   let ab := mant.splitOn ".";
   let a := (match ab with
     | x :: _ => x
     | [] => mant);
   let b := (match ab with
     | [_, y] => y
     | _ => "");
   let m := qDigits (a ++ b) 0 0;
   let neg := startsWith ex "-";
   let xd := if neg || startsWith ex "+" then strSub ex 1 (strLen ex) else ex;
   let x := qDigits xd 0 0;
   let fr := strLen b;
   if neg then QX.sci m true (x + fr)
   else if x >= fr then QX.sci m false (x - fr)
   else QX.sci m true (fr - x))

partial def qMkFnN (ns : List String) (b : QX) : QX :=
  match ns with
  | [] => b
  | n :: r => QX.fn n 0 QX.hole (qMkFnN r b)

-- (· + 1)：括號裡的 · 依序換成 fun 的參數
partial def qCdotN (x : QX) : Nat :=
  match x with
  | QX.id n _ => if strEq n "·" then 1 else 0
  | QX.app f a => qCdotN f + qCdotN a
  | QX.fn _ _ t b => qCdotN t + qCdotN b
  | QX.pi _ _ t b => qCdotN t + qCdotN b
  | QX.ascr e t => qCdotN e + qCdotN t
  | QX.dot e _ => qCdotN e
  | QX.bop _ _ a b => qCdotN a + qCdotN b
  | QX.uop _ a => qCdotN a
  | QX.lt _ t v b => qCdotN t + qCdotN v + qCdotN b
  | _ => 0

def qHeadS (ns : List String) : String :=
  match ns with
  | n :: _ => n
  | [] => "x✝"

structure QXL where
  xx : QX
  xl : List String
  deriving Inhabited

partial def qCdotRep (x : QX) (ns : List String) : QXL :=
  match x with
  | QX.id n _ => if strEq n "·" then QXL.mk (QX.id (qHeadS ns) false) (ns.drop 1) else QXL.mk x ns
  | QX.app f a => (let r1 := qCdotRep f ns; let r2 := qCdotRep a r1.xl; QXL.mk (QX.app r1.xx r2.xx) r2.xl)
  | QX.fn n bi t b => (let r1 := qCdotRep t ns; let r2 := qCdotRep b r1.xl; QXL.mk (QX.fn n bi r1.xx r2.xx) r2.xl)
  | QX.pi n bi t b => (let r1 := qCdotRep t ns; let r2 := qCdotRep b r1.xl; QXL.mk (QX.pi n bi r1.xx r2.xx) r2.xl)
  | QX.ascr e t => (let r1 := qCdotRep e ns; let r2 := qCdotRep t r1.xl; QXL.mk (QX.ascr r1.xx r2.xx) r2.xl)
  | QX.dot e f => (let r1 := qCdotRep e ns; QXL.mk (QX.dot r1.xx f) r1.xl)
  | QX.bop k f a b => (let r1 := qCdotRep a ns; let r2 := qCdotRep b r1.xl; QXL.mk (QX.bop k f r1.xx r2.xx) r2.xl)
  | QX.uop f a => (let r1 := qCdotRep a ns; QXL.mk (QX.uop f r1.xx) r1.xl)
  | QX.lt n t v b => (let r1 := qCdotRep t ns; let r2 := qCdotRep v r1.xl; let r3 := qCdotRep b r2.xl; QXL.mk (QX.lt n r1.xx r2.xx r3.xx) r3.xl)
  | _ => QXL.mk x ns

partial def qCdotNames (k : Nat) (i : Nat) : List String :=
  if i > k then [] else ("x" ++ toString i ++ "✝") :: qCdotNames k (i + 1)

def qCdot (x : QX) : QX :=
  (let k := qCdotN x;
   if k == 0 then x
   else (let ns := if k == 1 then ["x✝"] else qCdotNames k 1;
     qMkFnN ns (qCdotRep x ns).xx))

structure QPL where
  pxs : List QX
  prl : TL
  deriving Inhabited

structure QPA where
  palts : QAl
  par : TL
  deriving Inhabited

-- [a, b] => List.cons a (List.cons b List.nil)
partial def qMkList (xs : List QX) : QX :=
  match xs with
  | [] => QX.id "List.nil" false
  | x :: r => QX.app (QX.app (QX.id "List.cons" false) x) (qMkList r)

-- (a, b, c) => Prod.mk a (Prod.mk b c)
partial def qMkTuple (xs : List QX) : QX :=
  match xs with
  | [] => QX.err "空的 tuple"
  | [x] => x
  | x :: r => QX.app (QX.app (QX.id "Prod.mk" false) x) (qMkTuple r)

partial def qMkFn (bs : List QBd) (b : QX) : QX :=
  match bs with
  | [] => b
  | d :: r => QX.fn d.bn d.bb d.bt (qMkFn r b)

-- acc 是反序的；最前面那些沒有型別的綁定子都設成 t，回傳正序
partial def qSetBdTy (acc : List QBd) (t : QX) (done : List QBd) : List QBd :=
  match acc with
  | [] => done
  | d :: r => (match d.bt with
    | QX.hole => if d.bb == 0 then qSetBdTy r t (QBd.mk d.bn 0 t :: done) else acc.reverse ++ done
    | _ => acc.reverse ++ done)

partial def qMkPi (bs : List QBd) (b : QX) : QX :=
  match bs with
  | [] => b
  | d :: r => QX.pi d.bn d.bb d.bt (qMkPi r b)

partial def qIdsUntil (ts : TL) (acc : List String) : QPB :=
  match tokOf ts with
  | Tok.id s => if qIsKwd s then QPB.mk (acc.reverse.map (fun n => QBd.mk n 0 QX.hole)) ts else qIdsUntil (restOf ts) (s :: acc)
  | Tok.sym s => if strEq s "_" then qIdsUntil (restOf ts) ("_" :: acc) else QPB.mk (acc.reverse.map (fun n => QBd.mk n 0 QX.hole)) ts
  | _ => QPB.mk (acc.reverse.map (fun n => QBd.mk n 0 QX.hole)) ts

partial def qNatL (n : Nat) : QL := if n == 0 then QL.zero else QL.succ (qNatL (n - 1))

-- v3.10：universe level 的語法：數字、_、名稱、(l)、max a b、imax a b、l + n
structure QLP where
  lp : QL
  lr : TL
  lok : Bool
  deriving Inhabited

partial def qLAddN (l : QL) (n : Nat) : QL := if n == 0 then l else qLAddN (QL.succ l) (n - 1)

mutual

partial def qpLvlAtom (ts : TL) : QLP :=
  match tokOf ts with
  | Tok.num n => QLP.mk (qNatL n) (restOf ts) true
  | Tok.id x =>
    if strEq x "_" then QLP.mk (QL.param "_") (restOf ts) true
    else if qIsKwd x || qIsTermKw x || strEq x "max" || strEq x "imax" || strEq x "Type" || strEq x "Sort" || strEq x "Prop" then QLP.mk QL.zero ts false
    else QLP.mk (QL.param x) (restOf ts) true
  | Tok.sym x =>
    if strEq x "_" then QLP.mk (QL.param "_") (restOf ts) true
    else if strEq x "(" then
      (let l := qpLvl (restOf ts);
       if l.lok && qTok l.lr ")" then QLP.mk l.lp (restOf l.lr) true else QLP.mk QL.zero ts false)
    else QLP.mk QL.zero ts false
  | _ => QLP.mk QL.zero ts false

partial def qpLvl (ts : TL) : QLP :=
  if isKw (tokOf ts) "max" || isKw (tokOf ts) "imax" then
    (let a := qpLvlAtom (restOf ts);
     let b := qpLvlAtom a.lr;
     if a.lok && b.lok then QLP.mk (if isKw (tokOf ts) "max" then QL.max a.lp b.lp else QL.imax a.lp b.lp) b.lr true
     else QLP.mk QL.zero ts false)
  else
    (let a := qpLvlAtom ts;
     if a.lok && qTok a.lr "+" then
       (match tokOf (restOf a.lr) with
        | Tok.num n => QLP.mk (qLAddN a.lp n) (restOf (restOf a.lr)) true
        | _ => a)
     else a)

partial def qpTerm (ts : TL) : QP :=
  if qTok ts "fun" || qTok ts "λ" then
    (let b := qpBinders (restOf ts) [];
     if qTok b.pbr "=>" then
       (let body := qpTerm (restOf b.pbr); QP.mk (qMkFn b.pbs body.px) body.pr)
     else QP.mk (QX.err "fun 後面需要 =>") b.pbr)
  else if qTok ts "∀" || qTok ts "forall" then
    (let b := qpBinders (restOf ts) [];
     if qTok b.pbr "," then
       (let body := qpTerm (restOf b.pbr); QP.mk (qMkPi b.pbs body.px) body.pr)
     else QP.mk (QX.err "∀ 後面需要 ,") b.pbr)
  else if qTok ts "∃" || qTok ts "exists" then
    (let b := qpBinders (restOf ts) [];
     if qTok b.pbr "," then
       (let body := qpTerm (restOf b.pbr);
        QP.mk (b.pbs.foldr (fun d acc => QX.app (QX.id "Exists" false) (QX.fn d.bn 0 d.bt acc)) body.px) body.pr)
     else QP.mk (QX.err "∃ 後面需要 ,") b.pbr)
  else if qTok ts "if" then qpIf (restOf ts)
  else if qTok ts "match" then qpMatch (restOf ts)
  else if qTok ts "do" then qpDo (restOf ts)
  else if qTok ts "let" || qTok ts "have" then qpLet (restOf ts) (qTok ts "have") (qTCol ts)
  else if qTok ts "show" then
    (let t := qpTerm (restOf ts);
     if qTok t.pr "from" then (let e := qpTerm (restOf t.pr); QP.mk (QX.lt "this⁑" t.px e.px (QX.id "this" false)) e.pr)
     else QP.mk (QX.err "show 後面需要 from") t.pr)
  else qpArrow ts

-- match d1, d2 with | p1, p2 => rhs | …
partial def qpMatch (ts : TL) : QP :=
  (let ds := qpMatchDs ts [];
   if !(qTok ds.prl "with") then QP.mk (QX.err "match 需要 with") ds.prl
   else (let al := qpAlts (restOf ds.prl); QP.mk (QX.mt (qxsOf ds.pxs) al.palts) al.par))

partial def qpMatchDs (ts : TL) (acc : List QX) : QPL :=
  (let e := qpTerm ts;
   if qTok e.pr "," then qpMatchDs (restOf e.pr) (e.px :: acc) else QPL.mk (e.px :: acc).reverse e.pr)

-- 分支：| p1, p2 => rhs
partial def qpAlts (ts : TL) : QPA :=
  if qTok ts "|" then
    (let ps := qpMatchDs (restOf ts) [];
     if !(qTok ps.prl "=>") then QPA.mk (QAl.cons QXs.nil (QX.err "match 分支需要 =>") QAl.nil) ps.prl
     else
       (let r := qpTerm (restOf ps.prl);
        let rest := qpAlts r.pr;
        QPA.mk (QAl.cons (qxsOf ps.pxs) r.px rest.palts) rest.par))
  else QPA.mk QAl.nil ts

-- if c then t else e → ite；if h : c then t else e → dite
partial def qpIf (ts : TL) : QP :=
  (let hd := (match tokOf ts with
     | Tok.id h => if qTok (restOf ts) ":" then h else ""
     | _ => "");
   let ts1 := if strEq hd "" then ts else restOf (restOf ts);
   let c := qpTerm ts1;
   if !(qTok c.pr "then") then QP.mk (QX.err "if 後面需要 then") c.pr
   else
     (let t := qpTerm (restOf c.pr);
      if !(qTok t.pr "else") then QP.mk (QX.err "if 需要 else") t.pr
      else
        (let e := qpTerm (restOf t.pr);
         if strEq hd "" then QP.mk (QX.app (QX.app (QX.app (QX.id "ite" false) c.px) t.px) e.px) e.pr
         else QP.mk (QX.app (QX.app (QX.app (QX.id "dite" false) c.px) (QX.fn hd 0 QX.hole t.px)) (QX.fn hd 0 QX.hole e.px)) e.pr)))

-- let x : T := v; b（have 的名稱加上 ⁑ 標記）
partial def qpLet (ts : TL) (hv : Bool) (col : Nat) : QP :=
  (let nm0 := (match tokOf ts with
     | Tok.id n => if qTok (restOf ts) ":" || qTok (restOf ts) ":=" then n else ""
     | _ => "");
   let nm := if strEq nm0 "" then "this" else nm0;
   let ts1 := if strEq nm0 "" then ts else restOf ts;
   let ty := if qTok ts1 ":" then qpTerm (restOf ts1) else QP.mk QX.hole ts1;
   if !(qTok ty.pr ":=") then QP.mk (QX.err "let 需要 :=") ty.pr
   else
     (let cut := qTCutCol (restOf ty.pr) col 0 TL.nil;
      let vc := (match cut with | (x, _) => qpTerm x);
      let v := if isEof (tokOf vc.pr) && !(isEof (tokOf (match cut with | (_, r) => r))) then QP.mk vc.px (match cut with | (_, r) => r) else qpTerm (restOf ty.pr);
      let ts2 := if qTok v.pr ";" then restOf v.pr else v.pr;
      let b := qpTerm ts2;
      QP.mk (QX.lt (if hv then nm ++ "⁑" else nm) ty.px v.px b.px) b.pr))

-- 切到下一個在 col 欄或更左邊開頭的行（Lean 的 checkColGt）
partial def qTCutCol (ts : TL) (col : Nat) (d : Nat) (acc : TL) : (TL × TL) :=
  if isEof (tokOf ts) then (qTRevGo acc TL.nil, ts)
  else if d == 0 && qTLineStart ts && qTCol ts <= col  then (qTRevGo acc TL.nil, ts)
  else
    (match ts with
     | TL.cons t p r => qTCutCol r col (if qTOpen ts then d + 1 else if qTClose ts then d - 1 else d) (TL.cons t p acc)
     | TL.nil => (qTRevGo acc TL.nil, TL.nil))

-- v3.12 do 區塊：依欄位切出元素（splitGo），每個元素各自剖析
partial def qpDo (ts : TL) : QP :=
  (let r := qpDoEls ts (posCol ts) [];
   QP.mk (QX.dob (qxsOf r.pxs) QDK.pur QDK.pur []) r.prl)

partial def qpDoEls (ts : TL) (bc : Nat) (acc : List QX) : QPL :=
  if isEofTL ts then QPL.mk acc.reverse ts
  else
    (let sp := splitGo ts bc TL.nil;
     let el := qpDoEl sp.sp;
     let cur := skipCount ts (tlCount sp.sp - tlCount el.pr);
     if qTok cur ";" then qpDoEls (restOf cur) bc (el.px :: acc)
     else if continuesBlock cur bc then qpDoEls cur bc (el.px :: acc)
     else QPL.mk (el.px :: acc).reverse cur)

-- 巢狀的 do 序列（then／else／for 本體），可以有前導的 do
partial def qpDoSeq (ts : TL) : QP :=
  if qTok ts "do" then qpDo (restOf ts) else qpDo ts

-- 元素：let／let mut／have（種類 0／1／2）、let x ← e（3／4）、x := e（5）、x ← e（6）放在 QX.lt 的本體 QX.num；
-- return／break／continue／if／unless／for 用標記名稱的套用
partial def qpDoEl (ts : TL) : QP :=
  if qTok ts "let" || qTok ts "have" then
    (let hv := qTok ts "have";
     let mt := qTok (restOf ts) "mut";
     let ts1 := if mt then restOf (restOf ts) else restOf ts;
     match tokOf ts1 with
     | Tok.id n =>
       (let ty := if qTok (restOf ts1) ":" then qpTerm (restOf (restOf ts1)) else QP.mk QX.hole (restOf ts1);
        if qTok ty.pr ":=" then
          (let v := qpTerm (restOf ty.pr); QP.mk (QX.lt n ty.px v.px (QX.num (if hv then 2 else if mt then 1 else 0))) v.pr)
        else if qTok ty.pr "<-" then
          (let r0 := restOf ty.pr;
           let v := if qTok r0 "if" || qTok r0 "match" || qTok r0 "do" then qpDoEl r0 else qpTerm r0;
           QP.mk (QX.lt n ty.px v.px (QX.num (if mt then 4 else 3))) v.pr)
        else QP.mk (QX.err "do 的 let 需要 := 或 ←") ty.pr)
     | _ => QP.mk (QX.err "do 的 let 需要名稱") ts1)
  else if qTok ts "return" then
    (if isEofTL (restOf ts) || qTok (restOf ts) ";" then QP.mk (QX.app (QX.id "‹ret›" false) (QX.id "Unit.unit" false)) (restOf ts)
     else (let e := qpTerm (restOf ts); QP.mk (QX.app (QX.id "‹ret›" false) e.px) e.pr))
  else if qTok ts "break" then QP.mk (QX.id "‹break›" false) (restOf ts)
  else if qTok ts "continue" then QP.mk (QX.id "‹continue›" false) (restOf ts)
  else if qTok ts "if" then qpDoIf (restOf ts)
  else if qTok ts "do" then qpDo (restOf ts)
  else if qTok ts "match" then
    (let ds := qpMatchDs (restOf ts) [];
     if !(qTok ds.prl "with") then QP.mk (QX.err "match 需要 with") ds.prl
     else (let al := qpDoAlts (restOf ds.prl); QP.mk (QX.app (QX.id "‹match›" false) (QX.mt (qxsOf ds.pxs) al.palts)) al.par))
  else if qTok ts "unless" then
    (let c := qpTerm (restOf ts);
     if !(qTok c.pr "do") then QP.mk (QX.err "unless 需要 do") c.pr
     else (let b := qpDo (restOf c.pr);
       QP.mk (QX.app (QX.app (QX.app (QX.id "‹if›" false) c.px) (QX.dob QXs.nil QDK.pur QDK.pur [])) b.px) b.pr))
  else if qTok ts "for" then
    (match tokOf (restOf ts) with
     | Tok.id x =>
       (if !(qTok (restOf (restOf ts)) "in") then QP.mk (QX.err "for 需要 in") (restOf ts)
        else (let xs := qpTerm (restOf (restOf (restOf ts)));
          if !(qTok xs.pr "do") then QP.mk (QX.err "for 需要 do") xs.pr
          else (let b := qpDo (restOf xs.pr);
            QP.mk (QX.app (QX.app (QX.id "‹for›" false) xs.px) (QX.fn x 0 QX.hole b.px)) b.pr)))
     | _ => QP.mk (QX.err "for 需要變數") (restOf ts))
  else
    (match tokOf ts with
     | Tok.id n =>
       (if qTok (restOf ts) ":=" then (let v := qpTerm (restOf (restOf ts)); QP.mk (QX.lt n QX.hole v.px (QX.num 5)) v.pr)
        else if qTok (restOf ts) "<-" then (let v := qpTerm (restOf (restOf ts)); QP.mk (QX.lt n QX.hole v.px (QX.num 6)) v.pr)
        else qpTerm ts)
     | _ => qpTerm ts)

-- do 裡的 match：右邊是 do 序列
partial def qpDoAlts (ts : TL) : QPA :=
  if qTok ts "|" then
    (let ps := qpMatchDs (restOf ts) [];
     if !(qTok ps.prl "=>") then QPA.mk (QAl.cons QXs.nil (QX.err "match 分支需要 =>") QAl.nil) ps.prl
     else
       (let r := qpDoSeq (restOf ps.prl);
        let rest := qpDoAlts r.pr;
        QPA.mk (QAl.cons (qxsOf ps.pxs) r.px rest.palts) rest.par))
  else QPA.mk QAl.nil ts

-- if c then 序列 [else if … | else 序列]；if h : c 用 dite
partial def qpDoIf (ts : TL) : QP :=
  (let hd := (match tokOf ts with
     | Tok.id h => if qTok (restOf ts) ":" then h else ""
     | _ => "");
   let ts1 := if strEq hd "" then ts else restOf (restOf ts);
   let c := qpTerm ts1;
   if !(qTok c.pr "then") then QP.mk (QX.err "if 後面需要 then") c.pr
   else
     (let t := qpDoSeq (restOf c.pr);
      let hx := QX.id ("‹if›" ++ hd) false;
      if qTok t.pr "else" then
        (if qTok (restOf t.pr) "if" then
           (let e := qpDoIf (restOf (restOf t.pr));
            QP.mk (QX.app (QX.app (QX.app hx c.px) t.px) (QX.dob (QXs.cons e.px QXs.nil) QDK.pur QDK.pur [])) e.pr)
         else (let e := qpDoSeq (restOf t.pr); QP.mk (QX.app (QX.app (QX.app hx c.px) t.px) e.px) e.pr))
      else QP.mk (QX.app (QX.app (QX.app hx c.px) t.px) (QX.dob QXs.nil QDK.pur QDK.pur [])) t.pr))

-- 綁定子群：x、(x y : A)、{x : A}、[A]、⦃x : A⦄
partial def qpBinders (ts : TL) (acc : List QBd) : QPB :=
  if qTok ts "(" || qTok ts "{" || qTok ts "⦃" || qTok ts "[" then
    (let bi := if qTok ts "(" then 0 else if qTok ts "{" then 1 else if qTok ts "⦃" then 2 else 3;
     let close := if bi == 0 then ")" else if bi == 1 then "}" else if bi == 2 then "⦄" else "]";
     if bi == 3 then
       (let t := qpTerm (restOf ts);
        if qTok t.pr "]" then qpBinders (restOf t.pr) (QBd.mk "inst._@.0" 3 t.px :: acc) else QPB.mk acc t.pr)
     else
       (let ns := qIdsUntil (restOf ts) [];
        if qTok ns.pbr ":" then
          (let t := qpTerm (restOf ns.pbr);
           if qTok t.pr close then qpBinders (restOf t.pr) ((ns.pbs.map (fun d => QBd.mk d.bn bi t.px)).reverse ++ acc)
           else QPB.mk acc t.pr)
        else if qTok ns.pbr close then qpBinders (restOf ns.pbr) ((ns.pbs.map (fun d => QBd.mk d.bn bi QX.hole)).reverse ++ acc)
        else QPB.mk acc ns.pbr))
  else
    (match tokOf ts with
     | Tok.id s => if qIsKwd s then QPB.mk acc.reverse ts else qpBindersTy (restOf ts) (QBd.mk s 0 QX.hole :: acc)
     | Tok.sym s => if strEq s "_" then qpBinders (restOf ts) (QBd.mk "x✝" 0 QX.hole :: acc) else QPB.mk acc.reverse ts
     | _ => QPB.mk acc.reverse ts)

-- 不加括號的綁定子後面可以有 : T（∀ n : Nat, p）
partial def qpBindersTy (ts : TL) (acc : List QBd) : QPB :=
  if qTok ts ":" then
    (let t := qpTerm (restOf ts);
     QPB.mk (qSetBdTy acc t.px []) t.pr)
  else qpBinders ts acc

-- 依值箭頭 (x : A) → B，或運算子表達式
partial def qpArrow (ts : TL) : QP :=
  match qpDep ts with
  | some b => (let body := qpTerm (restOf b.pbr); QP.mk (qMkPi b.pbs body.px) body.pr)
  | none => qpOp ts 0

partial def qpDep (ts : TL) : Option QPB :=
  if qTok ts "(" || qTok ts "{" || qTok ts "⦃" || qTok ts "[" then
    (let b := qpBinders ts [];
     if qTok b.pbr "->" && !b.pbs.isEmpty && qBdTyped b.pbs then some b else none)
  else none

partial def qBdTyped (bs : List QBd) : Bool :=
  match bs with
  | [] => true
  | d :: r => (match d.bt with
    | QX.hole => false
    | _ => qBdTyped r)

-- 開頭：fun／∀、前綴運算子、依值箭頭或函式套用
partial def qpLead (ts : TL) : QP :=
  if qTok ts "fun" || qTok ts "λ" || qTok ts "∀" || qTok ts "forall" || qTok ts "match" then qpTerm ts
  else if qTok ts "-" then (let a := qpOp (restOf ts) 75; QP.mk (QX.uop "Neg.neg" a.px) a.pr)
  else if qTok ts "⌐" then (let a := qpOp (restOf ts) 40; QP.mk (QX.app (QX.id "Not" false) a.px) a.pr)
  else if qTok ts "!" then (let a := qpOp (restOf ts) 40; QP.mk (QX.app (QX.id "not" false) a.px) a.pr)
  else (match qpDep ts with
    | some b => (let body := qpTerm (restOf b.pbr); QP.mk (qMkPi b.pbs body.px) body.pr)
    | none => qpApp ts)

-- 運算子優先序剖析（Pratt）
partial def qpOp (ts : TL) (minp : Nat) : QP := qpOpMore (qpLead ts) minp

partial def qpOpMore (l : QP) (minp : Nat) : QP :=
  (let t := qTokText l.pr;
   if startsWith t "⁅uT" then
     (if qNtPrec t < minp then l
      else (let r := qpNtShape (restOf l.pr) (qNtShape t) [l.px];
        qpOpMore (QP.mk (r.pxs.foldl (fun acc a => QX.app acc a) (QX.id ("‹nt›" ++ qNtIdx t) false)) r.prl) minp))
   else qpOpMore0 l minp)

partial def qpOpMore0 (l : QP) (minp : Nat) : QP :=
  match qFindOp l.pr with
  | some o =>
    if o.oprec < minp then l
    else (let r := qpOp (restOf l.pr) o.orhs; qpOpMore (QP.mk (qMkOp o l.px r.px) r.pr) minp)
  | none => l

partial def qpApp (ts : TL) : QP :=
  (let f := qpAtom ts;
   qpAppMore f)

partial def qpAppMore (f : QP) : QP :=
  if qStartsAtom f.pr then
    (let a := qpAtom f.pr; qpAppMore (QP.mk (QX.app f.px a.px) a.pr))
  else f

partial def qpAtom (ts : TL) : QP := qpPost (qpAtom0 ts)

-- 後綴欄位記號 e.f
partial def qpPost (p : QP) : QP :=
  if qTok p.pr "." || qTok p.pr "#dot" then
    (match tokOf (restOf p.pr) with
     | Tok.id f => qpPost (QP.mk ((f.splitOn ".").foldl (fun acc g => QX.dot acc g) p.px) (restOf (restOf p.pr)))
     | _ => p)
  else if qTok p.pr "[idx" then
    (let i := qpTerm (restOf p.pr);
     if !(qTok i.pr "]") then QP.mk (QX.err "缺少 ]") i.pr
     else
       (let r := restOf i.pr;
        if qTok r "!" then qpPost (QP.mk (QX.app (QX.app (QX.id "GetElem?.getElem!" false) p.px) i.px) (restOf r))
        else if qTok r "?" then qpPost (QP.mk (QX.app (QX.app (QX.id "GetElem?.getElem?" false) p.px) i.px) (restOf r))
        else qpPost (QP.mk (QX.app (QX.app (QX.app (QX.id "GetElem.getElem" false) p.px) i.px) (QX.id "‹get_elem›" false)) r)))
  else p

-- 以逗號分隔的項，直到 close
partial def qpCommas (ts : TL) (close : String) (acc : List QX) : QPL :=
  (let e := qpTerm ts;
   if qTok e.pr "," then qpCommas (restOf e.pr) close (e.px :: acc)
   else if qTok e.pr close then QPL.mk (e.px :: acc).reverse (restOf e.pr)
   else QPL.mk [QX.err ("缺少 " ++ close)] e.pr)

-- s!"a{x}b"：字串片段與 {…} 片段 → toString "a" ++ toString x ++ toString "b"
partial def qInterpParts (r : String) (i : Nat) (st : Nat) (acc : List QX) : List QX :=
  if i >= strLen r then (if i > st then acc ++ [QX.app (QX.id "toString" false) (QX.str (strSub r st i))] else acc)
  else if strByte r i == 123 then
    (let j := qBraceEnd r (i + 1);
     let lit := if i > st then [QX.app (QX.id "toString" false) (QX.str (strSub r st i))] else [];
     let e := qpTerm (lexFrom (strSub r (i + 1) j) 0);
     qInterpParts r (j + 1) (j + 1) (acc ++ lit ++ [QX.app (QX.id "toString" false) e.px]))
  else qInterpParts r (i + 1) st acc

partial def qInterp (r : String) : QX :=
  match qInterpParts r 0 0 [] with
  | [] => QX.str ""
  | x :: rest => rest.foldl (fun acc y => QX.bop 0 "HAppend.hAppend" acc y) x

-- 結構實例 { s with f := e, … : T }：‹sinst›旗標:f1,f2 套用在 [s] e1 e2 … [T]（旗標 w 有來源、t 有型別）
partial def qpSIMk (ns : List String) (vs : List QX) (src : List QX) (fl : String) (ty : List QX) (r : TL) : QP :=
  QP.mk ((src ++ vs.reverse ++ ty).foldl (fun acc a => QX.app acc a)
    (QX.id ("‹sinst›" ++ (if src.isEmpty then "" else "w") ++ fl ++ ":" ++ String.intercalate "," ns.reverse) false)) r

partial def qpSIFields (ts : TL) (ns : List String) (vs : List QX) (src : List QX) : QP :=
  (let mk := qpSIMk ns vs src;
   if qTok ts "}" then mk "" [] (restOf ts)
   else if qTok ts ":" then
     (let t := qpTerm (restOf ts);
      if qTok t.pr "}" then mk "t" [t.px] (restOf t.pr) else QP.mk (QX.err "缺少 }") t.pr)
   else
     (match tokOf ts with
      | Tok.id f =>
        if qTok (restOf ts) ":=" then
          (let v := qpTerm (restOf (restOf ts));
           let r := if qTok v.pr "," then restOf v.pr else v.pr;
           qpSIFields r (f :: ns) (v.px :: vs) src)
        else if qTok (restOf ts) "," then qpSIFields (restOf (restOf ts)) (f :: ns) (QX.id f false :: vs) src
        else if qTok (restOf ts) "}" then qpSIFields (restOf ts) (f :: ns) (QX.id f false :: vs) src
        else QP.mk (QX.err "結構實例需要 欄位 := 值") ts
      | _ => QP.mk (QX.err "結構實例需要 欄位 := 值") ts))

partial def qpSInst (ts : TL) : QP :=
  (match tokOf ts with
   | Tok.id _ =>
     if qTok (restOf ts) ":=" || qTok (restOf ts) "," || qTok (restOf ts) "}" then qpSIFields ts [] [] []
     else
       (let e := qpTerm ts;
        if qTok e.pr "with" then qpSIFields (restOf e.pr) [] [] [e.px] else QP.mk (QX.err "無法剖析 {") e.pr)
   | _ =>
     if qTok ts "}" || qTok ts ":" then qpSIFields ts [] [] []
     else
       (let e := qpTerm ts;
        if qTok e.pr "with" then qpSIFields (restOf e.pr) [] [] [e.px] else QP.mk (QX.err "無法剖析 {") e.pr))

-- 記法的其餘部分：引數依優先序剖析、符號要對上
partial def qpNtShape (ts : TL) (sh : List Char) (acc : List QX) : QPL :=
  match sh with
  | k :: r =>
    if k == 'a' then (let e := qpOp ts (qNtDig (r.take 4)); qpNtShape e.pr (r.drop 4) (e.px :: acc))
    else if k == 'p' then
      (if strEq (qTokText ts) (qNtPlainAt qNtPlain (qNtDig (r.take 4))) then qpNtShape (restOf ts) (r.drop 4) acc
       else QPL.mk [QX.err "記法缺少符號"] ts)
    else if k == 's' then
      (if strEq (qTokText ts) ("⁅us" ++ qCharsS (r.take 4) ++ "⁆") then qpNtShape (restOf ts) (r.drop 4) acc
       else QPL.mk [QX.err "記法缺少符號"] ts)
    else QPL.mk acc.reverse ts
  | [] => QPL.mk acc.reverse ts

partial def qpAtom0 (ts : TL) : QP :=
  match tokOf ts with
  | Tok.id s =>
    if strEq s "by" then (match qTacBlk (restOf ts) with | (b, r) => QP.mk (QX.tac b) r)
    else if startsWith s "⁅uL" then
      (let r := qpNtShape (restOf ts) (qNtShape s) [];
       QP.mk (r.pxs.foldl (fun acc a => QX.app acc a) (QX.id ("‹nt›" ++ qNtIdx s) false)) r.prl)
    else qpAtom1 ts
  | _ => qpAtom1 ts

partial def qpAtom1 (ts : TL) : QP :=
  match tokOf ts with
  | Tok.num n => QP.mk (QX.num n) (restOf ts)
  | Tok.str s => QP.mk (QX.str s) (restOf ts)
  | Tok.id s =>
    if strEq s "_" then QP.mk QX.hole (restOf ts)
    else if startsWith s "#F:" then QP.mk (qSciOf (strSub s 3 (strLen s))) (restOf ts)
    else if startsWith s "s!" then QP.mk (qInterp (strSub s 2 (strLen s))) (restOf ts)
    else if startsWith s "#C:" then QP.mk (QX.pre (QE.app (QE.cn "Char.ofNat" QLs.nil) (QE.lit (qDigits (strSub s 3 (strLen s)) 0 0))) (QE.cn "Char" QLs.nil)) (restOf ts)
    else if strEq s "Prop" then QP.mk (QX.sort false QL.zero) (restOf ts)
    else if strEq s "Type" || strEq s "Sort" then
      (let lp := qpLvlAtom (restOf ts);
       if lp.lok then QP.mk (QX.sort (strEq s "Type") lp.lp) lp.lr
       else QP.mk (QX.sort (strEq s "Type") QL.zero) (restOf ts))
    else QP.mk (QX.id s false) (restOf ts)
  | Tok.sym s =>
    if strEq s "@" then
      (match tokOf (restOf ts) with
       | Tok.id n => QP.mk (QX.id n true) (restOf (restOf ts))
       | _ => QP.mk (QX.err "@ 後面需要名稱") (restOf ts))
    else if strEq s "_" then QP.mk QX.hole (restOf ts)
    else if strEq s "·" then QP.mk (QX.id "·" false) (restOf ts)
    else if strEq s "[" then
      (if qTok (restOf ts) "]" then QP.mk (QX.id "List.nil" false) (restOf (restOf ts))
       else (let l := qpCommas (restOf ts) "]" []; QP.mk (qMkList l.pxs) l.prl))
    else if strEq s "#[" then
      (if qTok (restOf ts) "]" then QP.mk (QX.app (QX.id "List.toArray" false) (QX.id "List.nil" false)) (restOf (restOf ts))
       else (let l := qpCommas (restOf ts) "]" []; QP.mk (QX.app (QX.id "List.toArray" false) (qMkList l.pxs)) l.prl))
    else if strEq s "⟨" then
      (if qTok (restOf ts) "⟩" then QP.mk (QX.id "⟨⟩" false) (restOf (restOf ts))
       else (let l := qpCommas (restOf ts) "⟩" []; QP.mk (l.pxs.foldl (fun acc a => QX.app acc a) (QX.id "⟨⟩" false)) l.prl))
    else if strEq s "{" then qpSInst (restOf ts)
    else if strEq s "(" && qTok (restOf ts) ")" then QP.mk (QX.id "Unit.unit" false) (restOf (restOf ts))
    else if strEq s "(" && qTok (restOf ts) "<-" then
      (let e := qpTerm (restOf (restOf ts));
       if qTok e.pr ")" then QP.mk (QX.app (QX.id "‹lift›" false) e.px) (restOf e.pr) else QP.mk (QX.err "缺少 )") e.pr)
    else if strEq s "(" then
      (let e := qpTerm (restOf ts);
       if qTok e.pr ")" then QP.mk (qCdot e.px) (restOf e.pr)
       else if qTok e.pr "," then
         (let l := qpCommas (restOf e.pr) ")" []; QP.mk (qMkTuple (e.px :: l.pxs)) l.prl)
       else if qTok e.pr ":" then
         (let t := qpTerm (restOf e.pr);
          if qTok t.pr ")" then QP.mk (QX.ascr e.px t.px) (restOf t.pr) else QP.mk (QX.err "缺少 )") t.pr)
       else QP.mk (QX.err "缺少 )") e.pr)
    else QP.mk (QX.err ("無法剖析 " ++ s)) (restOf ts)
  | Tok.eof => QP.mk (QX.err "意外的結尾") ts
end

-- ---- elaborator ----
structure QER where
  ee : QE
  et : QE
  es : QS
  deriving Inhabited

def qSIBad (s : QS) (m : String) : QER := QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s m)

-- 常數：每個 universe 參數一個新的 level metavariable（同 Lean 的 mkFreshLevelMVars，最後一個參數的編號最小）
partial def qFreshLs (s : QS) (ps : List String) (acc : List QL) : QER :=
  match ps with
  | [] => QER.mk (QE.cn "" (qlsOf acc)) (QE.sort QL.zero) s
  | _ :: r => qFreshLs (qNewLMv s) r (QL.mv s.nx :: acc)

def qLsOf (e : QE) : QLs :=
  match e with
  | QE.cn _ ls => ls
  | _ => QLs.nil

-- 新的 metavariable ?m : t
def qMkMv (s : QS) (t : QE) : QER := QER.mk (QE.mv s.nx) t (qNewMv s t)

-- 函式套用中的 [..] 參數：先放進待解清單，套用完再合成
def qMkPendMv (s : QS) (t : QE) : QER :=
  (let m := qMkMv s t; QER.mk m.ee t { m.es with pend := m.es.pend ++ [m.es.nx - 1] })


-- 新的型別 metavariable ?m : Sort ?u
def qMkTyMv (s : QS) : QER :=
  (let u := s.nx;
   let s1 := qNewLMv s;
   qMkMv s1 (QE.sort (QL.mv u)))

-- 補上前面的隱式參數（直到第一個明確參數）
partial def qInsImpl (r : QER) : QER :=
  match qWhnf r.es r.et with
  | QE.pi _ bi t b =>
    if bi == 0 then r
    else (let m := if bi == 3 then qMkPendMv r.es t else qMkMv r.es t; qInsImpl (QER.mk (QE.app r.ee m.ee) (qeInst b 0 m.ee) m.es))
  | _ => r

def qDotHead (t : QE) : String :=
  match qeHead t with
  | QE.cn c _ => c
  | _ => ""

-- 第一個型別頭部為 c 的明確參數之前有幾個明確參數
partial def qDotPos (t : QE) (c : String) (k : Nat) : Nat :=
  match t with
  | QE.pi _ bi d b =>
    if bi == 0 then (if strEq (qDotHead d) c then k else qDotPos b c (k + 1)) else qDotPos b c k
  | _ => 0

-- 名稱：先找常數本身，再找 export 的別名
-- v3.10：目前的 namespace（由內而外）、根、open 的 namespace、export 的別名
partial def qNsPrefixes (ns : String) : List String :=
  if strEq ns "" then []
  else (let cs := ns.splitOn ".";
    ns :: qNsPrefixes (String.intercalate "." (cs.take (cs.length - 1))))

partial def qFirstIn (env : QEnv) (ps : List String) (n : String) : String :=
  match ps with
  | [] => ""
  | p :: r => if (qFind env (p ++ "." ++ n)).qok then p ++ "." ++ n else qFirstIn env r n

partial def qResolve (env : QEnv) (n : String) : String :=
  if startsWith n "_root_." then strSub n 7 (strLen n)
  else
    (let a := qFirstIn env (qNsPrefixes env.cns) n;
     if !(strEq a "") then a
     else if (qFind env n).qok then n
     else
       (let b := qFirstIn env env.opens n;
        if !(strEq b "") then b
        else (match env.als.filter (fun p => (match p with | (a, _) => strEq a n)) with
          | (_, t) :: _ => t
          | [] => n)))

-- x.f 其中 x 是區域變數或常數（詞法上是一個名稱）
partial def qDotOf (s : QS) (h : QX) : QX :=
  match h with
  | QX.id n b =>
    (let cs := n.splitOn ".";
     if b || cs.length < 2 then h
     else (let pre := String.intercalate "." (cs.take (cs.length - 1));
       let dot := QX.dot (QX.id pre false) (String.intercalate "" (cs.drop (cs.length - 1)));
       match qCtxName s.ctx pre with
       | some _ => dot
       | none =>
         if (qFind s.env (qResolve s.env n)).qok then h
         else if (qFind s.env (qResolve s.env pre)).qok || (match qDotOf s (QX.id pre false) with
           | QX.dot _ _ => true
           | _ => false) then dot
         else h))
  | _ => h

partial def qAppSpine (x : QX) (acc : List QX) : QP :=
  match x with
  | QX.app f a => qAppSpine f (a :: acc)
  | _ => QP.mk x TL.nil

partial def qAppArgs (x : QX) (acc : List QX) : List QX :=
  match x with
  | QX.app f a => qAppArgs f (a :: acc)
  | _ => acc

-- ---- 型別類別合成（v3.9）----
-- 結果：sr = 0 失敗、1 成功、2 卡住（目標裡有外層的 metavariable，要等更多資訊）
structure QSy where
  sr : Nat
  ss : QS
  deriving Inhabited

-- 把型別前面的 ∀ 都換成新的 metavariable（需要時先展開定義，例如 DecidableEq α）
structure QOpn where
  os : QS
  oas : List QE
  obis : List Nat
  ot : QE
  deriving Inhabited

partial def qOpenPis (s : QS) (t : QE) (as : List QE) (bis : List Nat) : QOpn :=
  match qWhnfCore s t with
  | QE.pi _ bi d b => (let m := qMkMv s d; qOpenPis m.es (qeInst b 0 m.ee) (as ++ [m.ee]) (bis ++ [bi]))
  | t2 => (match qUnfold s t2 with
    | some t3 => (match qWhnfCore s t3 with
      | QE.pi _ _ _ _ => qOpenPis s t3 as bis
      | _ => QOpn.mk s as bis t2)
    | none => QOpn.mk s as bis t2)

-- 類別的 outParam 位置
partial def qOutPos (t : QE) (i : Nat) : List Nat :=
  match t with
  | QE.pi _ _ d b => (if strEq (qDotHead d) "outParam" then [i] else []) ++ qOutPos b (i + 1)
  | _ => []

-- 依優先序由高到低排（穩定）
partial def qInsPrio (x : String × (Nat × List Nat)) (ys : List (String × (Nat × List Nat))) : List (String × (Nat × List Nat)) :=
  match ys with
  | [] => [x]
  | y :: r => (match x with
    | (_, (px, _)) => (match y with
      | (_, (py, _)) => if px > py then x :: ys else y :: qInsPrio x r))

partial def qSortPrio (xs : List (String × (Nat × List Nat))) (acc : List (String × (Nat × List Nat))) : List (String × (Nat × List Nat)) :=
  match xs with
  | [] => acc
  | x :: r => qSortPrio r (qInsPrio x acc)

-- DiscrTree 的鍵（v3.10）：instance 結論的引數依前序，綁定變數是 * (0)，其他是具體的鍵 (1)。
-- 真 Lean 的 getUnify 先走 * 子樹再走具體的子樹，同優先序時從結果的尾端試，所以鍵比較具體的先試。
partial def qKeyPath (e : QE) (acc : List Nat) : List Nat :=
  match qeHead e with
  | QE.bv _ => acc ++ [0]
  | QE.mv _ => acc ++ [0]
  | QE.cn n _ => if strEq n "outParam" || strEq n "semiOutParam" then acc ++ [0] else (qeArgs e).foldl (fun a x => qKeyPath x a) (acc ++ [1])
  | _ => acc ++ [1]

partial def qPiConcl (t : QE) : QE :=
  match t with
  | QE.pi _ _ _ b => qPiConcl b
  | _ => t

def qInstPath (env : QEnv) (n : String) : List Nat :=
  (let c := qFind env n;
   if c.qok then (qeArgs (qPiConcl (qCType c))).foldl (fun a x => qKeyPath x a) [] else [])

partial def qPathGt (a : List Nat) (b : List Nat) : Bool :=
  match a with
  | [] => false
  | x :: r => (match b with
    | [] => false
    | y :: q => if x > y then true else if x < y then false else qPathGt r q)

-- 同優先序內依鍵排（穩定）
partial def qInsKey (x : (List Nat × (String × (Nat × List Nat)))) (ys : List (List Nat × (String × (Nat × List Nat)))) : List (List Nat × (String × (Nat × List Nat))) :=
  match ys with
  | [] => [x]
  | y :: r => (match x with
    | (kx, (_, (px, _))) => (match y with
      | (ky, (_, (py, _))) => if px > py || (px == py && qPathGt kx ky) then x :: ys else y :: qInsKey x r))

def qInstsOf (env : QEnv) (c : String) : List (String × (Nat × List Nat)) :=
  (let xs := (env.insts.filter (fun p => (match p with
     | (k, _) => strEq k c))).map (fun p => (match p with
     | (_, v) => v));
   (xs.foldl (fun acc x => qInsKey (match x with
       | (n, _) => (qInstPath env n, x)) acc) []).map (fun p => (match p with
     | (_, v) => v)))

def qMvType (s : QS) (m : Nat) : QE :=
  match qAsgLook s.mty m with
  | some t => t
  | none => QE.sort QL.zero

def qIsAsg (s : QS) (m : Nat) : Bool :=
  match qAsgLook s.asg m with
  | some _ => true
  | none => false

-- 子目標的順序：synthOrder（instance 的參數位置），沒有的話用所有 [..] 參數
partial def qPickIdx (as : List QE) (is : List Nat) : List Nat :=
  match is with
  | [] => []
  | i :: r => qMvId (qNthE as i) :: qPickIdx as r

partial def qInstArgs (as : List QE) (bis : List Nat) : List Nat :=
  match as with
  | [] => []
  | a :: r => (match bis with
    | b :: q => (if b == 3 then [qMvId a] else []) ++ qInstArgs r q
    | [] => [])

structure QIp where
  is : QS
  ils : List QD
  ib : QE
  deriving Inhabited

partial def qIntroPis (s : QS) (t : QE) (acc : List QD) : QIp :=
  match qWhnf s t with
  | QE.pi n bi d b =>
    (let x := s.nx; let s2 := qAddLocal s n bi d; qIntroPis s2 (qeInst b 0 (QE.fv x)) (QD.mk x n bi d :: acc))
  | t2 => QIp.mk s acc t2

partial def qeHasFv (e : QE) (i : Nat) : Bool :=
  match e with
  | QE.fv j => i == j
  | QE.app f a => qeHasFv f i || qeHasFv a i
  | QE.lam _ _ t b => qeHasFv t i || qeHasFv b i
  | QE.pi _ _ t b => qeHasFv t i || qeHasFv b i
  | QE.lete _ t v b => qeHasFv t i || qeHasFv v i || qeHasFv b i
  | QE.proj _ _ x => qeHasFv x i
  | _ => false

-- ls 是反序的區域變數；v 是 F x1 … xn 而 F 不含它們時回傳 F（η），否則包成 fun
partial def qMkLamsFv (s : QS) (ls : List QD) (v : QE) : QE :=
  match ls with
  | [] => v
  | d :: r =>
    (match v with
     | QE.app f (QE.fv j) => if j == d.did && !(qeHasFv f j) then qMkLamsFv s r f else qMkLamsFv s r (QE.lam d.dn d.dbi d.dty (qeAbst v d.did 0))
     | _ => qMkLamsFv s r (QE.lam d.dn d.dbi d.dty (qeAbst v d.did 0)))

mutual
-- 依序解目標（深度優先、失敗就回溯到下一個 instance）
partial def qTCGoals (s : QS) (gs : List Nat) (d : Nat) : QSy :=
  match gs with
  | [] => QSy.mk 1 s
  | g :: rest =>
    if qIsAsg s g then qTCGoals s rest d
    else if d > 48 || s.fuel == 0 then QSy.mk 0 s
    else
      (let ty0 := qeIM s (qMvType s g);
       let ty := qWhnf s ty0;
       match ty with
       | QE.pi _ _ _ _ => qTCPi s g ty rest d
       | _ =>
         (let c := qDotHead ty;
          if strEq c "" then QSy.mk 0 s
          else
            (let r0 := qTCLocal s g ty0 c s.ctx rest d;
             if r0.sr == 0 then qTCTry { s with fuel := r0.ss.fuel } g ty0 (qInstsOf s.env c) rest d else r0)))

-- 區域 instance（型別是這個類別的區域變數）先試，新的先
partial def qTCLocal (s : QS) (g : Nat) (ty : QE) (c : String) (ds : List QD) (rest : List Nat) (d : Nat) : QSy :=
  match ds with
  | [] => QSy.mk 0 s
  | x :: more =>
    if !(strEq (qDotHead (qPiBody x.dty)) c) then qTCLocal s g ty c more rest d
    else
      (let s1 := { s with fuel := s.fuel - 1, stk := false };
       let op := qOpenPis s1 x.dty [] [];
       let b := qDefEq op.os op.ot ty;
       if b.st.stk then QSy.mk 2 s
       else if !b.ok then qTCLocal { s with fuel := s1.fuel } g ty c more rest d
       else
         (let v := qeMkApp (QE.fv x.did) op.oas;
          let s3 := { b.st with asg := (g, v) :: b.st.asg };
          let r := qTCGoals s3 (qInstArgs op.oas op.obis ++ rest) (d + 1);
          if r.sr == 0 then qTCLocal { s with fuel := r.ss.fuel } g ty c more rest d else r))

-- 目標是 ∀ x, C x：加區域變數，解 C x，再包成 fun（能 η 化簡就化簡）
partial def qTCPi (s : QS) (g : Nat) (ty : QE) (rest : List Nat) (d : Nat) : QSy :=
  (let op := qIntroPis s ty [];
   let h := qMkMv op.is (op.ib);
   let r := qTCGoals h.es [qMvId h.ee] (d + 1);
   if r.sr != 1 then QSy.mk r.sr s
   else
     (let v := qeIM r.ss h.ee;
      let lam := qMkLamsFv r.ss op.ils v;
      qTCGoals { r.ss with ctx := s.ctx, asg := (g, lam) :: r.ss.asg } rest d))

partial def qTCTry (s : QS) (g : Nat) (ty : QE) (cs : List (String × (Nat × List Nat))) (rest : List Nat) (d : Nat) : QSy :=
  match cs with
  | [] => QSy.mk 0 s
  | (nm, (_, so)) :: more =>
    (let c := qFind s.env nm;
     if !c.qok then qTCTry s g ty more rest d
     else
       (let s1 := { s with fuel := s.fuel - 1, stk := false };
        let ls := qFreshLs s1 (qCLps c) [];
        let op := qOpenPis ls.es (qeInstL (qCType c) (qCLps c) (qlsL (qLsOf ls.ee))) [] [];
        let b := qDefEq op.os op.ot ty;
        if b.st.stk then QSy.mk 2 s
        else if !b.ok then qTCTry { s with fuel := s1.fuel } g ty more rest d
        else
          (let v := qeMkApp (QE.cn nm (qLsOf ls.ee)) op.oas;
           let s3 := { b.st with asg := (g, v) :: b.st.asg };
           let sub := if so.isEmpty then qInstArgs op.oas op.obis else qPickIdx op.oas so;
           let r := qTCGoals s3 (sub ++ rest) (d + 1);
           if r.sr == 0 then qTCTry { s with fuel := r.ss.fuel } g ty more rest d else r)))
end

structure QFo where
  fs : QS
  fas : List QE
  forig : List QE
  fnew : List QE
  deriving Inhabited

partial def qFreshOuts (s : QS) (as : List QE) (outs : List Nat) (i : Nat) (acc : List QE) (os : List QE) (ns : List QE) : QFo :=
  match as with
  | [] => QFo.mk s acc.reverse os.reverse ns.reverse
  | a :: r =>
    if outs.any (fun j => j == i) then
      (let m := qMkMv s (qInfer s a); qFreshOuts m.es r outs (i + 1) (m.ee :: acc) (a :: os) (m.ee :: ns))
    else qFreshOuts s r outs (i + 1) (a :: acc) os ns

-- 類別常數的 universe level 若是未定的 metavariable，也換成新的（Lean 的 preprocessLevels）
structure QLF where
  lfs : QS
  lnew : List QL
  lpairs : List (QL × QL)
  deriving Inhabited

partial def qFreshLv (s : QS) (ls : List QL) (acc : List QL) (ps : List (QL × QL)) : QLF :=
  match ls with
  | [] => QLF.mk s acc.reverse ps
  | l :: r =>
    (let l1 := qlIMS s l;
     match l1 with
     | QL.mv _ => (let u := s.nx; qFreshLv (qNewLMv s) r (QL.mv u :: acc) ((l1, QL.mv u) :: ps))
     | _ => qFreshLv s r (l1 :: acc) ps)

partial def qlDefEqPs (s : QS) (ps : List (QL × QL)) : QB :=
  match ps with
  | [] => QB.mk true s
  | (a, b) :: r => (let x := qlDefEq s a b; if x.ok then qlDefEqPs x.st r else x)

-- 合成 metavariable m 的 instance：outParam 先換成新的 metavariable，外層的 metavariable 唯讀
def qSynthMv (s : QS) (m : Nat) : QSy :=
  (let ty := qeIM s (qMvType s m);
   let c := qDotHead ty;
   let cc := qFind s.env c;
   if strEq c "" || !cc.qok then QSy.mk 2 s
   else
     (let outs := qOutPos (qCType cc) 0;
      let args := qeArgs ty;
      let s0 := { s with ro := s.nx, fuel := 4000, stk := false, trans := 1 };
      let fr := qFreshOuts s0 args outs 0 [] [] [];
      let lv := (match qeHead ty with
        | QE.cn _ ls => qFreshLv fr.fs (qlsL ls) [] []
        | _ => QLF.mk fr.fs [] []);
      let gm := qMkMv lv.lfs (qeMkApp (QE.cn c (qlsOf lv.lnew)) fr.fas);
      let r := qTCGoals gm.es [qMvId gm.ee] 0;
      if r.sr != 1 then QSy.mk r.sr s
      else
        (let st := { r.ss with ro := s.ro, stk := false, trans := s.trans };
         let v := qeIM st gm.ee;
         let b0 := qDefEqArgs st fr.forig fr.fnew;
         let b := if b0.ok then qlDefEqPs b0.st lv.lpairs else b0;
         if !b.ok then QSy.mk 0 s
         else QSy.mk 1 { b.st with asg := (m, v) :: b.st.asg })))

-- ---- 強制轉型（coercion，跟 Lean 的 coerceSimple? 與 expandCoe 一樣）----
def qIsCoeDecl (n : String) : Bool :=
  ["CoeT.coe", "CoeHTCT.coe", "CoeHTC.coe", "CoeOTC.coe", "CoeTC.coe", "Coe.coe", "CoeOut.coe", "CoeHead.coe", "CoeTail.coe", "CoeDep.coe", "CoeFun.coe", "CoeSort.coe", "Lean.Internal.liftCoeM", "Lean.Internal.coeM"].any (fun x => strEq x n)

-- 展開一層 coe_decl：delta、beta，投影就化簡
def qUnfoldCoe (s : QS) (e : QE) : Option QE :=
  (let s0 := { s with trans := 0 };
   match qUnfold s0 e with
   | some d =>
     (let c := qWhnfCore s0 d;
      match qeHead c with
      | QE.proj _ _ _ => qProjRed s0 c
      | _ => some c)
   | none => none)

mutual
partial def qExpandCoe (s : QS) (e : QE) : QE :=
  match qeHead e with
  | QE.cn n _ =>
    if qIsCoeDecl n then
      (match qUnfoldCoe s e with
       | some d => qExpandCoe s (qWhnfCore s d)
       | none => qExpandKids s e)
    else qExpandKids s e
  | _ => qExpandKids s e

partial def qExpandKids (s : QS) (e : QE) : QE :=
  match e with
  | QE.app f a => QE.app (qExpandCoe s f) (qExpandCoe s a)
  | QE.lam n bi t b => QE.lam n bi (qExpandCoe s t) (qExpandCoe s b)
  | QE.pi n bi t b => QE.pi n bi (qExpandCoe s t) (qExpandCoe s b)
  | QE.lete n t v b => QE.lete n (qExpandCoe s t) (qExpandCoe s v) (qExpandCoe s b)
  | QE.proj n i x => QE.proj n i (qExpandCoe s x)
  | _ => e
end

-- e : et 轉成 xt：合成 CoeT et e xt，再展開（cr：0 失敗、1 成功、2 卡住）
structure QCo where
  cr : Nat
  ce : QER
  deriving Inhabited

def qCoerceR (s : QS) (e : QE) (et : QE) (xt : QE) : QCo :=
  (let u := qSortOf s (qInfer s et);
   let v := qSortOf s (qInfer s xt);
   let cty := qeMkApp (QE.cn "CoeT" (qlsOf [u, v])) [et, e, xt];
   let m := qMkMv s cty;
   let r := qSynthMv m.es (s.nx);
   if r.sr == 1 then
     (let s2 := r.ss;
      let c := qeMkApp (QE.cn "CoeT.coe" (qlsOf [u, v])) [et, e, xt, qeIM s2 m.ee];
      QCo.mk 1 (QER.mk (qeIM s2 (qExpandCoe s2 c)) xt s2))
   else QCo.mk r.sr (QER.mk e et s))

def qCoerce (s : QS) (e : QE) (et : QE) (xt : QE) : Option QER :=
  (let c := qCoerceR s e et xt; if c.cr == 1 then some c.ce else none)

-- 有沒有從 a 到 b 的 coercion（binop% 的 hasCoe）
def qHasCoe (s : QS) (a : QE) (b : QE) : Bool :=
  (let x := s.nx;
   let s1 := qAddLocal s "x" 0 a;
   match qCoerce s1 (QE.fv x) a b with
   | some _ => true
   | none => false)

-- coercion 卡住（型別裡還有未知的 metavariable）時，先放一個 ?m : xt，之後再試（Lean 的 postpone）
def qCoerceP (s : QS) (e : QE) (et : QE) (xt : QE) : Option QER :=
  (let c := qCoerceR s e et xt;
   if c.cr == 1 then some c.ce
   else if c.cr == 2 then
     (let pty := s.ctx.foldl (fun acc d => QE.pi d.dn d.dbi d.dty (qeAbst acc d.did 0)) xt;
      let m := qMkMv s pty;
      let app := s.ctx.reverse.foldl (fun acc d => QE.app acc (QE.fv d.did)) m.ee;
      some (QER.mk app xt { m.es with pco := m.es.pco ++ [QPC.mk s.nx e et xt s.ctx] }))
   else none)

-- 型別要是 exp：先 unify，不行就插入 coercion
def qUnify (r : QER) (exp : Option QE) : QER :=
  match exp with
  | none => r
  | some t => (let b := qDefEq r.es r.et t;
    if b.ok then QER.mk r.ee r.et b.st
    else (match (if b.st.stk then none else qCoerceP r.es (qeIM r.es r.ee) (qeIM r.es r.et) (qeIM r.es t)) with
      | some c => c
      | none => QER.mk r.ee r.et (qErr b.st ("型別不符 " ++ qeDbg (qeIM b.st r.et) ++ " ≠ " ++ qeDbg (qeIM b.st t)))))

-- 待解的 instance：每個試一次合成，回傳是否有進展
structure QPd where
  pds : QS
  pdp : Bool
  deriving Inhabited

partial def qSynthStep (s : QS) (ms : List Nat) (keep : List Nat) (prog : Bool) : QPd :=
  match ms with
  | [] => QPd.mk { s with pend := keep.reverse ++ s.pend } prog
  | m :: r =>
    if qIsAsg s m then qSynthStep s r keep prog
    else
      (let y := qSynthMv s m;
       if y.sr == 1 then qSynthStep y.ss r keep true
       else if y.sr == 2 then qSynthStep s r (m :: keep) prog
       else qSynthStep (qErr s ("無法合成 instance " ++ qeDbg (qeIM s (qMvType s m)))) r keep prog)

partial def qCoeStep (s : QS) (cs : List QPC) (keep : List QPC) (prog : Bool) : QPd :=
  match cs with
  | [] => QPd.mk { s with pco := keep.reverse ++ s.pco } prog
  | p :: r =>
    if qIsAsg s p.pm then qCoeStep s r keep prog
    else
      (let sc := { s with ctx := p.pctx };
       let c := qCoerceR sc (qeIM s p.pe) (qeIM s p.pet) (qeIM s p.pxt);
       if c.cr == 1 then
         (let v := p.pctx.foldl (fun acc d => QE.lam d.dn d.dbi d.dty (qeAbst acc d.did 0)) (qeIM c.ce.es c.ce.ee);
          qCoeStep { c.ce.es with asg := (p.pm, v) :: c.ce.es.asg, ctx := s.ctx } r keep true)
       else if c.cr == 2 then qCoeStep s r (p :: keep) prog
       else qCoeStep (qErr s ("型別不符 " ++ qeDbg (qeIM s p.pet) ++ " ≠ " ++ qeDbg (qeIM s p.pxt))) r keep prog)

partial def qSynthLoop (s : QS) : QS :=
  (let r := qSynthStep { s with pend := [] } s.pend [] false;
   let c := qCoeStep { r.pds with pco := [] } r.pds.pco [] false;
   if r.pdp || c.pdp then qSynthLoop c.pds else c.pds)

-- instance metavariable：先試著合成，卡住就放進待解清單
def qMkInstMv (s : QS) (t : QE) : QER :=
  (let m := qMkMv s t;
   let y := qSynthMv m.es (qMvId m.ee);
   if y.sr == 1 then QER.mk m.ee t y.ss
   else if y.sr == 2 then QER.mk m.ee t { m.es with pend := m.es.pend ++ [qMvId m.ee] }
   else QER.mk m.ee t (qErr m.es ("無法合成 instance " ++ qeDbg (qeIM m.es t))))

partial def qInsNat (p : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | [] => [p]
  | q :: r => if p > q then p :: xs else q :: qInsNat p r

-- 預設 instance（@[default_instance]）：依優先序由高到低，對最早的待解問題試
partial def qPrios (xs : List (String × (String × Nat))) (acc : List Nat) : List Nat :=
  match xs with
  | [] => acc
  | (_, (_, p)) :: r => qPrios r (if acc.any (fun q => q == p) then acc else qInsNat p acc)

partial def qDefTry (s : QS) (m : Nat) (ds : List String) : QPd :=
  match ds with
  | [] => QPd.mk s false
  | nm :: r =>
    (let c := qFind s.env nm;
     if !c.qok then qDefTry s m r
     else
       (let ls := qFreshLs s (qCLps c) [];
        let op := qOpenPis ls.es (qeInstL (qCType c) (qCLps c) (qlsL (qLsOf ls.ee))) [] [];
        let b := qDefEq op.os (qeIM op.os (qMvType op.os m)) op.ot;
        if b.ok then
          (let v := qeMkApp (QE.cn nm (qLsOf ls.ee)) op.oas;
           QPd.mk { b.st with asg := (m, v) :: b.st.asg, pend := b.st.pend ++ qInstArgs op.oas op.obis } true)
        else qDefTry s m r))

partial def qDefMvs (s : QS) (ms : List Nat) (p : Nat) : QPd :=
  match ms with
  | [] => QPd.mk s false
  | m :: r =>
    if qIsAsg s m then qDefMvs s r p
    else
      (let c := qDotHead (qeIM s (qMvType s m));
       let ds := (s.env.dfls.filter (fun e => (match e with
         | (k, (_, q)) => strEq k c && q == p))).map (fun e => (match e with
         | (_, (n, _)) => n));
       let x := qDefTry s m ds;
       if x.pdp then x else qDefMvs s r p)

partial def qDefPrios (s : QS) (ps : List Nat) : QPd :=
  match ps with
  | [] => QPd.mk s false
  | p :: r => (let x := qDefMvs s s.pend p; if x.pdp then x else qDefPrios s r)

-- 最後：反覆合成，沒進展就用預設 instance，還是卡住就是錯誤
partial def qSynthFinal (s : QS) : QS :=
  (let s1 := qSynthLoop s;
   let left := s1.pend.filter (fun m => !(qIsAsg s1 m));
   if left.isEmpty then
     (if (s1.pco.filter (fun p => !(qIsAsg s1 p.pm))).isEmpty then { s1 with pend := [], pco := [] }
      else qErr s1 "強制轉型卡住")
   else
     (let d := qDefPrios { s1 with pend := left } (qPrios s1.env.dfls []);
      if d.pdp then qSynthFinal d.pds else qErr s1 ("型別類別問題卡住 " ++ String.intercalate ", " (left.map (fun m => qeDbg (qeIM s1 (qMvType s1 m)))))))

-- 合成待解的 instance，必要時用預設 instance（不報錯；Lean 的 withSynthesize (postpone := .yes)）
partial def qSynthDef (s : QS) : QS :=
  (let s1 := qSynthLoop s;
   let left := s1.pend.filter (fun m => !(qIsAsg s1 m));
   if left.isEmpty then s1
   else
     (let d := qDefPrios { s1 with pend := left } (qPrios s1.env.dfls []);
      if d.pdp then qSynthDef d.pds else s1))

def qIsHole (x : QX) : Bool :=
  match x with
  | QX.hole => true
  | _ => false

-- ---- binop%／binrel% 的 elaboration（照 Lean.Elab.Extra）----
structure QXS where
  xs : QX
  xst : QS
  deriving Inhabited

structure QAn where
  amax : Option QE
  aunc : Bool
  aunk : Bool
  deriving Inhabited

partial def qIsUnknown (e : QE) : Bool :=
  match e with
  | QE.mv _ => true
  | QE.app f _ => qIsUnknown f
  | QE.lete _ _ _ b => qIsUnknown b
  | _ => false

def qDefEqRO (s : QS) (a : QE) (b : QE) : Bool := (qDefEq { s with ro := s.nx } a b).ok

-- 名稱的前綴（HAdd.hAdd → HAdd）
def qNamePre (f : String) : String :=
  (let cs := f.splitOn "."; if cs.length < 2 then "" else String.intercalate "." (cs.take (cs.length - 1)))

-- Type u 的 u
def qDecLevel (s : QS) (t : QE) : QL :=
  match qWhnf s (qInfer s t) with
  | QE.sort (QL.succ u) => u
  | _ => QL.zero

-- 有沒有 Cls mx mx mx 的 instance（同質）
def qHasHomInst (s : QS) (f : String) (mx : QE) : Bool :=
  (let c := qNamePre f;
   let cc := qFind s.env c;
   if strEq c "" || !cc.qok then false
   else
     (let u := qDecLevel s mx;
      let ls := (qCLps cc).map (fun _ => u);
      let m := qMkMv s (qeMkApp (QE.cn c (qlsOf ls)) [mx, mx, mx]);
      (qSynthMv m.es (qMvId m.ee)).sr == 1))

-- 有沒有多個異質的預設 instance（例如 HMul α (Array α) (Array α)）
def qHasHetDefault (s : QS) (f : String) (mx : QE) (lhs : Bool) : Bool :=
  (let c := qNamePre f;
   let ds := s.env.dfls.filter (fun e => (match e with
     | (k, _) => strEq k c));
   let tn := qDotHead mx;
   if ds.length <= 1 || strEq tn "" then false
   else ds.any (fun e => (match e with
     | (_, (n, _)) =>
       (let k := qFind s.env n;
        k.qok && (match qeArgs (qPiBody (qCType k)) with
          | [lt, rt, _] => if lhs then strEq (qDotHead rt) tn else strEq (qDotHead lt) tn
          | _ => false)))))

partial def qAnalyze (s : QS) (x : QX) (a : QAn) : QAn :=
  if a.aunc then a
  else
    (match x with
     | QX.bop k _ l r => if k == 2 then qAnalyze s r a else if k == 3 then qAnalyze s l a else qAnalyze s r (qAnalyze s l a)
     | QX.uop _ y => qAnalyze s y a
     | QX.pre _ t =>
       (let ty := qeIM s t;
        if qIsUnknown ty then { a with aunk := true }
        else (match a.amax with
          | none => { a with amax := some ty }
          | some mx =>
            if qDefEqRO s mx ty then a
            else if qHasCoe s ty mx then a
            else if qHasCoe s mx ty then { a with amax := some ty }
            else { a with aunc := true }))
     | _ => a)

-- v3.10：期望型別的傳播（Lean 的 ElabAppArgs.propagateExpectedType）：遇到第一個要 elaborate 的明確引數前，
-- 跳過剩下的明確參數得到結果型別；它不依賴這些參數、沒有 optParam／autoParam、頭部不是 metavariable 時，先與期望型別 unify
partial def qConsts (e : QE) (acc : List String) : List String :=
  match e with
  | QE.cn n _ => if acc.any (fun x => strEq x n) then acc else n :: acc
  | QE.app f a => qConsts a (qConsts f acc)
  | QE.lam _ _ t b => qConsts b (qConsts t acc)
  | QE.pi _ _ t b => qConsts b (qConsts t acc)
  | QE.lete _ t v b => qConsts b (qConsts v (qConsts t acc))
  | QE.proj _ _ x => qConsts x acc
  | _ => acc

def qPropOk (a : QX) : Bool :=
  match a with
  | QX.hole => false
  | QX.pre _ _ => false
  | _ => true

partial def qForallBody (t : QE) (n : Nat) (expl : Bool) : Option QE :=
  if n == 0 then some t
  else (match t with
    | QE.pi _ bi _ b => if bi == 0 || expl then qForallBody b (n - 1) expl else qForallBody b n expl
    | _ => none)

partial def qLoose (e : QE) (d : Nat) : Bool :=
  match e with
  | QE.bv i => i >= d
  | QE.app f a => qLoose f d || qLoose a d
  | QE.lam _ _ t b => qLoose t d || qLoose b (d + 1)
  | QE.pi _ _ t b => qLoose t d || qLoose b (d + 1)
  | QE.lete _ t v b => qLoose t d || qLoose v d || qLoose b (d + 1)
  | QE.proj _ _ x => qLoose x d
  | _ => false

def qPropagate (s : QS) (fty : QE) (n : Nat) (expl : Bool) (et : QE) : Option QS :=
  match qForallBody (qeIM s fty) n expl with
  | some body =>
    if qLoose body 0 then none
    else
      (let cs := qConsts body [];
       if cs.any (fun c => strEq c "optParam" || strEq c "autoParam") then none
       else (match qeHead body with
         | QE.mv _ => some s
         | _ => (let b := qDefEq s (qeIM s et) body; some (if b.ok then b.st else s))))
  | none => none

partial def qLParams (l : QL) (acc : List String) : List String :=
  match l with
  | QL.param n => if acc.any (fun x => strEq x n) then acc else acc ++ [n]
  | QL.succ a => qLParams a acc
  | QL.max a b => qLParams b (qLParams a acc)
  | QL.imax a b => qLParams b (qLParams a acc)
  | _ => acc

partial def qEParams (e : QE) (acc : List String) : List String :=
  match e with
  | QE.sort l => qLParams l acc
  | QE.cn _ ls => (qlsL ls).foldl (fun a l => qLParams l a) acc
  | QE.app f a => qEParams a (qEParams f acc)
  | QE.lam _ _ t b => qEParams b (qEParams t acc)
  | QE.pi _ _ t b => qEParams b (qEParams t acc)
  | QE.lete _ t v b => qEParams b (qEParams v (qEParams t acc))
  | QE.proj _ _ x => qEParams x acc
  | _ => acc

partial def qeAnyMv (e : QE) : Bool :=
  match e with
  | QE.mv _ => true
  | QE.app f a => qeAnyMv f || qeAnyMv a
  | QE.lam _ _ t b => qeAnyMv t || qeAnyMv b
  | QE.pi _ _ t b => qeAnyMv t || qeAnyMv b
  | QE.lete _ t x b => qeAnyMv t || qeAnyMv x || qeAnyMv b
  | QE.proj _ _ x => qeAnyMv x
  | _ => false

partial def qUNames (i : Nat) (n : Nat) : List String :=
  if i > n then [] else ("u_" ++ toString i) :: qUNames (i + 1) n

-- ---- match：pattern、決策樹、matcher（照真 Lean 的 Match.mkMatcher 的形狀）----

def qIndNParams (c : QC) : Nat := ofNat (ofFld c.qfs (ofFld c.qfs c.qa 0) 1)

-- pi 型別略過前 skip 個綁定子後的名稱（建構子的欄位名稱）
partial def qPiNamesFrom (t : QE) (skip : Nat) : List String :=
  match t with
  | QE.pi n _ _ b => if skip > 0 then qPiNamesFrom b (skip - 1) else n :: qPiNamesFrom b 0
  | _ => []

partial def qPiInstN (t : QE) (ps : List QE) : QE :=
  match ps with
  | [] => t
  | p :: r => (match t with
    | QE.pi _ _ _ b => qPiInstN (qeInst b 0 p) r
    | _ => t)

-- 名稱去掉 macro scope 與 ✝
def qBaseName (n : String) : String :=
  (let a := (match n.splitOn "._@." with
     | x :: _ => x
     | [] => n);
   match a.splitOn "✝" with
   | x :: _ => if strEq x "" then "x" else x
   | [] => a)

-- 結構實例的欄位結果
structure QSIF where
  sfv : List (String × QE)
  sfs : QS
  sfe : String
  deriving Inhabited

def qxsOfApp (h : QX) (xs : List QX) : QX := xs.foldl (fun acc a => QX.app acc a) h

partial def qSILook (xs : List (String × QX)) (n : String) : Option QX :=
  match xs with
  | [] => none
  | (k, v) :: r => if strEq k n then some v else qSILook r n

partial def qSILookE (xs : List (String × QE)) (n : String) : QE :=
  match xs with
  | [] => QE.sort QL.zero
  | (k, v) :: r => if strEq k n then v else qSILookE r n

partial def qSIInstPs (t : QE) (ps : List QE) : QE :=
  match ps with
  | [] => t
  | p :: r => (match t with
    | QE.pi _ _ _ b => qSIInstPs (qeInst b 0 p) r
    | _ => t)

-- 預設值：fun {參數} (用到的欄位) => id T e，代入參數與欄位值，去掉 id
partial def qSIDflt (v : QE) (ps : List QE) (done : List (String × QE)) : QE :=
  match v with
  | QE.lam n _ _ b =>
    (match ps with
     | p :: r => qSIDflt (qeInst b 0 p) r done
     | [] => qSIDflt (qeInst b 0 (qSILookE done (qBaseName n))) [] done)
  | _ =>
    (match qeHead v with
     | QE.cn h _ => if strEq h "id" then (match qeArgs v with
       | [_, x] => x
       | _ => v) else v
     | _ => v)

partial def qLamFv (ds : List QD) (b : QE) : QE :=
  match ds with
  | [] => b
  | d :: r => QE.lam d.dn d.dbi d.dty (qeAbst (qLamFv r b) d.did 0)

partial def qPiFv (ds : List QD) (b : QE) : QE :=
  match ds with
  | [] => b
  | d :: r => QE.pi d.dn d.dbi d.dty (qeAbst (qPiFv r b) d.did 0)

def qReplFv (e : QE) (i : Nat) (r : QE) : QE := qeInst (qeAbst e i 0) 0 r

-- 結構上把 t 換成 r（t、r 不含鬆散的 bound variable）
partial def qReplE (e : QE) (t : QE) (r : QE) : QE :=
  if qeEqS e t then r
  else
    (match e with
     | QE.app f a => QE.app (qReplE f t r) (qReplE a t r)
     | QE.lam n bi ty b => QE.lam n bi (qReplE ty t r) (qReplE b t r)
     | QE.pi n bi ty b => QE.pi n bi (qReplE ty t r) (qReplE b t r)
     | QE.lete n ty v b => QE.lete n (qReplE ty t r) (qReplE v t r) (qReplE b t r)
     | QE.proj sn i x => QE.proj sn i (qReplE x t r)
     | _ => e)

partial def qReplAll (e : QE) (ts : List QE) (rs : List QE) : QE :=
  match ts with
  | [] => e
  | t :: tr => (match rs with
    | [] => e
    | r :: rr => qReplAll (qReplE e t r) tr rr)

partial def qeFvs (e : QE) (acc : List Nat) : List Nat :=
  match e with
  | QE.fv i => if acc.any (fun j => j == i) then acc else i :: acc
  | QE.app f a => qeFvs a (qeFvs f acc)
  | QE.lam _ _ t b => qeFvs b (qeFvs t acc)
  | QE.pi _ _ t b => qeFvs b (qeFvs t acc)
  | QE.lete _ t v b => qeFvs b (qeFvs v (qeFvs t acc))
  | QE.proj _ _ x => qeFvs x acc
  | _ => acc

partial def qFvClose (ctx : List QD) (ids : List Nat) : List Nat :=
  (let more := ctx.foldl (fun acc d => if acc.any (fun j => j == d.did) then qeFvs d.dty acc else acc) ids;
   if more.length == ids.length then ids else qFvClose ctx more)

def qMemN (xs : List Nat) (i : Nat) : Bool := xs.any (fun j => j == i)

def qFresh (s : QS) : QS := { s with nx := s.nx + 1 }

-- 自然數字面量 pattern：OfNat.ofNat Nat k _
def qPatLit (e : QE) : Option Nat :=
  match qeArgs e with
  | [t, QE.lit k, _] => (match qeHead e with
    | QE.cn c _ => if strEq c "OfNat.ofNat" && qeEqS t (QE.cn "Nat" QLs.nil) then some k else none
    | _ => none)
  | _ => none

def qIsLitP (e : QE) : Bool :=
  match qPatLit e with
  | some _ => true
  | none => false

partial def qSuccN (e : QE) (k : Nat) : QE := if k == 0 then e else qSuccN (QE.app (QE.cn "Nat.succ" QLs.nil) e) (k - 1)

def qIsLitK (e : QE) (k : Nat) : Bool :=
  match qPatLit e with
  | some j => j == k
  | none => false

def qIsFvE (e : QE) : Bool :=
  match e with
  | QE.fv _ => true
  | _ => false

def qFvId (e : QE) : Nat :=
  match e with
  | QE.fv i => i
  | _ => 0

-- pattern 的建構子（不是建構子就回傳 ""）
def qPatCtorOf (s : QS) (e : QE) : String :=
  match qeHead e with
  | QE.cn c _ => (let cc := qFind s.env c; if cc.qok && qCKind cc == 6 then c else "")
  | _ => ""

def qPatIsCtor (s : QS) (n : String) : Bool :=
  startsWith n "." || (let c := qFind s.env (qResolve s.env n); c.qok && qCKind c == 6)

-- pattern 裡的變數換成新的區域變數（型別先是 metavariable）；_ 也是變數
structure QPv where
  pvx : QX
  pvs : QS
  pvids : List Nat
  pvw : List Nat
  deriving Inhabited

def qPatNew (s : QS) (n : String) (wild : Bool) (ids : List Nat) (ws : List Nat) : QPv :=
  (let tm := qMkTyMv s;
   let id := tm.es.nx;
   let s2 := qAddLocal tm.es n 0 tm.ee;
   QPv.mk (QX.pre (QE.fv id) tm.ee) s2 (ids ++ [id]) (if wild then ws ++ [id] else ws))

-- @C _ … 的參數位置（_）是不可存取的：留成 hole，不當 pattern 變數
def qxSpine (x : QX) (acc : List QX) : QX × List QX :=
  match x with
  | QX.app f a => qxSpine f (a :: acc)
  | _ => (x, acc)

def qxIsHole (x : QX) : Bool :=
  match x with
  | QX.hole => true
  | _ => false

def qPatExplNp (s : QS) (h : QX) : Nat :=
  match h with
  | QX.id n true =>
    (let c := qFind s.env (qResolve s.env n);
     if c.qok && qCKind c == 6 then
       (match qCtorNums c with
        | p :: _ => p
        | [] => 0)
     else 0)
  | _ => 0

mutual
partial def qPatArgs (s : QS) (f : QX) (xs : List QX) (np : Nat) (ids : List Nat) (ws : List Nat) : QPv :=
  match xs with
  | [] => QPv.mk f s ids ws
  | a :: r =>
    if np > 0 && qxIsHole a then qPatArgs s (QX.app f a) r (np - 1) ids ws
    else
      (let r2 := qPatVars s a ids ws;
       qPatArgs r2.pvs (QX.app f r2.pvx) r (np - 1) r2.pvids r2.pvw)

partial def qPatVars (s : QS) (x : QX) (ids : List Nat) (ws : List Nat) : QPv :=
  match x with
  | QX.hole => qPatNew s "x._@.0" true ids ws
  | QX.id n _ => if qPatIsCtor s n || startsWith n "#dotc:" || (n.splitOn ".").length > 1 then QPv.mk x s ids ws else qPatNew s n false ids ws
  | QX.app f a =>
    (match qxSpine x [] with
     | (h, xs) =>
       (let np := qPatExplNp s h;
        if np > 0 then qPatArgs s h xs np ids ws
        else
    (let r1 := qPatHead s f ids ws;
     let r2 := qPatVars r1.pvs a r1.pvids r1.pvw;
     QPv.mk (QX.app r1.pvx r2.pvx) r2.pvs r2.pvids r2.pvw)))
  | QX.bop k f a b =>
    (let r1 := qPatVars s a ids ws;
     let r2 := qPatVars r1.pvs b r1.pvids r1.pvw;
     QPv.mk (QX.bop k f r1.pvx r2.pvx) r2.pvs r2.pvids r2.pvw)
  | QX.ascr e t => (let r := qPatVars s e ids ws; QPv.mk (QX.ascr r.pvx t) r.pvs r.pvids r.pvw)
  | _ => QPv.mk x s ids ws

partial def qPatHead (s : QS) (f : QX) (ids : List Nat) (ws : List Nat) : QPv :=
  match f with
  | QX.app g a =>
    (let r1 := qPatHead s g ids ws;
     let r2 := qPatVars r1.pvs a r1.pvids r1.pvw;
     QPv.mk (QX.app r1.pvx r2.pvx) r2.pvs r2.pvids r2.pvw)
  | _ => QPv.mk f s ids ws
end

structure QNr where
  ne : QE
  ns : QS
  deriving Inhabited

structure QNrs where
  fs : List QE
  fss : QS
  deriving Inhabited

def qCtxRename (s : QS) (id : Nat) (n : String) : QS :=
  { s with ctx := s.ctx.map (fun d => if d.did == id then QD.mk d.did n d.dbi d.dty else d) }

-- 正規化 pattern：n + k → Nat.succ^k n，建構子的欄位遞迴；_ 依欄位名稱命名
mutual
partial def qPatNorm (s : QS) (ws : List Nat) (e : QE) : QNr :=
  match e with
  | QE.fv _ => QNr.mk e s
  | _ =>
    (let ags := qeArgs e;
     match qeHead e with
     | QE.cn c _ =>
       if strEq c "HAdd.hAdd" && ags.length == 6 then
         (match qPatLit (qNthE ags 5) with
          | some k =>
            (let a := qNthE ags 4;
             let s1 := (match a with
               | QE.fv i => if qMemN ws i then qCtxRename s i "n✝" else s
               | _ => s);
             let r := qPatNorm s1 ws a;
             QNr.mk (qSuccN r.ne k) r.ns)
          | none => QNr.mk e s)
       else
         (let cc := qFind s.env c;
          if cc.qok && qCKind cc == 6 then
            (let np := (match qCtorNums cc with
               | p :: _ => p
               | [] => 0);
             let r := qPatNormFs s ws (ags.drop np) (qPiNamesFrom (qCType cc) np) [];
             QNr.mk (qeMkApp (qeHead e) (ags.take np ++ r.fs)) r.fss)
          else QNr.mk e s)
     | _ => QNr.mk e s)

partial def qPatNormFs (s : QS) (ws : List Nat) (xs : List QE) (names : List String) (acc : List QE) : QNrs :=
  match xs with
  | [] => QNrs.mk acc.reverse s
  | x :: r =>
    (let nm := (match names with
       | n :: _ => qBaseName n
       | [] => "x");
     let rest := (match names with
       | _ :: q => q
       | [] => []);
     let s1 := (match x with
       | QE.fv i => if qMemN ws i then qCtxRename s i (nm ++ "✝") else s
       | _ => s);
     let y := qPatNorm s1 ws x;
     qPatNormFs y.ns ws r rest (y.ne :: acc))
end

-- 編譯中的分支：第幾個、剩下的 pattern、pattern 變數的值
structure QMa where
  mai : Nat
  maps : List QE
  masb : List (Nat × QE)
  deriving Inhabited

def qMaHd (a : QMa) : QE :=
  match a.maps with
  | p :: _ => p
  | [] => QE.sort QL.zero

def qMaTl (a : QMa) : List QE :=
  match a.maps with
  | _ :: r => r
  | [] => []

partial def qSbLook (xs : List (Nat × QE)) (i : Nat) : QE :=
  match xs with
  | [] => QE.fv i
  | (k, v) :: r => if k == i then v else qSbLook r i

partial def qNthNs (xs : List (List Nat)) (i : Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: r => if i == 0 then x else qNthNs r (i - 1)

def qNatExpand (p : QE) : QE :=
  match qPatLit p with
  | some k => if k == 0 then QE.cn "Nat.zero" QLs.nil else QE.app (QE.cn "Nat.succ" QLs.nil) (qMkNatLit (k - 1))
  | none => p

def qSbRepl (sb : List (Nat × QE)) (i : Nat) (r : QE) : List (Nat × QE) :=
  sb.map (fun p => (match p with
    | (k, v) => (k, qReplFv v i r)))

def qMotApp (mot : QE) (cur : List QE) (i : Nat) (r : QE) : QE := qeMkApp mot (cur.map (fun c => qReplFv c i r))

structure QFl where
  fds : List QD
  fdst : QS
  deriving Inhabited

partial def qMkFields (s : QS) (t : QE) (acc : List QD) : QFl :=
  match t with
  | QE.pi n bi d b =>
    (let id := s.nx;
     qMkFields (qFresh s) (qeInst b 0 (QE.fv id)) (acc ++ [QD.mk id (qBaseName n ++ "✝") bi d]))
  | _ => QFl.mk acc s

-- 建構子分支保留的分支：同一個建構子（換成欄位的 pattern）或變數（變數的值是建構子套用）
def qMcFilt (s : QS) (c : String) (np : Nat) (vid : Nat) (cap : QE) (fes : List QE) (alts : List QMa) : List QMa :=
  alts.foldr (fun a acc =>
    (let p := qMaHd a;
     let sb := qSbRepl a.masb vid cap;
     if qIsFvE p then QMa.mk a.mai (fes ++ qMaTl a) ((qFvId p, cap) :: sb) :: acc
     else if strEq (qPatCtorOf s p) c then QMa.mk a.mai ((qeArgs p).drop np ++ qMaTl a) sb :: acc
     else acc)) []

-- v3.12：sparse casesOn（Lean 的 mkSparseCasesOn）：只有部分建構子有分支，其餘走 catch-all（帶 Nat.hasNotBit 假設）
partial def qPow2 (i : Nat) : Nat := if i == 0 then 1 else 2 * qPow2 (i - 1)

partial def qIdxOfS (xs : List String) (x : String) (i : Nat) : Nat :=
  match xs with
  | [] => i
  | y :: r => if strEq y x then i else qIdxOfS r x (i + 1)

def qSpHyp (ind : String) (us : QLs) (ps : List QE) (mask : Nat) (e : QE) : QE :=
  qeMkApp (QE.cn "Nat.hasNotBit" QLs.nil) [QE.lit mask, qeMkApp (QE.cn (ind ++ ".ctorIdx") us) (ps ++ [e])]

def qSpProof (mask : Nat) (i : Nat) : QE :=
  (let one := qeMkApp (QE.cn "OfNat.ofNat" (QLs.cons QL.zero QLs.nil)) [QE.app (QE.cn "‹md›borrowed" QLs.nil) (QE.cn "Nat" QLs.nil), QE.lit 1, QE.app (QE.cn "instOfNatNat" QLs.nil) (QE.lit 1)];
   let lhs := qeMkApp (QE.cn "Nat.land" QLs.nil) [one, qeMkApp (QE.cn "Nat.shiftRight" QLs.nil) [QE.lit mask, QE.lit i]];
   qeMkApp (QE.cn "Nat.ne_of_beq_eq_false" QLs.nil) [lhs, qMkNatLit 1, qeMkApp (QE.cn "Eq.refl" (QLs.cons (QL.succ QL.zero) QLs.nil)) [QE.cn "Bool" QLs.nil, QE.cn "Bool.false" QLs.nil]])

def qSpMask (allc : List String) (cs : List String) : Nat := cs.foldl (fun m c => m + qPow2 (qIdxOfS allc c 0)) 0

partial def qSpFreeName (env : QEnv) (base : String) (i : Nat) : String :=
  if (qFind env (base ++ toString i)).qok then qSpFreeName env base (i + 1) else base ++ toString i

partial def qSpOld (ds : List QLD) (ty : QE) : String :=
  match ds with
  | [] => ""
  | d :: r => if (d.ldn.splitOn "._sparseCasesOn_").length > 1 && qeEqS d.ldt ty then d.ldn else qSpOld r ty

structure QSpc where
  spcn : String
  spcs : QS
  deriving Inhabited

-- 遞迴欄位的歸納假設（型別是 motive' 套用後 beta 化簡）
partial def qSpIhs (s : QS) (ind : String) (fs : List QD) (cT : QE → QE) (mot : QE → QE) (acc : List QD) : QFl :=
  match fs with
  | [] => QFl.mk acc.reverse s
  | f :: r =>
    (match qeHead (qWhnf s f.dty) with
     | QE.cn n _ => if strEq n ind then qSpIhs (qFresh s) ind r cT mot (QD.mk s.nx (qBaseName f.dn ++ "_ih") 0 (QE.pi "else" 0 (cT (QE.fv f.did)) (mot (QE.fv f.did))) :: acc)
       else qSpIhs s ind r cT mot acc
     | _ => qSpIhs s ind r cT mot acc)

partial def qSpAlts (s : QS) (ind : String) (us : QLs) (pes : List QE) (allc : List String) (cs : List String) (mds : List QD) (mask : Nat) (cT : QE → QE) (mot : QE → QE) (rest : List String) (acc : List QE) : QNrs :=
  match rest with
  | [] => QNrs.mk acc.reverse s
  | c :: r =>
    (let cc := qFind s.env c;
     let cty := qPiInstN (qeInstL (qCType cc) (qCLps cc) (qlsL us)) pes;
     let fl := qMkFields s cty [];
     let fes := fl.fds.map (fun d => QE.fv d.did);
     let ih := qSpIhs fl.fdst ind fl.fds cT mot [];
     let capp := qeMkApp (QE.cn c us) (pes ++ fes);
     let s2 := ih.fdst;
     let eD := QD.mk s2.nx "else" 0 (cT capp);
     let k := qIdxOfS cs c 0;
     let body := (match mds.drop k with
       | m :: _ => if k < cs.length then qeMkApp (QE.fv m.did) fes else QE.app (QE.fv eD.did) (qSpProof mask (qIdxOfS allc c 0))
       | [] => QE.app (QE.fv eD.did) (qSpProof mask (qIdxOfS allc c 0)));
     qSpAlts (qFresh s2) ind us pes allc cs mds mask cT mot r (qLamFv (fl.fds ++ ih.fds ++ [eD]) body :: acc))

partial def qSpMinors (s : QS) (us : QLs) (pes : List QE) (cs : List String) (mot : QE → QE) (acc : List QD) : QFl :=
  match cs with
  | [] => QFl.mk acc.reverse s
  | c :: r =>
    (let cc := qFind s.env c;
     let cty := qPiInstN (qeInstL (qCType cc) (qCLps cc) (qlsL us)) pes;
     let fl := qMkFields s cty [];
     let capp := qeMkApp (QE.cn c us) (pes ++ fl.fds.map (fun d => QE.fv d.did));
     let nm := (match (c.splitOn ".").reverse with
       | x :: _ => x
       | [] => c);
     let s2 := fl.fdst;
     qSpMinors (qFresh s2) us pes r mot (QD.mk s2.nx nm 0 (qPiFv fl.fds (mot capp)) :: acc))

def qMkSparse (s : QS) (ind : String) (ic : QC) (cs : List String) : QSpc :=
  (let co := qFind s.env (ind ++ ".casesOn");
   let lps := qCLps co;
   let ul := (match lps with
     | u :: _ => QL.param u
     | [] => QL.zero);
   let us := qlsOf ((lps.drop 1).map (fun n => QL.param n));
   let np := qIndNParams ic;
   let allc := qIndCtors ic;
   let mask := qSpMask allc cs;
   let pf := qMkFields s (qeInstL (qCType ic) (qCLps ic) (qlsL us)) [];
   if pf.fds.length != np then QSpc.mk "" s
   else
     (let pds := pf.fds.map (fun d => QD.mk d.did (qBaseName d.dn) 1 d.dty);
      let pes := pds.map (fun d => QE.fv d.did);
      let tyT := qeMkApp (QE.cn ind us) pes;
      let s1 := pf.fdst;
      let mid := s1.nx;
      let mD := QD.mk mid "motive" 1 (QE.pi "t" 0 tyT (QE.sort ul));
      let tD := QD.mk (mid + 1) "t" 0 tyT;
      let xD := QD.mk (mid + 2) "t" 0 tyT;
      let mot := (fun (x : QE) => QE.app (QE.fv mid) x);
      let cT := (fun (x : QE) => QE.pi "h" 0 (qSpHyp ind us pes mask x) (mot x));
      let motP := qLamFv [xD] (QE.pi "else" 0 (cT (QE.fv xD.did)) (mot (QE.fv xD.did)));
      let s2 := { s1 with nx := mid + 3 };
      let mfs := qSpMinors s2 us pes cs mot [];
      let mds := mfs.fds;
      let al := qSpAlts mfs.fdst ind us pes allc cs mds mask cT mot allc [];
      let s3 := al.fss;
      let eD := QD.mk s3.nx "else" 0 (cT (QE.fv tD.did));
      let ty := qPiFv (pds ++ [mD, tD] ++ mds ++ [eD]) (mot (QE.fv tD.did));
      let val := qLamFv (pds ++ [mD, tD] ++ mds) (qeMkApp (QE.cn (ind ++ ".rec") (QLs.cons ul us)) (pes ++ [motP] ++ al.fs ++ [QE.fv tD.did]));
      let env := s.env;
      let old := qSpOld env.locs ty;
      if !(strEq old "") then QSpc.mk old s
      else
        (let nm := qSpFreeName env ((if strEq s.dnm "" then "_example" else s.dnm) ++ "._sparseCasesOn_") 1;
         let h := (olName nm).nh.toNat;
         QSpc.mk nm { s with env := { env with locs := QLD.mk nm 1 lps ty val :: env.locs, reds := env.reds.set! (h % 4096) (h :: qRedGet env.reds (h % 4096)) } })))

partial def qMcCtorsOf (s : QS) (alts : List QMa) (acc : List String) : List String :=
  match alts with
  | [] => acc.reverse
  | a :: r => (let c := qPatCtorOf s (qMaHd a);
    if strEq c "" || acc.any (fun x => strEq x c) then qMcCtorsOf s r acc else qMcCtorsOf s r (c :: acc))

-- 決策樹（Lean 的 Match.process：變數、自然數值展開、值、建構子）
partial def qMcFirstRef (ps : List QE) (i : Nat) : Nat :=
  match ps with
  | [] => i
  | p :: r => if qIsFvE p then qMcFirstRef r (i + 1) else i

def qMoveFrontE (xs : List QE) (i : Nat) : List QE :=
  match xs.drop i with
  | x :: r => x :: (xs.take i ++ r)
  | [] => xs

def qMoveFrontD (xs : List QD) (i : Nat) : List QD :=
  match xs.drop i with
  | x :: r => x :: (xs.take i ++ r)
  | [] => xs

mutual
partial def qMcComp (s : QS) (vs : List QD) (cur : List QE) (mot : QE) (ulv : QL) (alts : List QMa) (hs : List QE) (avs : List (List Nat)) : QNr :=
  match vs with
  | [] => (match alts with
    | [] => QNr.mk (QE.sort QL.zero) (qErr s "match 缺少情況")
    | a :: _ =>
      (let ids := qNthNs avs a.mai;
       let args := if ids.isEmpty then [QE.cn "Unit.unit" QLs.nil] else ids.map (fun i => qSbLook a.masb i);
       QNr.mk (qeMkApp (qNthE hs a.mai) args) s))
  | v :: vr =>
    (let hds := alts.map qMaHd;
     let hasLit := hds.any qIsLitP;
     let hasCtor := hds.any (fun p => !(strEq (qPatCtorOf s p) ""));
     if hasLit && hasCtor then
       qMcComp s vs cur mot ulv (alts.map (fun a => QMa.mk a.mai (qNatExpand (qMaHd a) :: qMaTl a) a.masb)) hs avs
     else if hds.all qIsFvE then
       qMcComp s vr cur mot ulv (alts.map (fun a => QMa.mk a.mai (qMaTl a) ((qFvId (qMaHd a), QE.fv v.did) :: a.masb))) hs avs
     -- Lean 的 backward.match.rowMajor：先拆第一個情況的第一個可反駁 pattern；第一個情況全是變數時其餘情況都丟掉
     else if (match alts with
       | a :: _ :: _ => qMcFirstRef a.maps 0 == a.maps.length
       | _ => false) then
       qMcComp s vs cur mot ulv (alts.take 1) hs avs
     else if (match alts with
       | a :: _ => (let i := qMcFirstRef a.maps 0; i > 0 && i < a.maps.length)
       | [] => false) then
       (let i := (match alts with
          | a :: _ => qMcFirstRef a.maps 0
          | [] => 0);
        qMcComp s (qMoveFrontD vs i) cur mot ulv (alts.map (fun a => QMa.mk a.mai (qMoveFrontE a.maps i) a.masb)) hs avs)
     else if hasLit && hds.all (fun p => qIsFvE p || qIsLitP p) then qMcVal s v vr cur mot ulv alts hs avs
     else if hds.all (fun p => qIsFvE p || !(strEq (qPatCtorOf s p) "")) then qMcCtor s v vr cur mot ulv alts hs avs
     else QNr.mk (QE.sort QL.zero) (qErr s "不支援的 pattern"))

partial def qMcCtor (s : QS) (v : QD) (vr : List QD) (cur : List QE) (mot : QE) (ulv : QL) (alts : List QMa) (hs : List QE) (avs : List (List Nat)) : QNr :=
  (let t := qWhnf s v.dty;
   match qeHead t with
   | QE.cn ind ils =>
     (let ic := qFind s.env ind;
      if !(ic.qok && qCKind ic == 5) then QNr.mk (QE.sort QL.zero) (qErr s "match 的判別式不是歸納型別")
      else
        (let np := qIndNParams ic;
         let ps := (qeArgs t).take np;
         let x := s.nx;
         let mfn := QE.lam "x" 0 v.dty (qeAbst (qMotApp mot cur v.did (QE.fv x)) x 0);
         let allc := qIndCtors ic;
         let cs := qMcCtorsOf s alts [];
         let sparse := alts.any (fun a => qIsFvE (qMaHd a)) && !cs.isEmpty && cs.length < allc.length &&
           (qFind s.env (ind ++ ".ctorIdx")).qok && (qFind s.env "Nat.hasNotBit").qok;
         let sp := if sparse then qMkSparse (qFresh s) ind ic cs else QSpc.mk "" s;
         if strEq sp.spcn "" then
           (let r := qMcMinors (qFresh s) v vr cur mot ulv alts hs avs ils ps np allc [];
            QNr.mk (qeMkApp (QE.cn (ind ++ ".casesOn") (QLs.cons ulv ils)) (ps ++ [mfn, QE.fv v.did] ++ r.fs)) r.fss)
         else
           (let r := qMcMinors sp.spcs v vr cur mot ulv alts hs avs ils ps np cs [];
            let s2 := r.fss;
            let hD := QD.mk s2.nx "h" 0 (qSpHyp ind ils ps (qSpMask allc cs) (QE.fv v.did));
            let calts := (alts.filter (fun a => qIsFvE (qMaHd a))).map (fun a => QMa.mk a.mai (qMaTl a) ((qFvId (qMaHd a), QE.fv v.did) :: a.masb));
            let sub := qMcComp (qFresh s2) vr cur mot ulv calts hs avs;
            QNr.mk (qeMkApp (QE.cn sp.spcn (QLs.cons ulv ils)) (ps ++ [mfn, QE.fv v.did] ++ r.fs ++ [qLamFv [hD] sub.ne])) sub.ns)))
   | _ => QNr.mk (QE.sort QL.zero) (qErr s "match 的判別式不是歸納型別"))

partial def qMcMinors (s : QS) (v : QD) (vr : List QD) (cur : List QE) (mot : QE) (ulv : QL) (alts : List QMa) (hs : List QE) (avs : List (List Nat)) (ils : QLs) (ps : List QE) (np : Nat) (cs : List String) (acc : List QE) : QNrs :=
  match cs with
  | [] => QNrs.mk acc.reverse s
  | c :: rest =>
    (let cc := qFind s.env c;
     let cty := qPiInstN (qeInstL (qCType cc) (qCLps cc) (qlsL ils)) ps;
     let fl := qMkFields s cty [];
     let fes := fl.fds.map (fun d => QE.fv d.did);
     let cap := qeMkApp (QE.cn c ils) (ps ++ fes);
     let alts2 := qMcFilt fl.fdst c np v.did cap fes alts;
     let sub := qMcComp fl.fdst (fl.fds ++ vr) (cur.map (fun e => qReplFv e v.did cap)) mot ulv alts2 hs avs;
     qMcMinors sub.ns v vr cur mot ulv alts hs avs ils ps np rest (qLamFv fl.fds sub.ne :: acc))

-- 只有值與變數：dite (v = k) (Eq.ndrec_symm …) (fun h => …)
partial def qMcVal (s : QS) (v : QD) (vr : List QD) (cur : List QE) (mot : QE) (ulv : QL) (alts : List QMa) (hs : List QE) (avs : List (List Nat)) : QNr :=
  (let nat := QE.cn "Nat" QLs.nil;
   if !(qeEqS (qWhnf s v.dty) nat) then QNr.mk (QE.sort QL.zero) (qErr s "只支援 Nat 的值 pattern")
   else
     (let la := (match alts.filter (fun a => qIsLitP (qMaHd a)) with
        | a :: _ => a
        | [] => QMa.mk 0 [] []);
      let k := (match qPatLit (qMaHd la) with
        | some j => j
        | none => 0);
      let lit := qMkNatLit k;
      let talts := alts.foldr (fun a acc =>
        (let p := qMaHd a;
         let sb := qSbRepl a.masb v.did lit;
         if qIsLitK p k then QMa.mk a.mai (qMaTl a) sb :: acc
         else if qIsFvE p then QMa.mk a.mai (qMaTl a) ((qFvId p, lit) :: sb) :: acc
         else acc)) [];
      let ealts := alts.filter (fun a => !(qIsLitK (qMaHd a) k));
      let th := qMcComp s vr (cur.map (fun e => qReplFv e v.did lit)) mot ulv talts hs avs;
      let el := qMcComp th.ns (v :: vr) cur mot ulv ealts hs avs;
      let x := el.ns.nx;
      let one := QLs.cons (QL.succ QL.zero) QLs.nil;
      let mfn := QE.lam v.dn 0 v.dty (qeAbst (qMotApp mot cur v.did (QE.fv x)) x 0);
      let eqT := qeMkApp (QE.cn "Eq" one) [nat, QE.fv v.did, lit];
      let thT := qeMkApp (QE.cn "Eq.ndrec_symm" (QLs.cons ulv one)) [nat, lit, mfn, th.ne, QE.fv v.did];
      let elT := QE.lam ("h_" ++ toString (la.mai + 1)) 0 (QE.app (QE.cn "Not" QLs.nil) eqT) el.ne;
      QNr.mk (qeMkApp (QE.cn "dite" (QLs.cons ulv QLs.nil)) [qeMkApp mot cur, eqT, qeMkApp (QE.cn "instDecidableEqNat" QLs.nil) [QE.fv v.did, lit], thT, elT]) (qFresh el.ns)))
end

-- 判別式的綁定子名稱：區域變數 n → n✝，其他 → x✝
def qDiscName (s : QS) (e : QE) : String :=
  match e with
  | QE.fv i => (let d := qCtxLook s.ctx i; if (d.dn.splitOn "✝").length > 1 then "x._@.0" else d.dn ++ "._@.0")
  | _ => "x._@.0"

partial def qMkXds (s : QS) (ds : List QE) (ts : List QE) (i : Nat) : List QD :=
  match ds with
  | [] => []
  | d :: r => (match ts with
    | [] => []
    | t :: tr => QD.mk i (qDiscName s d) 0 t :: qMkXds s r tr (i + 1))

partial def qMkHds (ats : List QE) (i : Nat) (j : Nat) : List QD :=
  match ats with
  | [] => []
  | t :: r => QD.mk i ("h_" ++ toString j) 0 t :: qMkHds r (i + 1) (j + 1)

partial def qMaInit (ps : List (List QE)) (i : Nat) : List QMa :=
  match ps with
  | [] => []
  | p :: r => QMa.mk i p [] :: qMaInit r (i + 1)

def qIsMatcherLd (d : QLD) : Bool := d.ldk == 1 && (d.ldn.splitOn ".match_").length > 1

-- match：判別式、各分支（pattern 變數成為區域變數）、建立 matcher
structure QMDs where
  mdes : List QE
  mdts : List QE
  mdst : QS
  deriving Inhabited

structure QMAs where
  mapats : List (List QE)
  mavars : List (List QD)
  maes : List QE
  mast : QS
  deriving Inhabited

structure QMPs where
  mpos : List QE
  mpids : List Nat
  mpws : List Nat
  mpst : QS
  deriving Inhabited

structure QMk where
  mkt : QE
  mks : QS
  deriving Inhabited

-- 建立（或重用）matcher，回傳 f.match_N.{…} params motive discrs alts
partial def qLmBack (ms : List Nat) (n : String) : QL :=
  match ms with
  | [] => QL.param n
  | m :: r => if strEq n ("‹lm›" ++ toString m) then QL.mv m else qLmBack r n

partial def qLMvs (l : QL) (acc : List Nat) : List Nat :=
  match l with
  | QL.mv i => if acc.any (fun j => j == i) then acc else acc ++ [i]
  | QL.succ a => qLMvs a acc
  | QL.max a b => qLMvs b (qLMvs a acc)
  | QL.imax a b => qLMvs b (qLMvs a acc)
  | _ => acc

partial def qLMvsL (ls : List QL) (acc : List Nat) : List Nat :=
  match ls with
  | [] => acc
  | l :: r => qLMvsL r (qLMvs l acc)

partial def qEMvs (e : QE) (acc : List Nat) : List Nat :=
  match e with
  | QE.sort l => qLMvs l acc
  | QE.cn _ ls => qLMvsL (qlsL ls) acc
  | QE.app f a => qEMvs a (qEMvs f acc)
  | QE.lam _ _ t b => qEMvs b (qEMvs t acc)
  | QE.pi _ _ t b => qEMvs b (qEMvs t acc)
  | QE.lete _ t v b => qEMvs b (qEMvs v (qEMvs t acc))
  | QE.proj _ _ x => qEMvs x acc
  | _ => acc

def qMkMatcher (s : QS) (ds : List QE) (dts : List QE) (pats : List (List QE)) (avd : List (List QD)) (ret : QE) (altEs : List QE) : QMk :=
  (let nd := ds.length;
   let na := pats.length;
   let n0 := s.nx;
   let s1 := { s with nx := n0 + 1 + nd + na };
   let rl := qlSimp (qSortOf s (qInfer s ret));
   let prop := qlEqS rl QL.zero;
   let ulv := if prop then QL.zero else QL.param "‹m›";
   let xds := qMkXds s ds dts (n0 + 1);
   let xes := xds.map (fun d => QE.fv d.did);
   let mot := QE.fv n0;
   let mqd := QD.mk n0 "motive" 0 (qPiFv xds (QE.sort ulv));
   let ats := (pats.zip avd).map (fun pv => (match pv with
     | (ps, vds) =>
       (let body := qeMkApp mot ps;
        if vds.isEmpty then QE.pi "_" 0 (QE.cn "Unit" QLs.nil) body else qPiFv vds body)));
   let hqd := qMkHds ats (n0 + 1 + nd) 1;
   let bs := mqd :: (xds ++ hqd);
   let ty0 := qeIM s (qPiFv bs (qeMkApp mot xes));
   let tr := qMcComp s1 xds xes mot ulv (qMaInit pats 0) (hqd.map (fun d => QE.fv d.did)) (avd.map (fun vds => vds.map (fun d => d.did)));
   let s2 := tr.ns;
   let val0 := qeIM s2 (qLamFv bs tr.ne);
   let fvs := qFvClose s2.ctx (qeFvs val0 (qeFvs ty0 []));
   let pds := (s2.ctx.reverse.filter (fun d => qMemN fvs d.did)).map (fun d => QD.mk d.did d.dn d.dbi (qeIM s2 d.dty));
   let lms := qEMvs (qeIM s2 (qLamFv pds val0)) (qEMvs (qeIM s2 (qPiFv pds ty0)) []);
   -- 還沒決定的 level metavariable 也變成 matcher 的宇宙參數（Lean 的 Closure.mkValueTypeClosure）
   let slm := { s2 with lasg := lms.map (fun m => (m, QL.param ("‹lm›" ++ toString m))) ++ s2.lasg };
   let ty1 := qeIM slm (qPiFv pds ty0);
   let val1 := qeIM slm (qLamFv pds val0);
   if !(strEq s2.err "") then QMk.mk (QE.sort QL.zero) s2
   else if qeAnyMv ty1 || qeAnyMv val1 then QMk.mk (QE.sort QL.zero) (qErr s2 "match：型別還有未知數")
   else
     (let olds := (qEParams val1 (qEParams ty1 [])).filter (fun n => !(strEq n "‹m›"));
      let news := qUNames 1 olds.length;
      let mlv := "u_" ++ toString (olds.length + 1);
      let ty := qeInstL ty1 (olds ++ ["‹m›"]) (news.map (fun n => QL.param n) ++ [QL.param mlv]);
      let val := qeInstL val1 (olds ++ ["‹m›"]) (news.map (fun n => QL.param n) ++ [QL.param mlv]);
      let lps := if prop then news else news ++ [mlv];
      let env := s2.env;
      let old := env.locs.filter (fun d => qIsMatcherLd d && d.ldps.length == lps.length && qeEqS d.ldt ty && qeEqS d.ldv val);
      let nm := (match old with
        | d :: _ => d.ldn
        | [] => (if strEq s.dnm "" then "_example" else s.dnm) ++ ".match_" ++ toString s.mcnt ++ (if s.dthm then "_1" else ""));
      let s3 := (if old.isEmpty then
         (let h := (olName nm).nh.toNat;
          { s2 with env := { env with locs := QLD.mk nm 1 lps ty val :: env.locs, reds := env.reds.set! (h % 4096) (h :: qRedGet env.reds (h % 4096)), mats := (nm, ([pds.length, nd] ++ avd.map (fun vds => if vds.isEmpty then 1 else vds.length), ds.map (fun _ => ""))) :: env.mats }, mcnt := s2.mcnt + 1 })
        else s2);
      let lvls := olds.map (fun n => qLmBack lms n) ++ (if prop then [] else [qlNorm (qlIMS s2 rl)]);
      let motT := qLamFv xds (qReplAll ret ds xes);
      QMk.mk (qeMkApp (QE.cn nm (qlsOf lvls)) (pds.map (fun d => QE.fv d.did) ++ [motT] ++ ds ++ altEs)) s3))

-- level 語法裡的 _ 換成新的 level metavariable
structure QLFl where
  lp : QL
  lfs2 : QS
  deriving Inhabited

-- ---- v3.12：do 記法（照 Lean 新的 do elaborator：CPS、mkBindUnlessPure、join point、forIn）
def qxI (n : String) : QX := QX.id n false

def qxA2 (f : QX) (a : QX) (b : QX) : QX := QX.app (QX.app f a) b

def qxA3 (f : QX) (a : QX) (b : QX) (c : QX) : QX := QX.app (QX.app (QX.app f a) b) c

def qxAs (f : QX) (xs : List QX) : QX := xs.foldl (fun acc a => QX.app acc a) f

-- mkPureApp／mkBindApp：monad 與型別都明確給定
def qxPureM (mm : QX) (gm : QX) (e : QX) : QX := qxAs (QX.id "Pure.pure" true) [mm, QX.hole, gm, e]

def qxBindM (mm : QX) (a : QX) (e : QX) (f : QX) : QX := QX.app (QX.id "‹noexp›" false) (qxAs (QX.id "Bind.bind" true) [mm, QX.hole, a, QX.hole, e, f])

partial def qCtxByNm (xs : List QD) (n : String) : Option QD :=
  match xs with
  | [] => none
  | d :: r => if strEq d.dn n then some d else qCtxByNm r n

-- 已展開的 QE 當作 QX（型別）
def qxOfTy (s : QS) (t : QE) : QX := (let t2 := qeIM s t; QX.pre t2 (qInfer s t2))

def qDoVarTy (s : QS) (n : String) : QX :=
  match qCtxByNm s.ctx n with
  | some d => qxOfTy s d.dty
  | none => QX.hole

def qxIsId (x : QX) (n : String) : Bool :=
  match x with
  | QX.id m _ => strEq m n
  | _ => false

def qxIsPureOf (x : QX) : Option QX :=
  match x with
  | QX.app f a => if qxIsId f "pure" || qxIsId f "Pure.pure" then some a else none
  | _ => none

def qxIsUnitV (x : QX) : Bool := qxIsId x "Unit.unit" || qxIsId x "PUnit.unit"

def qxHead (x : QX) : QX :=
  match x with
  | QX.app f _ => qxHead f
  | _ => x

def qxHeadIs (x : QX) (n : String) : Bool := qxIsId (qxHead x) n

def qxArgN (x : QX) (i : Nat) (n : Nat) : QX :=
  match x with
  | QX.app f a => if i + 1 == n then a else qxArgN f i (n - 1)
  | _ => QX.hole

def qxIfHd (x : QX) : String :=
  match qxHead x with
  | QX.id m _ => if startsWith m "‹if›" then strSub m (strLen "‹if›") (strLen m) else "‹no›"
  | _ => "‹no›"

def qDobEs (x : QX) : List QX :=
  match x with
  | QX.dob es _ _ _ => qxsL es
  | _ => [x]

partial def qAlRhs (al : QAl) : List QX :=
  match al with
  | QAl.nil => []
  | QAl.cons _ r rest => r :: qAlRhs rest

partial def qAlMapRhs (al : QAl) (k : QDK) (lc : QDK) (ms : List String) : QAl :=
  match al with
  | QAl.nil => QAl.nil
  | QAl.cons ps r rest => QAl.cons ps (QX.dob (qxsOf (qDobEs r)) k lc ms) (qAlMapRhs rest k lc ms)

def qDoMatchAl (x : QX) : Option QAl :=
  match x with
  | QX.app f (QX.mt _ al) => if qxIsId f "‹match›" then some al else none
  | _ => none

-- 語法上的控制資訊（InferControlInfo）：一般出口數、重新指派的變數、是否有 return
partial def qDoExits (es : List QX) : Nat :=
  match es.reverse with
  | [] => 1
  | x :: _ =>
    if qxHeadIs x "‹ret›" || qxIsId x "‹break›" || qxIsId x "‹continue›" then 0
    else if !(strEq (qxIfHd x) "‹no›") then qDoExits (qDobEs (qxArgN x 1 3)) + qDoExits (qDobEs (qxArgN x 2 3))
    else (match qDoMatchAl x with
      | some al => (qAlRhs al).foldl (fun acc r => acc + qDoExits (qDobEs r)) 0
      | none => (match x with
        | QX.dob es _ _ _ => qDoExits (qxsL es)
        | _ => 1))

mutual
partial def qDoReas (es : List QX) (acc : List String) : List String :=
  match es with
  | [] => acc
  | x :: r => qDoReas r (qDoReas1 x acc)

partial def qDoReas1 (x : QX) (acc : List String) : List String :=
  match x with
  | QX.lt n _ v (QX.num k) => (let a2 := qDoReas1 v acc; if k == 5 || k == 6 then (if a2.any (fun m => strEq m n) then a2 else a2 ++ [n]) else a2)
  | QX.app f a => qDoReas1 f (qDoReas1 a acc)
  | QX.fn _ _ _ b => qDoReas1 b acc
  | QX.dob es _ _ _ => qDoReas (qxsL es) acc
  | QX.mt _ al => qDoReas (qAlRhs al) acc
  | _ => acc
end

mutual
partial def qDoHasRet (es : List QX) : Bool := es.any qDoHasRet1

partial def qDoHasRet1 (x : QX) : Bool :=
  match x with
  | QX.app f a => qxIsId f "‹ret›" || qDoHasRet1 f || qDoHasRet1 a
  | QX.lt _ _ v (QX.num _) => qDoHasRet1 v
  | QX.fn _ _ _ b => qDoHasRet1 b
  | QX.dob es _ _ _ => qDoHasRet (qxsL es)
  | QX.mt _ al => qDoHasRet (qAlRhs al)
  | _ => false
end

-- 迴圈狀態的 tuple：[return?, 可變變數…, unit?]
def qDoTuple (ms : List String) (ret : Bool) (rv : QX) : QX :=
  (let items := (if ret then [rv] else []) ++ ms.map qxI ++ (if ret && ms.isEmpty then [qxI "Unit.unit"] else []);
   match items with
   | [] => qxI "PUnit.unit"
   | _ => qMkTuple items)

-- bindMutVarsFromTuple；迴圈本體裡沒用到的 __r 不綁（mkLetFVars 的 usedLetOnly）
def qDoLetU (sk : Bool) (x : String) (v : QX) (b : QX) : QX := if sk && strEq x "__r" then b else QX.lt x QX.hole v b

partial def qDoUntuple (sk : Bool) (ns : List String) (b : QX) : QX :=
  match ns with
  | [] => b
  | [x] => qDoLetU sk x (qxI "__s") b
  | [x, y] => qDoLetU sk x (QX.app (qxI "Prod.fst") (qxI "__s")) (QX.lt y QX.hole (QX.app (qxI "Prod.snd") (qxI "__s")) b)
  | x :: r => qDoLetU sk x (QX.app (qxI "Prod.fst") (qxI "__s")) (QX.lt "__s" QX.hole (QX.app (qxI "Prod.snd") (qxI "__s")) (qDoUntuple sk r b))

def qDoNames (ms : List String) (ret : Bool) : List String := if ret then "__r" :: ms else ms

-- 接續的結果名稱與型別（mkUnit 是 __r : Unit）
def qDoKName (k : QDK) : String :=
  match k with
  | QDK.jmp _ _ rn _ => rn
  | QDK.rst _ _ _ rn _ => rn
  | _ => "__r"

def qDoKTy (k : QDK) : QX :=
  match k with
  | QDK.jmp _ _ _ rt => rt
  | QDK.rst _ _ _ _ rt => rt
  | _ => qxI "Unit"

-- 把結果 r 交給接續
def qDoK (k : QDK) (lc : QDK) (mm : QX) (gm : QX) (r : QX) : QX :=
  match k with
  | QDK.pur => qxPureM mm gm r
  | QDK.jmp jp ms _ _ => ms.foldl (fun acc m => QX.app acc (qxI m)) (QX.app (qxI jp) r)
  | QDK.rst es k2 ms _ _ => QX.dob es k2 lc ms
  | QDK.lp ms ret rt => qxPureM mm gm (QX.app (qxI "ForInStep.yield") (qDoTuple ms ret (QX.app (QX.id "Option.none" true) rt)))

def qDoRet (lc : QDK) (mm : QX) (gm : QX) (e : QX) : QX :=
  match lc with
  | QDK.lp ms ret rt => qxPureM mm gm (QX.app (qxI "ForInStep.done") (qDoTuple ms ret (qxA2 (QX.id "Option.some" true) rt e)))
  | _ => qxPureM mm gm e

def qDoBrk (lc : QDK) (mm : QX) (gm : QX) (yield : Bool) : QX :=
  match lc with
  | QDK.lp ms ret rt => qxPureM mm gm (QX.app (qxI (if yield then "ForInStep.yield" else "ForInStep.done")) (qDoTuple ms ret (QX.app (QX.id "Option.none" true) rt)))
  | _ => QX.err "break／continue 必須在迴圈裡"

def qDoIsNondup (k : QDK) : Bool :=
  match k with
  | QDK.rst _ _ _ _ _ => true
  | _ => false

-- mkBindUnlessPure：後面只剩 pure x（x 是剛綁定的變數）時直接回傳 e
def qDoPureOfVar (k : QDK) (lc : QDK) (n : String) : Bool :=
  match k with
  | QDK.rst es QDK.pur _ _ _ => (match qxsL es with
    | [y] => (match qxIsPureOf y with
      | some a => qxIsId a n
      | none => (match lc with
        | QDK.pur => qxHeadIs y "‹ret›" && qxIsId (qxArgN y 0 1) n
        | _ => false))
    | _ => false)
  | _ => false

-- (← e)：由內而外收集，換成 __do_lift 變數
structure QLift where
  lx : QX
  ll : List QX
  deriving Inhabited

structure QLifts where
  lsx : List QX
  lsl : List QX
  deriving Inhabited

mutual
partial def qDoLift (x : QX) (acc : List QX) : QLift :=
  match x with
  | QX.app f a =>
    if qxIsId f "‹lift›" then
      (let r := qDoLift a acc;
       QLift.mk (qxI ("__do_lift✝" ++ toString r.ll.length)) (r.ll ++ [r.lx]))
    else (let r1 := qDoLift f acc; let r2 := qDoLift a r1.ll; QLift.mk (QX.app r1.lx r2.lx) r2.ll)
  | QX.fn n bi t b => (let r1 := qDoLift t acc; let r2 := qDoLift b r1.ll; QLift.mk (QX.fn n bi r1.lx r2.lx) r2.ll)
  | QX.bop k f a b => (let r1 := qDoLift a acc; let r2 := qDoLift b r1.ll; QLift.mk (QX.bop k f r1.lx r2.lx) r2.ll)
  | QX.uop f a => (let r1 := qDoLift a acc; QLift.mk (QX.uop f r1.lx) r1.ll)
  | QX.ascr e t => (let r1 := qDoLift e acc; QLift.mk (QX.ascr r1.lx t) r1.ll)
  | QX.dot e f => (let r1 := qDoLift e acc; QLift.mk (QX.dot r1.lx f) r1.ll)
  | QX.lt n t v b => (let r1 := qDoLift v acc; let r2 := qDoLift b r1.ll; QLift.mk (QX.lt n t r1.lx r2.lx) r2.ll)
  | QX.mt ds al => (let r1 := qDoLiftL (qxsL ds) acc []; QLift.mk (QX.mt (qxsOf r1.lsx) al) r1.lsl)
  | _ => QLift.mk x acc

partial def qDoLiftL (xs : List QX) (acc : List QX) (done : List QX) : QLifts :=
  match xs with
  | [] => QLifts.mk done.reverse acc
  | x :: r => (let a := qDoLift x acc; qDoLiftL r a.ll (a.lx :: done))
end

partial def qDoWrapLifts (mm : QX) (ls : List QX) (i : Nat) (b : QX) : QX :=
  match ls with
  | [] => b
  | l :: r => qxBindM mm QX.hole l (QX.fn ("__do_lift✝" ++ toString i) 0 QX.hole (qDoWrapLifts mm r (i + 1) b))

-- 單一元素是動作 e：mkBindUnlessPure
def qDoAction (x : QX) (kn : QDK) (lc : QDK) (mm : QX) (gm : QX) : QX :=
  (let rn := qDoKName kn;
   let rt := qDoKTy kn;
   let dflt := qxBindM mm rt x (QX.fn rn 0 rt (qDoK kn lc mm gm (qxI rn)));
   match qxIsPureOf x with
   | some a => if strEq rn "__r" && qxIsUnitV a then qDoK kn lc mm gm a else dflt
   | none => dflt)

-- if／match 元素：接續不可複製（rst）而且一般出口 > 1 時建立 join point __do_jp
def qDoBranch (s : QS) (kn : QDK) (lc : QDK) (_ms : List String) (mm : QX) (gm : QX) (mty : QX) (nex : Nat) (rs : List String) (mk : QDK → QX) : QX :=
  (let jp := qDoIsNondup kn && nex > 1;
   if jp then
     (let rn := qDoKName kn;
      let rt := qDoKTy kn;
      let jty := QX.pi "" 0 rt (rs.foldr (fun m acc => QX.pi "" 0 (qDoVarTy s m) acc) mty);
      let jv := QX.fn rn 0 rt (rs.foldr (fun m acc => QX.fn m 0 (qDoVarTy s m) acc) (qDoK kn lc mm gm (qxI rn)));
      QX.lt "__do_jp⁑" jty jv (mk (QDK.jmp "__do_jp" rs rn rt)))
   else mk kn)

-- do 區塊的一步：第一個元素加上它的接續
def qDoStep (s : QS) (es : List QX) (k : QDK) (lc : QDK) (ms : List String) (exp : Option QE) : QX :=
  (let mi := (match exp with
     | some t => (match qWhnfCore s (qeIM s t) with
       | QE.app f a => (qxOfTy s f, qxOfTy s a)
       | _ => (QX.hole, QX.hole))
     | none => (QX.hole, QX.hole));
   let mm := (match mi with | (a, _) => a);
   let gm := (match mi with | (_, b) => b);
   let mty := (match exp with
     | some t => qxOfTy s (qWhnfCore s (qeIM s t))
     | none => QX.hole);
   match es with
   | [] => (match k with
     | QDK.pur => qxPureM mm gm (qxI "Unit.unit")
     | _ => qDoK k lc mm gm (qxI "Unit.unit"))
   | x0 :: rest =>
     (let lf := qDoLift x0 [];
      let x := lf.lx;
      let msA := (match x with
        | QX.lt n _ _ (QX.num kd) => if kd == 1 || kd == 4 then ms ++ [n] else ms
        | _ => ms);
      let kn := (match rest with
        | [] => k
        | _ => QDK.rst (qxsOf rest) k msA "__r" (qxI "Unit"));
      let body := (match x with
        | QX.lt n t v (QX.num kd) =>
          if kd <= 2 then QX.lt (if kd == 2 then n ++ "⁑" else n) t v (qDoK kn lc mm gm (qxI "Unit.unit"))
          else if kd <= 4 then
            (if qxHeadIs v "‹match›" || !(strEq (qxIfHd v) "‹no›") || (match v with | QX.dob _ _ _ _ => true | _ => false) then
               QX.dob (QXs.cons v QXs.nil) (QDK.rst (qxsOf rest) k msA n t) lc ms
             else if qDoPureOfVar kn lc n then v
             else qxBindM mm t v (QX.fn n 0 t (qDoK kn lc mm gm (qxI "Unit.unit"))))
          else if kd == 5 then QX.lt n (qDoVarTy s n) v (qDoK kn lc mm gm (qxI "Unit.unit"))
          else qxBindM mm (qDoVarTy s n) v (QX.fn "__x" 0 (qDoVarTy s n) (QX.lt n (qDoVarTy s n) (qxI "__x") (qDoK kn lc mm gm (qxI "Unit.unit"))))
        | QX.dob des _ _ _ => QX.dob des kn lc ms
        | _ =>
          if qxHeadIs x "‹ret›" then qDoRet lc mm gm (qxArgN x 0 1)
          else if qxIsId x "‹break›" then qDoBrk lc mm gm false
          else if qxIsId x "‹continue›" then qDoBrk lc mm gm true
          else if qxHeadIs x "‹for›" then
            (let xs := qxArgN x 0 2;
             let fb := qxArgN x 1 2;
             let bes := (match fb with
               | QX.fn _ _ _ b => qDobEs b
               | _ => []);
             let xn := (match fb with
               | QX.fn n _ _ _ => n
               | _ => "x");
             let rs := ms.filter (fun m => (qDoReas bes []).any (fun r => strEq r m));
             let ret := qDoHasRet bes;
             let gam := (match lc with
               | QDK.lp _ _ rt => rt
               | _ => gm);
             let lpk := QDK.lp rs ret gam;
             let none0 := QX.app (QX.id "Option.none" true) gam;
             let init := qDoTuple rs ret none0;
             let lam := QX.fn xn 0 QX.hole (QX.fn "__s" 0 QX.hole (qDoUntuple true (qDoNames rs ret) (QX.dob (qxsOf bes) lpk lpk ms)));
             let fapp := qxAs (QX.id "ForIn.forIn" true) [mm, QX.hole, QX.hole, QX.hole, QX.hole, xs, init, lam];
             let after := (if ret then
                 (let rv := if rs.isEmpty then QX.app (qxI "Prod.fst") (qxI "__r") else qxI "__r";
                  qxA3 (QX.app (QX.app (QX.id "Break.runK.match_1" true) gam) (QX.fn "_" 0 QX.hole mty)) rv
                    (QX.fn "r" 0 QX.hole (qDoRet lc mm gm (qxI "r"))) (QX.fn "_" 0 (qxI "Unit") (qDoK kn lc mm gm (qxI "Unit.unit"))))
               else qDoK kn lc mm gm (qxI "Unit.unit"));
             qxBindM mm QX.hole fapp (QX.fn "__s" 0 QX.hole (qDoUntuple false (qDoNames rs ret) after)))
          else if !(strEq (qxIfHd x) "‹no›") then
            (let hn := qxIfHd x;
             let c := qxArgN x 0 3;
             let te := qDobEs (qxArgN x 1 3);
             let ee := qDobEs (qxArgN x 2 3);
             let rs := ms.filter (fun m => (qDoReas ee (qDoReas te [])).any (fun r => strEq r m));
             qDoBranch s kn lc ms mm gm mty (qDoExits te + qDoExits ee) rs (fun kb =>
               (let tb := QX.dob (qxsOf te) kb lc ms;
                let eb := QX.dob (qxsOf ee) kb lc ms;
                if strEq hn "" then qxA3 (qxI "ite") c tb eb
                else qxA3 (qxI "dite") c (QX.fn hn 0 QX.hole tb) (QX.fn hn 0 QX.hole eb))))
          else (match x with
            | QX.app _ (QX.mt ds al) =>
              (if qxHeadIs x "‹match›" then
                 (let rhs := qAlRhs al;
                  let rs := ms.filter (fun m => (qDoReas rhs []).any (fun r => strEq r m));
                  qDoBranch s kn lc ms mm gm mty (rhs.foldl (fun acc r => acc + qDoExits (qDobEs r)) 0) rs
                    (fun kb => QX.mt ds (qAlMapRhs al kb lc ms)))
               else qDoAction x kn lc mm gm)
            | _ => (match k with
              | QDK.pur => (match rest with
                | [] => x
                | _ => qDoAction x kn lc mm gm)
              | _ => qDoAction x kn lc mm gm)));
      qDoWrapLifts mm lf.ll 0 body))

-- v3.14：tactic 序列：同一欄開頭的行、或深度 0 的 ; 分開
partial def qTacItemsGo (ts : TL) (col : Nat) (d : Nat) (cur : TL) (acc : List TL) (ns : Bool) : List TL :=
  (let fin := (match cur with | TL.nil => acc | _ => qTRevGo cur TL.nil :: acc);
   if isEof (tokOf ts) then fin.reverse
   else if d == 0 && qTok ts ";" && !ns then qTacItemsGo (restOf ts) col d TL.nil fin false
   else if d == 0 && qTLineStart ts && qTCol ts <= col && !(qTok ts "|") then
     (match ts with
      | TL.cons t p r => qTacItemsGo r col (if qTOpen ts then d + 1 else d) (TL.cons t p TL.nil) fin (qTok ts "·" || qTok ts ".")
      | TL.nil => fin.reverse)
   else
     (match ts with
      | TL.cons t p r => qTacItemsGo r col (if qTOpen ts then d + 1 else if qTClose ts then d - 1 else d) (TL.cons t p cur) acc (ns || (d == 0 && qTok ts "=>"))
      | TL.nil => fin.reverse))

def qTacItems (ts : TL) : List TL := qTacItemsGo ts (qTCol ts) 0 TL.nil [] (qTok ts "·" || qTok ts ".")

-- with 之後的分支：深度 0 的 |（欄位與第一個 | 相同）分開；每個分支不含 |
partial def qTacAltsGo (ts : TL) (col : Nat) (d : Nat) (cur : TL) (acc : List TL) : List TL :=
  (let fin := (match cur with | TL.nil => acc | _ => qTRevGo cur TL.nil :: acc);
   if isEof (tokOf ts) then fin.reverse
   else if d == 0 && qTok ts "|" && qTCol ts == col then qTacAltsGo (restOf ts) col d TL.nil fin
   else
     (match ts with
      | TL.cons t p r => qTacAltsGo r col (if qTOpen ts then d + 1 else if qTClose ts then d - 1 else d) (TL.cons t p cur) acc
      | TL.nil => fin.reverse))

def qTacAlts (ts : TL) : List TL := qTacAltsGo ts (qTCol ts) 0 TL.nil []

-- 記號串切到某個記號（深度 0）為止：(之前, 之後)
partial def qTSplitAt (ts : TL) (w : String) (d : Nat) (acc : TL) : (TL × TL) :=
  if isEof (tokOf ts) then (qTRevGo acc TL.nil, TL.nil)
  else if d == 0 && qTok ts w then (qTRevGo acc TL.nil, restOf ts)
  else
    (match ts with
     | TL.cons t p r => qTSplitAt r w (if qTOpen ts then d + 1 else if qTClose ts then d - 1 else d) (TL.cons t p acc)
     | TL.nil => (qTRevGo acc TL.nil, TL.nil))

-- 名稱串（intro x y、| succ k ih）
partial def qTNames (ts : TL) (acc : List String) : List String :=
  match tokOf ts with
  | Tok.id x => qTNames (restOf ts) (x :: acc)
  | _ => acc.reverse

structure QTM where
  tms : QS
  tty : QE
  tmv : List (Nat × Nat)
  deriving Inhabited

-- DiscrTree.Key 的文字形式：* o > #n s… c名稱/元數 p結構/欄位/元數 f編號/元數
def qSimKey (fs : List OF) (k : Nat) : String :=
  if k % 2 == 1 then (if k / 2 == 0 then "*" else if k / 2 == 1 then "o" else ">")
  else
    (let t := ofTag fs k;
     if t == 4 then "c" ++ ofName fs (ofFld fs k 0) ++ "/" ++ toString (ofNat (ofFld fs k 1))
     else if t == 6 then "p" ++ ofName fs (ofFld fs k 0) ++ "/" ++ toString (ofNat (ofFld fs k 1)) ++ "/" ++ toString (ofNat (ofFld fs k 2))
     else if t == 2 then
       (let l := ofFld fs k 0;
        if ofTag fs l == 0 then "#" ++ toString (ofNat (ofFld fs l 0)) else "s" ++ ofStr fs (ofFld fs l 0))
     else "f?")

def qSimOf (fs : List OF) (st : Nat) : QSL :=
  (let pe := ofFld fs st 2;
   let nm := if pe % 2 == 0 && ofTag fs pe == 4 then ofName fs (ofFld fs pe 0) else "";
   QSL.mk ((ofArr fs (ofFld fs st 0)).map (fun k => qSimKey fs k)) nm (QE.sort QL.zero) (ofNat (ofFld fs st 3))
     (ofScB fs st 0 == 1) (ofScB fs st 1 == 1) (ofScB fs st 2 == 1))

-- 根鍵的桶（跟 qSimBk 一樣的規則）
def qSimBkOf (k : String) : Nat :=
  if strEq k "*" then 4096
  else if startsWith k "c" || startsWith k "p" then
    (let n := strSub k 1 (strLen k);
     let ps := n.splitOn "/";
     qSimBkN (if startsWith k "c" then String.intercalate "/" (ps.take (ps.length - 1)) else String.intercalate "/" (ps.take (ps.length - 2))))
  else if startsWith k "#" || startsWith k "s" then qSimBkN "‹lit›"
  else if strEq k "o" then qSimBkN "‹other›"
  else if strEq k ">" then qSimBkN "‹arrow›"
  else qSimBkN "‹fvar›"

-- 全域 simp 定理：某根鍵的候選（依加入順序）
def qSimGlobal (env : QEnv) (k : String) (post : Bool) : List QSL :=
  ((env.sims[qSimBkOf k]!).reverse.map (fun p => (match p with
    | (mi, st) => qSimOf (qModGet env.mods mi) st))).filter (fun l => l.spost == post && (match l.sk with
      | k0 :: _ => strEq k0 k
      | [] => false))

-- 鍵序列的比較：第一個不同處，* 在前
partial def qSimKLt (a : List String) (b : List String) : Bool :=
  match a, b with
  | x :: r, y :: q => if strEq x y then qSimKLt r q else strEq x "*"
  | _, _ => false

partial def qSimInsK (x : QSL × Nat) (ys : List (QSL × Nat)) : List (QSL × Nat) :=
  match ys with
  | [] => [x]
  | y :: r => (match x, y with
    | (a, _), (b, _) => if qSimKLt a.sk b.sk then x :: ys else y :: qSimInsK x r)

partial def qSimInsP (x : QSL × Nat) (ys : List (QSL × Nat)) : List (QSL × Nat) :=
  match ys with
  | [] => [x]
  | y :: r => (match x, y with
    | (a, _), (b, _) => if a.sp > b.sp then x :: ys else y :: qSimInsP x r)

structure QSR where
  rs : QS
  re : QE
  rp : Option QE
  deriving Inhabited

structure QSX where
  lems : List QSL
  only : Bool
  dd : Nat
  deriving Inhabited

structure QG where
  gm : Nat
  gctx : List QD
  gty : QE
  deriving Inhabited

structure QTR where
  tst : QS
  tgs : List QG
  deriving Inhabited

def qGAsg (s : QS) (m : Nat) (e : QE) : QS := { s with asg := (m, e) :: s.asg }

-- 延後指派由新到舊解開（新的在內層）
def qTacResolve (s : QS) (ds : List QDly) : QS :=
  ds.foldl (fun st d =>
    (let inner := qeAbst (qeIM st (QE.mv d.dg2)) d.dd.did 0;
     if d.dk == 0 then qGAsg st d.dg (QE.lam d.dd.dn d.dd.dbi (qeIM st d.dd.dty) inner)
     else if d.dk == 2 then qGAsg st d.dg (QE.lete (d.dd.dn ++ "⁑") (qeIM st d.dd.dty) (qeIM st d.dv) inner)
     else qGAsg st d.dg (qeInst inner 0 (qeIM st d.dv)))) s

-- v3.14：Lean 的 kabstract：前序走訪，頭與引數個數相同且 defeq 的子項換成 bvar
structure QKA where
  kas : QS
  kae : QE
  kaf : Bool
  deriving Inhabited

def qHeadSame (e : QE) (p : QE) : Bool :=
  (match qeHead e, qeHead p with
   | QE.cn a _, QE.cn b _ => strEq a b
   | QE.fv i, QE.fv j => i == j
   | QE.mv i, QE.mv j => i == j
   | QE.lit a, QE.lit b => a == b
   | QE.lstr a, QE.lstr b => strEq a b
   | QE.sort _, QE.sort _ => true
   | _, _ => false) && (qeArgs e).length == (qeArgs p).length

mutual
partial def qKAbst (s : QS) (e : QE) (p : QE) (off : Nat) : QKA :=
  if qLoose e 0 || !(qHeadSame e p) then qKAbstCh s e p off
  else
    (let b := qDefEq { s with trans := 1 } e p;
     if b.ok then QKA.mk { b.st with trans := s.trans } (QE.bv off) true else qKAbstCh s e p off)

partial def qKAbstCh (s : QS) (e : QE) (p : QE) (off : Nat) : QKA :=
  match e with
  | QE.app f a => (let r1 := qKAbst s f p off; let r2 := qKAbst r1.kas a p off; QKA.mk r2.kas (QE.app r1.kae r2.kae) (r1.kaf || r2.kaf))
  | QE.lam n bi t b => (let r1 := qKAbst s t p off; let r2 := qKAbst r1.kas b p (off + 1); QKA.mk r2.kas (QE.lam n bi r1.kae r2.kae) (r1.kaf || r2.kaf))
  | QE.pi n bi t b => (let r1 := qKAbst s t p off; let r2 := qKAbst r1.kas b p (off + 1); QKA.mk r2.kas (QE.pi n bi r1.kae r2.kae) (r1.kaf || r2.kaf))
  | QE.lete n t v b =>
    (let r1 := qKAbst s t p off; let r2 := qKAbst r1.kas v p off; let r3 := qKAbst r2.kas b p (off + 1);
     QKA.mk r3.kas (QE.lete n r1.kae r2.kae r3.kae) (r1.kaf || r2.kaf || r3.kaf))
  | QE.proj n i x => (let r1 := qKAbst s x p off; QKA.mk r1.kas (QE.proj n i r1.kae) r1.kaf)
  | _ => QKA.mk s e false
end

partial def qeAnyFv (e : QE) : Bool :=
  match e with
  | QE.fv _ => true
  | QE.app f a => qeAnyFv f || qeAnyFv a
  | QE.lam _ _ t b => qeAnyFv t || qeAnyFv b
  | QE.pi _ _ t b => qeAnyFv t || qeAnyFv b
  | QE.lete _ t v b => qeAnyFv t || qeAnyFv v || qeAnyFv b
  | QE.proj _ _ x => qeAnyFv x
  | _ => false

-- with 的分支：| 名稱 變數… => tactics
structure QAlt where
  anm : String
  ans : List String
  abody : TL
  deriving Inhabited

def qTacAltParse (alts : List TL) : List QAlt :=
  alts.map (fun al => (match qTSplitAt al "=>" 0 TL.nil with
    | (hd, body) => (match qTNames hd [] with
      | n :: ns => QAlt.mk n ns body
      | [] => QAlt.mk "_" [] body)))

def qLastComp (n : String) : String :=
  match (n.splitOn ".").reverse with
  | x :: _ => x
  | [] => n

partial def qAltFind (as : List QAlt) (cn : String) : Option QAlt :=
  match as.filter (fun a => strEq (qLastComp a.anm) cn) with
  | a :: _ => some a
  | [] => (match as.filter (fun a => strEq a.anm "_") with
    | a :: _ => some a
    | [] => none)

partial def qPiCnt (t : QE) : Nat :=
  match t with
  | QE.pi _ _ _ b => qPiCnt b + 1
  | _ => 0

-- 依序代入 pi 的前幾個參數
partial def qPiInstAll (t : QE) (xs : List QE) : QE :=
  match xs with
  | [] => t
  | x :: r => (match t with
    | QE.pi _ _ _ b => qPiInstAll (qeInstB b 0 x) r
    | _ => t)

-- 剩下的 pi 參數：(名稱, 型別)；型別裡不會再有前面參數的 bvar（遇到就用假的 fvar 代入）
partial def qPiBinders (t : QE) (k : Nat) : List (String × QE) :=
  if k == 0 then []
  else (match t with
    | QE.pi n _ d b => (n, d) :: qPiBinders (qeInst b 0 (QE.fv 999999999)) (k - 1)
    | _ => [])

-- rw 的規則：[← e, e', …]
partial def qRwRules (ts : TL) (acc : List (Bool × QX)) : List (Bool × QX) :=
  if isEof (tokOf ts) then acc.reverse
  else
    (let sym := qTok ts "←" || qTok ts "<-";
     let t1 := if sym then restOf ts else ts;
     match qTSplitAt t1 "," 0 TL.nil with
     | (x, r) => qRwRules r ((sym, (qpTerm x).px) :: acc))

-- v3.13：使用者記法展開：記法的右手邊（宣告時已前處理的文字）剖析後，把參數換成引數
def qxSubL (m : List (String × QX)) (n : String) : Option QX :=
  match m with
  | [] => none
  | (k, v) :: r => if strEq k n then some v else qxSubL r n

def qxSubDrop (m : List (String × QX)) (n : String) : List (String × QX) :=
  m.filter (fun p => (match p with | (k, _) => !(strEq k n)))

partial def qxSubst (m : List (String × QX)) (x : QX) : QX :=
  match x with
  | QX.id n _ => (match qxSubL m n with | some v => v | none => x)
  | QX.app f a => QX.app (qxSubst m f) (qxSubst m a)
  | QX.fn n bi t b => QX.fn n bi (qxSubst m t) (qxSubst (qxSubDrop m n) b)
  | QX.pi n bi t b => QX.pi n bi (qxSubst m t) (qxSubst (qxSubDrop m n) b)
  | QX.ascr e t => QX.ascr (qxSubst m e) (qxSubst m t)
  | QX.dot e f => QX.dot (qxSubst m e) f
  | QX.bop k f a b => QX.bop k f (qxSubst m a) (qxSubst m b)
  | QX.uop f a => QX.uop f (qxSubst m a)
  | QX.lt n t v b => QX.lt n (qxSubst m t) (qxSubst m v) (qxSubst (qxSubDrop m n) b)
  | _ => x

def qNtLook (us : List (String × (List String × String))) (i : String) : Option (List String × String) :=
  match us.find? (fun p => (match p with | (k, _) => strEq k i)) with
  | some (_, v) => some v
  | none => none

def qNtExp (env : QEnv) (n : String) (args : List QX) : QX :=
  match qNtLook env.unts (strSub n (strLen "‹nt›") (strLen n)) with
  | some (ps, rhs) =>
    if ps.length != args.length then QX.err "記法的引數個數不對"
    else (let tp := qpTerm (lexFrom rhs 0); qxSubst (ps.zip args) tp.px)
  | none => QX.err ("找不到記法 " ++ n)

mutual
partial def qLvlFill (s : QS) (l : QL) : QLFl :=
  match l with
  | QL.param n => if strEq n "_" then QLFl.mk (QL.mv s.nx) (qNewLMv s) else QLFl.mk l s
  | QL.succ a => (let x := qLvlFill s a; QLFl.mk (QL.succ x.lp) x.lfs2)
  | QL.max a b => (let x := qLvlFill s a; let y := qLvlFill x.lfs2 b; QLFl.mk (QL.max x.lp y.lp) y.lfs2)
  | QL.imax a b => (let x := qLvlFill s a; let y := qLvlFill x.lfs2 b; QLFl.mk (QL.imax x.lp y.lp) y.lfs2)
  | _ => QLFl.mk l s

-- ---- v3.14：tactic（照 Lean 的 Lean.Elab.Tactic：目標是 metavariable，intro 用延後指派）----
partial def qElabTac (s : QS) (ts : TL) (exp : Option QE) : QER :=
  match exp with
  | none => QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s "by 需要預期型別")
  | some et =>
    (let s0 := qSynthFinal s;
     let gty := qeIM s0 et;
     let rid := s0.nx;
     let s1 := qNewMv s0 gty;
     let o := qTacSeq s1 [QG.mk rid s1.ctx gty] (qTacItems ts);
     if !(strEq o.tst.err "") then QER.mk (QE.mv rid) gty o.tst
     else
       (match o.tgs with
        | g :: _ => QER.mk (QE.mv rid) gty (qErr o.tst ("未解決的目標 " ++ qeDbg (qeIM o.tst g.gty)))
        | [] =>
          (let s2 := qTacResolve o.tst (o.tst.tdly.take (o.tst.tdly.length - s.tdly.length));
           QER.mk (qeIM s2 (QE.mv rid)) gty { s2 with tdly := s.tdly, ctx := s.ctx })))

partial def qTacSeq (s : QS) (gs : List QG) (items : List TL) : QTR :=
  match items with
  | [] => QTR.mk s gs
  | it :: r => if !(strEq s.err "") then QTR.mk s gs else (let o := qTac1 s gs it; qTacSeq o.tst o.tgs r)

partial def qTac1 (s : QS) (gs : List QG) (it : TL) : QTR :=
  match qTSplitAt it "<;>" 0 TL.nil with
  | (t1, t2) => if isEof (tokOf t2) then qTac1b s gs it else
    (match gs with
     | [] => QTR.mk (qErr s "沒有目標了") gs
     | g :: rest =>
       (let o := qTac1 s [g] t1;
        if !(strEq o.tst.err "") then o
        else
          (let o2 := o.tgs.foldl (fun acc h => (match acc with
             | (st, ns) => if !(strEq st.err "") then (st, ns) else (let r := qTac1 st [h] t2; (r.tst, ns ++ r.tgs)))) (o.tst, []);
           match o2 with
           | (st, ns) => QTR.mk st (ns ++ rest))))

partial def qTac1b (s : QS) (gs : List QG) (it : TL) : QTR :=
  match gs with
  | [] => QTR.mk (qErr s "沒有目標了") gs
  | g :: rest =>
    (let w := qTokText it;
     let a := restOf it;
     if strEq w "rfl" then qTacRfl s g rest
     else if strEq w "exact" then qTacExact s g rest (qpTerm a).px
     else if strEq w "intro" || strEq w "intros" then qTacIntros s g rest (qTNames a [])
     else if strEq w "apply" then qTacApply s g rest (qpTerm a).px
     else if strEq w "constructor" then qTacCtor s g rest
     else if strEq w "rw" || strEq w "rewrite" then qTacRwCmd s g rest a (strEq w "rw")
     else if strEq w "induction" then qTacElim s g rest a true
     else if strEq w "assumption" then qTacAsm s g rest g.gctx
     else if strEq w "have" then qTacHave s g rest a
     else if strEq w "show" then qTacShow s g rest (qpTerm a).px
     else if strEq w "exfalso" then qTacExfalso s g rest
     else if strEq w "trivial" then qTacTriv s g rest
     else if strEq w "decide" then qTacDecide s g rest
     else if strEq w "simp" then qTacSimp s g rest a
     else if strEq w "cases" then qTacElim s g rest a false
     else if strEq w "·" || strEq w "." then
       (let o := qTacSeq s [g] (qTacItems a);
        if !(strEq o.tst.err "") then o
        else (match o.tgs with
          | [] => QTR.mk o.tst rest
          | h :: _ => QTR.mk (qErr o.tst ("· 之後還有未解決的目標 " ++ qeDbg (qeIM o.tst h.gty))) rest))
     else QTR.mk (qErr s ("還不支援的 tactic " ++ w)) gs)

partial def qTacRfl (s : QS) (g : QG) (rest : List QG) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   let t := qeIM s1 g.gty;
   let t2 := (match qeHead t with
     | QE.cn _ _ => t
     | _ => qWhnf s1 t);
   match qeHead t2 with
   | QE.cn n ls =>
     (let ags := qeArgs t2;
      if strEq n "Eq" && ags.length == 3 then
        (let b := qDefEq s1 (qNthE ags 1) (qNthE ags 2);
         if b.ok then QTR.mk { (qGAsg b.st g.gm (qeMkApp (QE.cn "Eq.refl" ls) [qNthE ags 0, qNthE ags 1])) with ctx := s.ctx } rest
         else QTR.mk (qErr s ("rfl 失敗：" ++ qeDbg t2)) (g :: rest))
      else if strEq n "Iff" && ags.length == 2 then
        (let b := qDefEq s1 (qNthE ags 0) (qNthE ags 1);
         if b.ok then QTR.mk { (qGAsg b.st g.gm (QE.app (QE.cn "Iff.rfl" QLs.nil) (qNthE ags 0))) with ctx := s.ctx } rest
         else QTR.mk (qErr s ("rfl 失敗：" ++ qeDbg t2)) (g :: rest))
      else if strEq n "HEq" && ags.length == 4 then
        (let b := qDefEq s1 (qNthE ags 1) (qNthE ags 3);
         if b.ok then QTR.mk { (qGAsg b.st g.gm (qeMkApp (QE.cn "HEq.refl" ls) [qNthE ags 0, qNthE ags 1])) with ctx := s.ctx } rest
         else QTR.mk (qErr s ("rfl 失敗：" ++ qeDbg t2)) (g :: rest))
      else QTR.mk (qErr s ("rfl 不適用：" ++ qeDbg t2)) (g :: rest))
   | _ => QTR.mk (qErr s ("rfl 不適用：" ++ qeDbg t2)) (g :: rest))

partial def qTacExact (s : QS) (g : QG) (rest : List QG) (x : QX) : QTR :=
  (let r := qElab { s with ctx := g.gctx } x (some g.gty);
   let s2 := qSynthFinal r.es;
   if !(strEq s2.err "") then QTR.mk s2 (g :: rest)
   else QTR.mk { (qGAsg s2 g.gm (qeIM s2 r.ee)) with ctx := s.ctx } rest)

partial def qTacIntros (s : QS) (g : QG) (rest : List QG) (ns : List String) : QTR :=
  match ns with
  | [] => qTacIntro1 s g rest ""
  | [n] => qTacIntro1 s g rest n
  | n :: r =>
    (let o := qTacIntro1 s g rest n;
     match o.tgs with
     | g2 :: rest2 => if strEq o.tst.err "" then qTacIntros o.tst g2 rest2 r else o
     | [] => o)

partial def qTacIntro1 (s : QS) (g : QG) (rest : List QG) (n : String) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   let t0 := qeIM s1 g.gty;
   let t := (match t0 with
     | QE.pi _ _ _ _ => t0
     | _ => qWhnf s1 t0);
   match t with
   | QE.pi bn bi dom body =>
     (let nm := if strEq n "" || strEq n "_" then bn ++ "._@.0" else n;
      let xid := s1.nx;
      let s2 := qAddLocal s1 nm bi dom;
      let d := (match s2.ctx with
        | x :: _ => x
        | [] => QD.mk xid nm bi dom);
      let gty2 := qeInst body 0 (QE.fv xid);
      let gid := s2.nx;
      let s3 := qNewMv s2 gty2;
      QTR.mk { s3 with ctx := s.ctx, tdly := QDly.mk g.gm gid d 0 (QE.lit 0) :: s3.tdly } (QG.mk gid s2.ctx gty2 :: rest))
   | _ => QTR.mk (qErr s ("intro：目標不是函式型別 " ++ qeDbg t)) (g :: rest))

-- apply e：e 的型別補上 k 個 metavariable，使結論與目標一致（k 從「e 的參數個數 − 目標的參數個數」開始試）
partial def qTacApply (s : QS) (g : QG) (rest : List QG) (x : QX) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   let r := qElab s1 x none;
   let s2 := qSynthLoop r.es;
   let ft := qeIM s2 r.et;
   let ea := qPiArity s2 ft 0;
   let ta := qPiArity s2 (qeIM s2 g.gty) 0;
   qTacApplyK s g rest (qeIM s2 r.ee) ft { s2 with ctx := g.gctx } (ea - ta) ea)

partial def qPiArity (s : QS) (t : QE) (k : Nat) : Nat :=
  match t with
  | QE.pi _ _ _ b => qPiArity s b (k + 1)
  | _ => (match qWhnf s t with
    | QE.pi _ _ _ b => qPiArity s b (k + 1)
    | _ => k)

partial def qTacApplyK (s : QS) (g : QG) (rest : List QG) (f : QE) (ft : QE) (s2 : QS) (k : Nat) (kmax : Nat) : QTR :=
  if k > kmax then QTR.mk (qErr s ("apply 失敗：" ++ qeDbg ft ++ " 與目標 " ++ qeDbg (qeIM s2 g.gty) ++ " 不符")) (g :: rest)
  else
    (let m := qTacMvs s2 ft k [];
     let b := qDefEq m.tms (qeIM m.tms m.tty) (qeIM m.tms g.gty);
     if !b.ok then qTacApplyK s g rest f ft s2 (k + 1) kmax
     else
       (let s3 := qSynthLoop b.st;
        let open1 := m.tmv.filter (fun q => (match q with
          | (i, bi) => bi != 3 && (match qAsgLook s3.asg i with
            | some _ => false
            | none => true)));
        let tys := open1.map (fun q => (match q with | (i, _) => (i, qeIM s3 (qMvType s3 i))));
        let dep := tys.filter (fun q => (match q with
          | (i, _) => tys.any (fun q2 => (match q2 with | (j, t) => j != i && qeHasMv t i))));
        let nondep := tys.filter (fun q => (match q with
          | (i, _) => !(dep.any (fun q2 => (match q2 with | (j, _) => j == i)))));
        let ngs := (nondep ++ dep).map (fun q => (match q with | (i, t) => QG.mk i g.gctx t));
        let pf := qeMkApp f (m.tmv.map (fun q => (match q with | (i, _) => QE.mv i)));
        QTR.mk { (qGAsg s3 g.gm pf) with ctx := s.ctx } (ngs ++ rest)))

partial def qTacMvs (s : QS) (t : QE) (k : Nat) (acc : List (Nat × Nat)) : QTM :=
  if k == 0 then QTM.mk s t acc.reverse
  else
    (let t2 := (match t with
       | QE.pi _ _ _ _ => t
       | _ => qWhnf s t);
     match t2 with
     | QE.pi _ bi dom body =>
       (let i := s.nx;
        let s1 := qNewMv s dom;
        let s2 := if bi == 3 then { s1 with pend := s1.pend ++ [i] } else s1;
        qTacMvs s2 (qeInst body 0 (QE.mv i)) (k - 1) ((i, bi) :: acc))
     | _ => QTM.mk s t2 acc.reverse)

-- rw [rules] (at h)：照 Lean 的 Rewrite：kabstract、motive fun _a => …、congrArg；目標用 Eq.mpr（id 包住），假設用 Eq.mp
partial def qTacRwCmd (s : QS) (g : QG) (rest : List QG) (a : TL) (rf : Bool) : QTR :=
  (let inner := (match qTSplitAt (restOf a) "]" 0 TL.nil with | (x, _) => x);
   let after := (match qTSplitAt (restOf a) "]" 0 TL.nil with | (_, r) => r);
   let loc := if qTok after "at" then idText (tokOf (restOf after)) else "";
   let rules := qRwRules inner [];
   let o := rules.foldl (fun acc rl => (match acc.tgs with
     | g1 :: r1 => if strEq acc.tst.err "" then (match rl with | (sy, x) => qTacRw1 acc.tst g1 r1 sy x loc) else acc
     | [] => acc)) (QTR.mk s (g :: rest));
   if !(strEq o.tst.err "") || !rf then o
   else (match o.tgs with
     | g1 :: r1 => (let t := qTacRflRed o.tst g1 r1; if strEq t.tst.err "" then t else o)
     | [] => o))

-- with_reducible rfl 的近似：兩邊相同，或沒有區域變數且 defeq（數字運算）
partial def qTacRflRed (s : QS) (g : QG) (rest : List QG) : QTR :=
  (let t := qeIM s g.gty;
   match qeHead t with
   | QE.cn n _ =>
     (let ags := qeArgs t;
      if (strEq n "Eq" && ags.length == 3) || (strEq n "Iff" && ags.length == 2) || (strEq n "HEq" && ags.length == 4) then
        (let a := qNthE ags (if strEq n "Eq" then 1 else if strEq n "Iff" then 0 else 1);
         let b := qNthE ags (if strEq n "Eq" then 2 else if strEq n "Iff" then 1 else 3);
         if qRedEq s a b then qTacRfl s g rest
         else QTR.mk (qErr s "rfl") (g :: rest))
      else QTR.mk (qErr s "rfl") (g :: rest))
   | _ => QTR.mk (qErr s "rfl") (g :: rest))

partial def qCtxFind (ds : List QD) (n : String) : Option QD :=
  match ds with
  | [] => none
  | d :: r => if strEq d.dn n then some d else qCtxFind r n

partial def qTacRw1 (s : QS) (g : QG) (rest : List QG) (sym : Bool) (x : QX) (loc : String) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   let r := qElab s1 x none;
   let s2 := qSynthLoop r.es;
   let ht := qeIM s2 r.et;
   let m := qTacMvs s2 ht (qPiArity s2 ht 0) [];
   let eqT0 := qeIM m.tms m.tty;
   let eqT := (match qeHead eqT0 with
     | QE.cn _ _ => eqT0
     | _ => qWhnf m.tms eqT0);
   match qeHead eqT with
   | QE.cn en ls =>
     (let ags := qeArgs eqT;
      if !(strEq en "Eq") || ags.length != 3 then QTR.mk (qErr s ("rw：不是等式 " ++ qeDbg eqT)) (g :: rest)
      else
        (let al := qNthE ags 0;
         let l0 := qNthE ags 1;
         let r0 := qNthE ags 2;
         let h0 := qeMkApp (qeIM m.tms r.ee) (m.tmv.map (fun q => (match q with | (i, _) => QE.mv i)));
         let heq := if sym then qeMkApp (QE.cn "Eq.symm" ls) [al, l0, r0, h0] else h0;
         let lhs := qeIM m.tms (if sym then r0 else l0);
         let rhs := if sym then l0 else r0;
         let hd := if strEq loc "" then none else qCtxFind g.gctx loc;
         let tgt := qeIM m.tms (match hd with
           | some d => d.dty
           | none => g.gty);
         let ka := (match lhs with
           | QE.fv i => QKA.mk m.tms (qeAbst tgt i 0) (qeHasFv tgt i)
           | _ => qKAbst m.tms tgt lhs 0);
         if !ka.kaf then QTR.mk (qErr s ("rw：在 " ++ qeDbg tgt ++ " 裡找不到 " ++ qeDbg lhs)) (g :: rest)
         else
           (let s3 := ka.kas;
            let eAbst := qeIM s3 ka.kae;
            let lhs2 := qeIM s3 lhs;
            let rhs2 := qeIM s3 rhs;
            let al2 := qeIM s3 al;
            let eNew := qeInst eAbst 0 rhs2;
            let motive := QE.lam "_a" 0 al2 eAbst;
            let u := (match qlsL ls with
              | l :: _ => l
              | [] => QL.zero);
            let prp := QE.sort QL.zero;
            let cg := qeMkApp (QE.cn "congrArg" (qlsOf [u, QL.succ QL.zero])) [al2, prp, lhs2, rhs2, motive, qeIM s3 heq];
            let extra := (m.tmv.filter (fun q => (match q with
              | (i, bi) => bi != 3 && (match qAsgLook s3.asg i with
                | some _ => false
                | none => true)))).map (fun q => (match q with | (i, _) => QG.mk i g.gctx (qeIM s3 (qMvType s3 i))));
            match hd with
            | none =>
              (let gid := s3.nx;
               let s4 := qNewMv s3 eNew;
               let pf := qeMkApp (QE.cn "Eq.mpr" (qlsOf [QL.zero])) [tgt, eNew,
                 qeMkApp (QE.cn "id" (qlsOf [QL.zero])) [qeMkApp (QE.cn "Eq" (qlsOf [QL.succ QL.zero])) [prp, tgt, eNew], cg], QE.mv gid];
               QTR.mk { (qGAsg s4 g.gm pf) with ctx := s.ctx } (QG.mk gid g.gctx eNew :: extra ++ rest))
            | some d =>
              (let pf := qeMkApp (QE.cn "Eq.mp" (qlsOf [QL.zero])) [tgt, eNew, cg, QE.fv d.did];
               let cx := g.gctx.filter (fun e => e.did != d.did);
               let s4 := qAddLocal { s3 with ctx := cx } d.dn d.dbi eNew;
               let nd := (match s4.ctx with
                 | y :: _ => y
                 | [] => d);
               let gid := s4.nx;
               let s5 := qNewMv s4 g.gty;
               QTR.mk { s5 with ctx := s.ctx, tdly := QDly.mk g.gm gid nd 1 pf :: s5.tdly } (QG.mk gid s4.ctx g.gty :: extra ++ rest)))))
   | _ => QTR.mk (qErr s ("rw：不是等式 " ++ qeDbg eqT)) (g :: rest))

-- Nat 的位移：k + 3、Nat.succ (Nat.succ k) → (k, 3, false)；數字 5 → (5, 5, true)
partial def qOffN (s : QS) (e : QE) : (QE × Nat × Bool) :=
  match qNatV s e with
  | some v => (e, v, true)
  | none => (match qNatOff s e with
    | some o => (match qOffN s o.ob with
      | (b, k, l) => (b, k + o.ok, l))
    | none => (match e with
      | QE.cn n _ => if strEq n "Nat.zero" then (e, 0, true) else (e, 0, false)
      | _ => (e, 0, false)))

-- with_reducible 的 defeq 近似：語法相同、Nat 位移相同、同一個常數頭逐一比較引數、或沒有區域變數時一般 defeq
partial def qRedEq (s : QS) (a : QE) (b : QE) : Bool :=
  qeEqS a b ||
  (match qOffN s a, qOffN s b with
   | (ba, ka, la), (bb, kb, lb) => (ka > 0 || kb > 0 || la || lb) && ka == kb && la == lb && (la || qRedEq s ba bb)) ||
  (match qeHead a, qeHead b with
   | QE.cn n _, QE.cn m _ =>
     (let xs := qeArgs a; let ys := qeArgs b;
      strEq n m && xs.length == ys.length && xs.length > 0 && (xs.zip ys).all (fun q => (match q with | (x, y) => qRedEq s x y)))
   | _, _ => false) ||
  (qNatArith s a && qNatArith s b && (qDefEq s a b).ok)

-- 只有 Nat 字面量的算術（Lean 的 Nat.reduceBinNatOp 不看透明度）
partial def qNatArith (s : QS) (e : QE) : Bool :=
  match qNatV s e with
  | some _ => true
  | none => (match qeHead e with
    | QE.cn n _ =>
      (let ags := qeArgs e;
       if (strEq n "HAdd.hAdd" || strEq n "HSub.hSub" || strEq n "HMul.hMul" || strEq n "HDiv.hDiv" || strEq n "HMod.hMod" || strEq n "HPow.hPow") && ags.length == 6 then
         (match qWhnfCore s (qNthE ags 0) with
          | QE.cn tn _ => strEq tn "Nat" && qNatArith s (qNthE ags 4) && qNatArith s (qNthE ags 5)
          | _ => false)
       else if (strEq n "Nat.add" || strEq n "Nat.sub" || strEq n "Nat.mul") && ags.length == 2 then qNatArith s (qNthE ags 0) && qNatArith s (qNthE ags 1)
       else if strEq n "Nat.succ" && ags.length == 1 then qNatArith s (qNthE ags 0)
       else strEq n "Nat.zero" && ags.length == 0)
    | _ => false)

-- have h : t := e：證明是 have h : t := e; ?新目標（不相依的 let）
partial def qTacHave (s : QS) (g : QG) (rest : List QG) (a : TL) : QTR :=
  (let nm0 := (match tokOf a with
     | Tok.id n => if qTok (restOf a) ":" || qTok (restOf a) ":=" then n else ""
     | _ => "");
   let nm := if strEq nm0 "" then "this" else nm0;
   let a1 := if strEq nm0 "" then a else restOf a;
   let ty := if qTok a1 ":" then qpTerm (restOf a1) else QP.mk QX.hole a1;
   if !(qTok ty.pr ":=") then QTR.mk (qErr s "have 需要 :=") (g :: rest)
   else
     (let vx := (qpTerm (restOf ty.pr)).px;
      let s1 := { s with ctx := g.gctx };
      let tr := (match ty.px with
        | QX.hole => QER.mk (QE.sort QL.zero) (QE.sort QL.zero) s1
        | x => qElabType s1 x);
      let r := (match ty.px with
        | QX.hole => qElab tr.es vx none
        | _ => qElab tr.es vx (some tr.ee));
      let s2 := qSynthFinal r.es;
      let t := qeIM s2 (match ty.px with
        | QX.hole => r.et
        | _ => tr.ee);
      let v := qeIM s2 r.ee;
      let s3 := qAddLocal s2 nm 0 t;
      let d := (match s3.ctx with
        | x :: _ => x
        | [] => QD.mk 0 nm 0 t);
      let gid := s3.nx;
      let s4 := qNewMv s3 g.gty;
      QTR.mk { s4 with ctx := s.ctx, tdly := QDly.mk g.gm gid d 2 v :: s4.tdly } (QG.mk gid s3.ctx g.gty :: rest)))

-- show t：目標換成 defeq 的 t
partial def qTacShow (s : QS) (g : QG) (rest : List QG) (x : QX) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   let tr := qElabType s1 x;
   let b := qDefEq (qSynthFinal tr.es) (qeIM tr.es tr.ee) (qeIM tr.es g.gty);
   if !b.ok then QTR.mk (qErr s ("show：型別不符 " ++ qeDbg (qeIM b.st tr.ee))) (g :: rest)
   else
     (let t := qeIM b.st tr.ee;
      let gid := b.st.nx;
      let s2 := qNewMv b.st t;
      QTR.mk { (qGAsg s2 g.gm (QE.mv gid)) with ctx := s.ctx } (QG.mk gid g.gctx t :: rest)))

-- exfalso：False.elim G ?h
partial def qTacExfalso (s : QS) (g : QG) (rest : List QG) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   let gt := qeIM s1 g.gty;
   let l := qSortOf s1 (qInfer s1 gt);
   let gid := s1.nx;
   let s2 := qNewMv s1 (QE.cn "False" QLs.nil);
   QTR.mk { (qGAsg s2 g.gm (qeMkApp (QE.cn "False.elim" (qlsOf [l])) [gt, QE.mv gid])) with ctx := s.ctx } (QG.mk gid g.gctx (QE.cn "False" QLs.nil) :: rest))

-- v3.15：simp（照 Lean.Meta.Simp：DiscrTree 候選順序、pre／post 改寫、simpAppUsingCongr 的 congrArg／congrFun'／congr、Eq.trans、of_eq_true）
partial def qsWC (s : QS) (e : QE) : QE :=
  (let c := qWhnfCore s e;
   match qProjRed s c with
   | some d => qsWC s d
   | none => (match qIotaRed s c with
     | some d => if qeEqS d c then c else qsWC s d
     | none => c))

partial def qsBadKey (h : QE) : Bool :=
  match h with
  | QE.lit _ => false
  | QE.lstr _ => false
  | QE.cn _ _ => false
  | QE.fv _ => false
  | QE.proj _ _ _ => false
  | QE.pi _ _ _ _ => false
  | _ => true

partial def qsRedDT (s : QS) (e : QE) (root : Bool) : QE :=
  (let c := qsWC s e;
   match qUnfold s c with
   | some d0 =>
     (let d := qeBetaHead d0;
      if root && qsBadKey (qeHead d) then c else qsRedDT s d root)
   | none => c)

partial def qsNatLit (e : QE) : Option Nat :=
  match e with
  | QE.lit n => some n
  | _ => (match qeHead e with
    | QE.cn n _ =>
      (let ags := qeArgs e;
       if strEq n "Nat.succ" && ags.length == 1 then (match qsNatLit (qNthE ags 0) with
         | some k => some (k + 1)
         | none => none)
       else if strEq n "OfNat.ofNat" && ags.length == 3 then qsNatLit (qNthE ags 1)
       else if strEq n "Nat.zero" && ags.length == 0 then some 0
       else none)
    | _ => none)

partial def qsIsNatTy (s : QS) (t : QE) : Bool :=
  match qWhnf { s with trans := 0 } t with
  | QE.cn n _ => strEq n "Nat"
  | _ => false

partial def qsIsOffset (s : QS) (c : String) (e : QE) : Bool :=
  (let ags := qeArgs e;
   let lastNum := (match ags.reverse with
     | x :: _ => (match qsNatLit x with
       | some _ => true
       | none => false)
     | [] => false);
   if strEq c "Nat.add" && ags.length == 2 then lastNum
   else if strEq c "Add.add" && ags.length == 4 then qsIsNatTy s (qNthE ags 0) && lastNum
   else if strEq c "HAdd.hAdd" && ags.length == 6 then qsIsNatTy s (qNthE ags 1) && lastNum
   else strEq c "Nat.succ" && ags.length == 1)

partial def qsInferL (s : QS) (e : QE) : QE := qeIM s (qInfer s e)

partial def qsLvl (s : QS) (t : QE) : QL := qlIMS s (qSortOf s (qInfer s t))

partial def qsIsType (s : QS) (a : QE) : Bool :=
  match qWhnf s (qInfer s a) with
  | QE.sort _ => true
  | _ => false

partial def qsIsProp (s : QS) (t : QE) : Bool :=
  match qWhnf s (qInfer s t) with
  | QE.sort l => (match qlNorm (qlIMS s l) with
    | QL.zero => true
    | _ => false)
  | _ => false

partial def qsIsProof (s : QS) (e : QE) : Bool :=
  match e with
  | QE.sort _ => false
  | QE.pi _ _ _ _ => false
  | QE.lit _ => false
  | QE.lstr _ => false
  | _ => qsIsProp s (qInfer s e)

-- getFunInfoNArgs：(binder, hasFwdDeps)
partial def qsInfos (s : QS) (t : QE) (n : Nat) : List (Nat × Bool) :=
  if n == 0 then []
  else (match t with
    | QE.pi _ bi _ b => (bi, qeHasBv b 0) :: qsInfos s (qeInst b 0 (QE.fv 999999999)) (n - 1)
    | _ => (match qWhnf s t with
      | QE.pi _ bi _ b => (bi, qeHasBv b 0) :: qsInfos s (qeInst b 0 (QE.fv 999999999)) (n - 1)
      | _ => []))

partial def qsIgn (s : QS) (is : List (Nat × Bool)) (ags : List QE) : List QE :=
  match ags with
  | [] => []
  | a :: r =>
    (let ig := (match is with
       | (bi, _) :: _ => if bi == 3 then true else if bi == 1 || bi == 2 then !(qsIsType s a) else qsIsProof s a
       | [] => qsIsProof s a);
     (if ig then QE.bv 1000000 else a) :: qsIgn s (is.drop 1) r)

-- DiscrTree 的鍵與子項（pat：建立定理的路徑；否則是比對目標）
partial def qsKey (s : QS) (e : QE) (root : Bool) (pat : Bool) : (String × List QE) :=
  match e with
  | QE.bv k => if k == 1000000 then ("*", []) else ("o", [])
  | _ =>
    (let e1 := qsRedDT { s with trans := 1 } e root;
     let nl := if root then none else (match qeHead e1 with
       | QE.cn _ _ => qsNatLit e1
       | _ => none);
     match nl with
     | some n => ("#" ++ toString n, [])
     | none =>
       (let h := qeHead e1;
        let ags := qeArgs e1;
        let n := ags.length;
        match h with
        | QE.lit k => ("#" ++ toString k, [])
        | QE.lstr t => ("s" ++ t, [])
        | QE.cn c _ =>
          if pat && !root && qsIsOffset s c e1 then ("*", [])
          else ("c" ++ c ++ "/" ++ toString n, if pat then qsIgn s (qsInfos s (qsInferL s h) n) ags else ags)
        | QE.fv i => ("f" ++ toString i ++ "/" ++ toString n, if pat then qsIgn s (qsInfos s (qsInferL s h) n) ags else ags)
        | QE.mv _ => (if pat then "*" else "o", [])
        | QE.proj st i x => ("p" ++ st ++ "/" ++ toString i ++ "/" ++ toString n, ags ++ [x])
        | QE.pi _ _ t _ => (">", [t])
        | _ => ("o", [])))

partial def qsPath (s : QS) (todo : List QE) (root : Bool) (noIdx : Bool) : List String :=
  match todo with
  | [] => []
  | e :: r =>
    (match qsKey s e root true with
     | (k, ags) => k :: qsPath s ((if noIdx then ags.map (fun _ => QE.bv 1000000) else ags) ++ r) false noIdx)

partial def qsMatchK (s : QS) (ks : List String) (todo : List QE) : Bool :=
  match ks with
  | [] => todo.isEmpty
  | k :: r => (match todo with
    | [] => false
    | t :: tr =>
      if strEq k "*" then qsMatchK s r tr
      else (match qsKey s t false false with
        | (tk, ags) => strEq tk k && qsMatchK s r (ags ++ tr)))

partial def qsLemsK (env : QEnv) (cx : QSX) (k : String) (post : Bool) : List QSL :=
  (if cx.only then [] else qSimGlobal env k post ++ env.usim.reverse.filter (fun l => l.spost == post && (match l.sk with
    | k0 :: _ => strEq k0 k
    | [] => false))) ++ cx.lems.filter (fun l => l.spost == post && (match l.sk with
    | k0 :: _ => strEq k0 k
    | [] => false))

partial def qsCandsAt (s : QS) (cx : QSX) (e : QE) (post : Bool) (k : Nat) : List (QSL × Nat) :=
  (let st := (qsLemsK s.env cx "*" post).map (fun l => (l, k));
   match qsKey s e true false with
   | (rk, ags) =>
     if strEq rk "*" then st
     else st ++ ((qsLemsK s.env cx rk post).filter (fun l => qsMatchK s (l.sk.drop 1) ags)).foldl (fun acc l => qSimInsK (l, k) acc) [])

partial def qsDropN (e : QE) (k : Nat) : QE :=
  if k == 0 then e else (match e with
    | QE.app f _ => qsDropN f (k - 1)
    | _ => e)

partial def qsCands (s : QS) (cx : QSX) (e : QE) (post : Bool) : List (QSL × Nat) :=
  (let n := (qeArgs e).length;
   let pre := (match qsKey s e true false with
     | (rk, _) => n > 0 && (startsWith rk "c" || startsWith rk "f" || startsWith rk "p"));
   let ks := if pre then List.range (n + 1) else [0];
   let all := ks.foldl (fun acc k => acc ++ qsCandsAt s cx (qsDropN e k) post k) [];
   all.foldl (fun acc x => qSimInsP x acc) [])

partial def qsIsRefl (h : QE) : Bool :=
  match qeHead h with
  | QE.cn n _ => strEq n "Eq.refl"
  | _ => false

partial def qsEqTrans (s : QS) (h1 : QE) (h2 : QE) : QE :=
  (if qsIsRefl h1 then h2 else if qsIsRefl h2 then h1
   else
     (let t1 := qsInferL s h1;
      let t2 := qsInferL s h2;
      let a1 := qeArgs t1;
      let a2 := qeArgs t2;
      let al := qNthE a1 0;
      qeMkApp (QE.cn "Eq.trans" (qlsOf [qsLvl s al])) [al, qNthE a1 1, qNthE a1 2, qNthE a2 2, h1, h2]))

partial def qsTrans (_s : QS) (p1 : Option QE) (r : QSR) : QSR :=
  match p1 with
  | none => r
  | some h1 => (match r.rp with
    | none => { r with rp := some h1 }
    | some h2 => { r with rp := some (qsEqTrans r.rs h1 h2) })

partial def qsGetProof (r : QSR) : QE :=
  match r.rp with
  | some p => p
  | none =>
    (let t := qsInferL r.rs r.re;
     qeMkApp (QE.cn "Eq.refl" (qlsOf [qsLvl r.rs t])) [t, r.re])

partial def qsOfEqTrue (s : QS) (h : QE) : QE :=
  (let ags := qeArgs h;
   match qeHead h with
   | QE.cn n _ =>
     if strEq n "eq_true" && ags.length == 2 then qNthE ags 1
     else qeMkApp (QE.cn "of_eq_true" QLs.nil) [qNthE (qeArgs (qsInferL s h)) 1, h]
   | _ => qeMkApp (QE.cn "of_eq_true" QLs.nil) [qNthE (qeArgs (qsInferL s h)) 1, h])

-- Meta.mkCongrFun（多出來的引數）
partial def qsCongrFunM (s : QS) (h : QE) (a : QE) : QE :=
  (let t := qsInferL s h;
   let ta := qeArgs t;
   match qWhnf s (qNthE ta 0) with
   | QE.pi x _ al b =>
     (let be := QE.lam x 0 al b;
      qeMkApp (QE.cn "congrFun" (qlsOf [qsLvl s al, qsLvl s (qeInstB b 0 a)])) [al, be, qNthE ta 1, qNthE ta 2, h, a])
   | _ => h)

partial def qsExtra (r : QSR) (xs : List QE) : QSR :=
  match xs with
  | [] => r
  | a :: q => qsExtra (QSR.mk r.rs (QE.app r.re a) (match r.rp with
    | none => none
    | some p => some (qsCongrFunM r.rs p a))) q

partial def qsPrefix (s : QS) (n : String) (e : QE) : QE :=
  match e with
  | QE.app _ a =>
    (let al := qsInferL s a;
     let be := qsInferL s e;
     qeMkApp (QE.cn n (qlsOf [qsLvl s al, qsLvl s be])) [al, be])
  | _ => e

partial def qsCongr2 (e : QE) (r1 : QSR) (r2 : QSR) : QSR :=
  (let s2 := r2.rs;
   let e2 := QE.app r1.re r2.re;
   match e with
   | QE.app f a =>
     (match r1.rp, r2.rp with
      | none, none => QSR.mk s2 e2 none
      | some hf, none => QSR.mk s2 e2 (some (qeMkApp (qsPrefix s2 "congrFun'" e) [f, r1.re, hf, r2.re]))
      | none, some ha => QSR.mk s2 e2 (some (qeMkApp (qsPrefix s2 "congrArg" e) [a, r2.re, r1.re, ha]))
      | some hf, some ha => QSR.mk s2 e2 (some (qeMkApp (qsPrefix s2 "congr" e) [f, r1.re, a, r2.re, hf, ha])))
   | _ => QSR.mk s2 e2 none)

partial def qsCongrFun1 (e : QE) (r : QSR) (a : QE) : QSR :=
  (let e2 := QE.app r.re a;
   match r.rp with
   | none => QSR.mk r.rs e2 none
   | some hf =>
     (let s1 := r.rs;
      let al := qsInferL s1 a;
      let f := (match e with
        | QE.app g _ => g
        | _ => e);
      match qWhnf s1 (qsInferL s1 f) with
      | QE.pi x _ _ bx => QSR.mk s1 e2 (some (qeMkApp (QE.cn "congrFun" (qlsOf [qsLvl s1 al, qsLvl s1 (qsInferL s1 e)])) [al, QE.lam x 0 al bx, f, r.re, hf, a]))
      | _ => QSR.mk s1 e2 none))

partial def qsIsArrow (s : QS) (g : QE) : Bool :=
  match qWhnf s (qsInferL s g) with
  | QE.pi _ _ _ b => !(qeHasBv b 0)
  | _ => false

partial def qsIsOfNatLit (e : QE) : Bool :=
  match qeHead e with
  | QE.cn n _ => strEq n "OfNat.ofNat" && (qeArgs e).length == 3 && (match qNthE (qeArgs e) 1 with
    | QE.lit _ => true
    | _ => false)
  | _ => false

partial def qsReduceStep (s : QS) (e : QE) : QE :=
  match qeHead e with
  | QE.lam _ _ _ _ => (match e with
    | QE.app _ _ => qeBetaHead e
    | _ => e)
  | _ => (match e with
    | QE.lete _ _ v b => qeInst b 0 v
    | QE.lit n => qeMkApp (QE.cn "OfNat.ofNat" (qlsOf [QL.zero])) [QE.cn "Nat" QLs.nil, QE.lit n, QE.app (QE.cn "instOfNatNat" QLs.nil) (QE.lit n)]
    | QE.proj _ _ _ => (match qProjRed { s with trans := 1 } e with
      | some d => d
      | none => e)
    | _ => e)

-- toUnfold：simp [f] 的 f（引數個數不少於值的 lambda 個數時才展開）
partial def qsUnfoldStep (s : QS) (cx : QSX) (e : QE) : QE :=
  match qeHead e with
  | QE.cn n ls =>
    if cx.lems.any (fun l => l.sk.isEmpty && strEq l.sn n) then
      (let c := qFind s.env n;
       let v := qCValue c;
       if qsLamN v > (qeArgs e).length then e
       else qeBetaHead (qeMkApp (qeInstL v (qCLps c) (qlsL ls)) (qeArgs e)))
    else e
  | _ => e

partial def qsSimp (s : QS) (cx : QSX) (e0 : QE) (d : Nat) : QSR :=
  (let e := qeIM s e0;
   if d > 400 || qsIsProof s e then QSR.mk s e none else qsLoop s cx e (d + 1))

partial def qsLoop (s : QS) (cx : QSX) (e : QE) (d : Nat) : QSR :=
  match (match qsRewrite s cx e false with
    | some r => some r
    | none => qsPreSimproc s cx e d) with
  | some r => qsTrans r.rs r.rp (qsSimp r.rs cx r.re (d + 1))
  | none =>
    (let e2 := qsUnfoldStep s cx (qsReduceStep s e);
     if !(qeEqS e2 e) then qsSimp s cx e2 (d + 1)
     else
       (let r1 := qsStep s cx e d;
        match qsRewrite r1.rs cx r1.re true with
        | some r =>
          (let r2 := qsTrans r.rs r1.rp r;
           if qeEqS e r2.re then r2 else qsTrans r2.rs r2.rp (qsSimp r2.rs cx r2.re (d + 1)))
        | none => (match qsSimproc r1.rs r1.re with
          | some r => qsTrans r.rs r1.rp r
          | none => if qeEqS e r1.re then r1 else qsTrans r1.rs r1.rp (qsSimp r1.rs cx r1.re (d + 1)))))

-- r.getProof：沒有證明時用 Eq.refl
partial def qsGetPf (s : QS) (r : QSR) : QE :=
  match r.rp with
  | some p => p
  | none => qeMkApp (QE.cn "Eq.refl" (qlsOf [QL.succ (qsLvl s r.re)])) [qsInferL s r.re, r.re]

partial def qsIsC (e : QE) (n : String) : Bool :=
  match e with
  | QE.cn m _ => strEq m n
  | _ => false

-- 前置 simproc：reduceIte、reduceDIte（條件化簡成 True / False）
partial def qsPreSimproc (s : QS) (cx : QSX) (e : QE) (d : Nat) : Option QSR :=
  (let ags := qeArgs e;
   match qeHead e with
   | QE.cn hn ls =>
     if ags.length == 5 && (strEq hn "ite" || strEq hn "dite") then
       (let c := qNthE ags 1;
        let r := qsSimp s cx c d;
        let isT := qsIsC r.re "True";
        let isF := qsIsC r.re "False";
        if !isT && !isF then none
        else
          (let pr := qsGetPf r.rs r;
           let base := [qNthE ags 0, c, qNthE ags 2, qNthE ags 3, qNthE ags 4, pr];
           if strEq hn "ite" then
             some (QSR.mk r.rs (if isT then qNthE ags 3 else qNthE ags 4)
               (some (qeMkApp (QE.cn (if isT then "ite_eq_left_of_eq_true" else "ite_eq_right_of_eq_false") ls) base)))
           else
             (let h := qeMkApp (QE.cn (if isT then "of_eq_true" else "of_eq_false") QLs.nil) [c, pr];
              some (QSR.mk r.rs (qeBetaHead (QE.app (if isT then qNthE ags 3 else qNthE ags 4) h))
                (some (qeMkApp (QE.cn (if isT then "dite_eq_left_of_eq_true" else "dite_eq_right_of_eq_false") ls) base))))))
     else none
   | _ => none)

-- isPerm：兩邊只差在 metavariable 的位置（mvar 對 mvar 都算相同）
partial def qsIsPerm (a : QE) (b : QE) : Bool :=
  match a, b with
  | QE.app f x, QE.app g y => qsIsPerm f g && qsIsPerm x y
  | QE.mv _, QE.mv _ => true
  | QE.pi _ _ d x, QE.pi _ _ d2 y => qsIsPerm d d2 && qsIsPerm x y
  | QE.lam _ _ d x, QE.lam _ _ d2 y => qsIsPerm d d2 && qsIsPerm x y
  | QE.lete _ t v x, QE.lete _ t2 v2 y => qsIsPerm t t2 && qsIsPerm v v2 && qsIsPerm x y
  | QE.proj _ i x, QE.proj _ j y => i == j && qsIsPerm x y
  | _, _ => qeEqS a b

-- acLt（Lean.Meta.ACLt，.reduceSimpleOnly）：LPO 式的項序，忽略 instance 引數
partial def qsCW (e : QE) : Nat :=
  match e with
  | QE.bv _ => 0
  | QE.fv _ => 1
  | QE.mv _ => 2
  | QE.sort _ => 3
  | QE.cn _ _ => 4
  | QE.lit _ => 5
  | QE.lstr _ => 5
  | QE.proj _ _ _ => 7
  | QE.app _ _ => 8
  | QE.lam _ _ _ _ => 9
  | QE.pi _ _ _ _ => 10
  | QE.lete _ _ _ _ => 11

partial def qsLoose (e : QE) (k : Nat) : Bool :=
  match e with
  | QE.bv i => i >= k
  | QE.app f a => qsLoose f k || qsLoose a k
  | QE.lam _ _ t b => qsLoose t k || qsLoose b (k + 1)
  | QE.pi _ _ t b => qsLoose t k || qsLoose b (k + 1)
  | QE.lete _ t v b => qsLoose t k || qsLoose v k || qsLoose b (k + 1)
  | QE.proj _ _ x => qsLoose x k
  | _ => false

-- 區域變數在 context 裡的位置（ctx 是新的在前；跟 Lean 的 LocalDecl.index 同序）
partial def qsFvPos (ctx : List QD) (i : Nat) : Nat :=
  match ctx with
  | [] => 1000000000 + i
  | d :: r => if d.did == i then r.length else qsFvPos r i

partial def qsNameLtL (a : List String) (b : List String) : Bool :=
  match a, b with
  | x :: r, y :: q => if strEq x y then qsNameLtL r q else qStrLt x y
  | _, _ => false

-- Name.lt：元件數少的在前，同長度從根比
partial def qsNameLt (a : String) (b : String) : Bool :=
  (let pa := a.splitOn ".";
   let pb := b.splitOn ".";
   if pa.length != pb.length then pa.length < pb.length else qsNameLtL pa pb)

partial def qsAcLt (s : QS) (a : QE) (b : QE) : Bool :=
  if qeEqS a b then false
  else qsLpo s (if qsLoose a 0 then a else qsAcRed { s with trans := 1 } a) (if qsLoose b 0 then b else qsAcRed { s with trans := 1 } b)

-- DiscrTree.reduce（reducible、不做 iota 和 proj）
partial def qsAcRed (s : QS) (e : QE) : QE :=
  (let c := (match e with
     | QE.lete _ _ v b => qeInst b 0 v
     | _ => qeBetaHead e);
   if !(qeEqS c e) then qsAcRed s c
   else (match qUnfold s c with
     | some d => qsAcRed s d
     | none => c))

partial def qsAcInfos (s : QS) (f : QE) (n : Nat) : List Nat :=
  if qsLoose f 0 then [] else (qsInfos s (qsInferL s f) n).map (fun p => (match p with
    | (bi, _) => bi))

partial def qsAllLtArgs (s : QS) (is : List Nat) (ags : List QE) (b : QE) : Bool :=
  match ags with
  | [] => true
  | x :: r => (match is with
    | bi :: q => (bi == 3 || qsAcLt s x b) && qsAllLtArgs s q r b
    | [] => qsAcLt s x b && qsAllLtArgs s [] r b)

partial def qsAllChLt (s : QS) (a : QE) (b : QE) : Bool :=
  match a with
  | QE.proj _ _ x => qsAcLt s x b
  | QE.app _ _ => qsAllLtArgs s (qsAcInfos s (qeHead a) (qeArgs a).length) (qeArgs a) b
  | QE.lam _ _ d x => qsAcLt s d b && qsAcLt s x b
  | QE.pi _ _ d x => qsAcLt s d b && qsAcLt s x b
  | QE.lete _ _ v x => qsAcLt s v b && qsAcLt s x b
  | _ => true

partial def qsLpo (s : QS) (a : QE) (b : QE) : Bool :=
  if !(qsAllChLt s b a) then true
  else if qsCW a > qsCW b then false
  else if !(qsAllChLt s a b) then false
  else if qsCW a < qsCW b then true
  else qsLexSame s a b

partial def qsLtPair (s : QS) (a1 : QE) (a2 : QE) (b1 : QE) (b2 : QE) : Bool :=
  if qsAcLt s a1 b1 then true else if qsAcLt s b1 a1 then false else qsAcLt s a2 b2

partial def qsLtArgs (s : QS) (is : List Nat) (xs : List QE) (ys : List QE) : Bool :=
  match xs, ys with
  | x :: r, y :: q =>
    (let (bi, is2) := (match is with
       | i :: t => (i, t)
       | [] => (0, []));
     if bi == 3 then qsLtArgs s is2 r q
     else if qsAcLt s x y then true
     else if qsAcLt s y x then false
     else qsLtArgs s is2 r q)
  | _, _ => false

partial def qsLexSame (s : QS) (a : QE) (b : QE) : Bool :=
  match a, b with
  | QE.bv i, QE.bv j => i < j
  | QE.fv i, QE.fv j => qsFvPos s.ctx i < qsFvPos s.ctx j
  | QE.mv i, QE.mv j => i < j
  | QE.cn x _, QE.cn y _ => qsNameLt x y
  | QE.lit x, QE.lit y => x < y
  | QE.lit _, QE.lstr _ => true
  | QE.lstr x, QE.lstr y => qStrLt x y
  | QE.proj _ i x, QE.proj _ j y => if i != j then i < j else qsAcLt s x y
  | QE.app _ _, QE.app _ _ =>
    (let fa := qeHead a;
     let fb := qeHead b;
     if qsAcLt s fa fb then true
     else if qsAcLt s fb fa then false
     else
       (let xs := qeArgs a;
        let ys := qeArgs b;
        if xs.length < ys.length then true
        else if xs.length > ys.length then false
        else qsLtArgs s (qsAcInfos s fa xs.length) xs ys))
  | QE.lam _ _ d x, QE.lam _ _ d2 y => qsLtPair s d x d2 y
  | QE.pi _ _ d x, QE.pi _ _ d2 y => qsLtPair s d x d2 y
  | QE.lete _ _ v x, QE.lete _ _ v2 y => qsLtPair s v x v2 y
  | _, _ => false

-- Nat 的值：原始字面值或 OfNat.ofNat Nat (lit n) _
partial def qsNatV (s : QS) (e : QE) : Option Nat :=
  match e with
  | QE.lit n => some n
  | _ => (match qeHead e with
    | QE.cn hn _ =>
      if strEq hn "OfNat.ofNat" && (qeArgs e).length == 3 then
        (match qNthE (qeArgs e) 1 with
         | QE.lit n => (match qeHead (qWhnf s (qNthE (qeArgs e) 0)) with
           | QE.cn tn _ => if strEq tn "Nat" then some n else none
           | _ => none)
         | _ => none)
      else none
    | _ => none)

partial def qsMkNat (n : Nat) : QE :=
  qeMkApp (QE.cn "OfNat.ofNat" (qlsOf [QL.zero])) [QE.cn "Nat" QLs.nil, QE.lit n, QE.app (QE.cn "instOfNatNat" QLs.nil) (QE.lit n)]

partial def qsIsNatC (e : QE) : Bool :=
  match e with
  | QE.cn n _ => strEq n "Nat"
  | _ => false

partial def qsNatPow (a : Nat) (b : Nat) : Nat := if b == 0 then 1 else a * qsNatPow a (b - 1)

-- Nat 二元運算的 dsimproc（.done，沒有證明）
partial def qsNatBin (op : String) (a : Nat) (b : Nat) : Option Nat :=
  if strEq op "HAdd.hAdd" then some (a + b)
  else if strEq op "HMul.hMul" then some (a * b)
  else if strEq op "HSub.hSub" then some (a - b)
  else if strEq op "HDiv.hDiv" then some (a / b)
  else if strEq op "HMod.hMod" then some (a % b)
  else if strEq op "HPow.hPow" then (if b <= 256 then some (qsNatPow a b) else none)
  else none

-- Decidable p 的實例
partial def qsDecInst (s : QS) (p : QE) : Option (QS × QE) :=
  (let i := s.nx;
   let s2 := qNewMv s (QE.app (QE.cn "Decidable" QLs.nil) p);
   let s3 := qSynthFinal { s2 with pend := s2.pend ++ [i] };
   match qAsgLook s3.asg i with
   | none => none
   | some _ => some (s3, qeIM s3 (QE.mv i)))

-- evalPropStep：True / False，證明用 eq_true_of_decide / eq_false_of_decide
partial def qsPropStep (s : QS) (p : QE) (b : Bool) : Option QSR :=
  match qsDecInst s p with
  | none => none
  | some (s1, inst) =>
    (let bt := QE.cn (if b then "Bool.true" else "Bool.false") QLs.nil;
     let rf := qeMkApp (QE.cn "Eq.refl" (qlsOf [QL.succ QL.zero])) [QE.cn "Bool" QLs.nil, bt];
     some (QSR.mk s1 (QE.cn (if b then "True" else "False") QLs.nil)
       (some (qeMkApp (QE.cn (if b then "eq_true_of_decide" else "eq_false_of_decide") QLs.nil) [p, inst, rf]))))

-- 內建 simproc（Nat）：reduceAdd/Mul/Sub/Div/Mod/Pow/Succ、reduceLT/GT/LeDiff/EqDiff、reduceBEq/BNe
partial def qsSimproc (s : QS) (e : QE) : Option QSR :=
  (let ags := qeArgs e;
   match qeHead e with
   | QE.cn hn _ =>
     if ags.length == 6 && qsIsNatC (qWhnf s (qNthE ags 0)) then
       (match qsNatV s (qNthE ags 4), qsNatV s (qNthE ags 5) with
        | some a, some b => (match qsNatBin hn a b with
          | some r => some (QSR.mk s (qsMkNat r) none)
          | none => none)
        | _, _ => none)
     else if ags.length == 1 && strEq hn "Nat.succ" then
       (match qsNatV s (qNthE ags 0) with
        | some a => some (QSR.mk s (qsMkNat (a + 1)) none)
        | none => none)
     else if ags.length == 4 && qsIsNatC (qWhnf s (qNthE ags 0)) then
       (match qsNatV s (qNthE ags 2), qsNatV s (qNthE ags 3) with
        | some a, some b =>
          if strEq hn "LT.lt" then qsPropStep s e (a < b)
          else if strEq hn "GT.gt" then qsPropStep s e (a > b)
          else if strEq hn "LE.le" then qsPropStep s e (a <= b)
          else if strEq hn "BEq.beq" then some (QSR.mk s (QE.cn (if a == b then "Bool.true" else "Bool.false") QLs.nil) none)
          else if strEq hn "bne" then some (QSR.mk s (QE.cn (if a == b then "Bool.false" else "Bool.true") QLs.nil) none)
          else none
        | _, _ => none)
     else if ags.length == 3 && strEq hn "Eq" && qsIsNatC (qWhnf s (qNthE ags 0)) then
       (match qsNatV s (qNthE ags 1), qsNatV s (qNthE ags 2) with
        | some a, some b => qsPropStep s e (a == b)
        | _, _ => none)
     else none
   | _ => none)

partial def qsStep (s : QS) (cx : QSX) (e : QE) (d : Nat) : QSR :=
  match e with
  | QE.app _ _ =>
    if qsIsOfNatLit e then QSR.mk s e none
    else
      (let f := qeHead e;
       let n := (qeArgs e).length;
       qsVisit s cx f (qsInfos s (qsInferL s f) n) e n d)
  | _ => QSR.mk s e none

partial def qsVisit (s : QS) (cx : QSX) (f : QE) (is : List (Nat × Bool)) (e : QE) (i : Nat) (d : Nat) : QSR :=
  if i == 0 then qsSimp s cx f d
  else (match e with
    | QE.app g a =>
      (let fr := qsVisit s cx f is g (i - 1) d;
       let s1 := fr.rs;
       match is.drop (i - 1) with
       | (bi, fwd) :: _ =>
         if bi == 3 then qsCongrFun1 e fr a
         else if !fwd then qsCongr2 e fr (qsSimp s1 cx a d)
         else if qsIsArrow s1 g then qsCongr2 e fr (qsSimp s1 cx a d)
         else qsCongrFun1 e fr a
       | [] => if qsIsArrow s1 g then qsCongr2 e fr (qsSimp s1 cx a d) else qsCongrFun1 e fr a)
    | _ => QSR.mk s e none)

partial def qsRewrite (s : QS) (cx : QSX) (e : QE) (post : Bool) : Option QSR :=
  qsTryAll s cx e (qsCands s cx e post)

partial def qsTryAll (s : QS) (cx : QSX) (e : QE) (cs : List (QSL × Nat)) : Option QSR :=
  match cs with
  | [] => none
  | (l, k) :: r => (match qsTry s cx e l k with
    | some x => some x
    | none => qsTryAll s cx e r)

partial def qsTry (s : QS) (cx : QSX) (e : QE) (l : QSL) (k : Nat) : Option QSR :=
  (let ags := qeArgs e;
   let e0 := qsDropN e k;
   let extra := ags.drop (ags.length - k);
   let vt := (if strEq l.sn "" then QER.mk l.sv (qsInferL s l.sv) s
     else
       (let c := qFind s.env l.sn;
        let ls := qFreshLs s (qCLps c) [];
        QER.mk (QE.cn l.sn (qLsOf ls.ee)) (qeInstL (qCType c) (qCLps c) (qlsL (qLsOf ls.ee))) ls.es));
   let m := qTacMvs vt.es vt.et 100000 [];
   let ty := qWhnf m.tms (qeIM m.tms m.tty);
   match qeHead ty with
   | QE.cn en _ =>
     (let tas := qeArgs ty;
      if !(strEq en "Eq") || tas.length != 3 then none
      else
        (let b := qDefEq { m.tms with trans := 1 } (qNthE tas 1) e0;
         if !b.ok then none
         else
           (match qsSynthArgs { b.st with trans := s.trans } cx m.tmv with
            | none => none
            | some s3 =>
              (let pf := qeIM s3 (qeMkApp vt.ee (m.tmv.map (fun q => (match q with | (i, _) => QE.mv i))));
               let rhs := qeIM s3 (qNthE tas 2);
               if (!l.srfl && qeAnyMv pf) || qeAnyMv rhs || qeEqS (qeIM s3 e0) rhs || (l.sperm && !(qsAcLt s3 rhs (qeIM s3 e0))) then none
               else some (qsExtra (QSR.mk { s3 with err := s.err } rhs (if l.srfl then none else some pf)) extra)))))
   | _ => none)

partial def qsSynthArgs (s : QS) (cx : QSX) (xs : List (Nat × Nat)) : Option QS :=
  match xs with
  | [] => some s
  | (i, bi) :: r =>
    (match qAsgLook s.asg i with
     | some _ => qsSynthArgs s cx r
     | none =>
       (let t := qeIM s (qMvType s i);
        if bi == 3 then
          (let s2 := qSynthFinal { s with pend := [i] };
           match qAsgLook s2.asg i with
           | some _ => if strEq s2.err "" then qsSynthArgs { s2 with pend := s.pend } cx r else none
           | none => none)
        else if qsIsProp s t then
          (match qsDischarge s cx t with
           | some p => (match p with
             | (s2, pf) => qsSynthArgs (qGAsg s2 i pf) cx r)
           | none => none)
        else qsSynthArgs s cx r))

partial def qsDischarge (s : QS) (cx : QSX) (t : QE) : Option (QS × QE) :=
  if cx.dd >= 2 then none
  else
    (let r := qsSimp s { cx with dd := cx.dd + 1 } t 0;
     match r.re with
     | QE.cn n _ => if strEq n "True" then some (r.rs, qsOfEqTrue r.rs (qsGetProof r)) else none
     | _ => none)

partial def qsMkHyp (s : QS) (lhs : QE) (pf : QE) : Option QSL := some (QSL.mk (qsPath s [lhs] true true) "" pf 1000 true false false)

-- simp [h]：區域假設 → 定理（Eq；Iff 用 propext；¬p 用 eq_false；其他用 eq_true）；鍵的引數都是 *（noIndexAtArgs）
partial def qsHypLem (s : QS) (d : QD) : Option QSL :=
  (let t0 := qeIM s d.dty;
   let t := qWhnf { s with trans := 1 } t0;
   let hv := QE.fv d.did;
   match t with
   | QE.pi _ _ _ _ => none
   | _ =>
     (let ags := qeArgs t;
      match qeHead t with
      | QE.cn n _ =>
        if strEq n "Eq" && ags.length == 3 then qsMkHyp s (qNthE ags 1) hv
        else if strEq n "Iff" && ags.length == 2 then qsMkHyp s (qNthE ags 0) (qeMkApp (QE.cn "propext" QLs.nil) [qNthE ags 0, qNthE ags 1, hv])
        else if strEq n "Not" && ags.length == 1 then qsMkHyp s (qNthE ags 0) (qeMkApp (QE.cn "eq_false" QLs.nil) [qNthE ags 0, hv])
        else qsMkHyp s t0 (qeMkApp (QE.cn "eq_true" QLs.nil) [t0, hv])
      | _ => qsMkHyp s t0 (qeMkApp (QE.cn "eq_true" QLs.nil) [t0, hv])))

-- simp [c]：全域定理（結論要是 Eq）
partial def qsConstLem (s : QS) (n : String) : Option QSL :=
  (let c := qFind s.env n;
   if !c.qok then none
   else
     (let ls := qFreshLs s (qCLps c) [];
      let m := qTacMvs ls.es (qeInstL (qCType c) (qCLps c) (qlsL (qLsOf ls.ee))) 100000 [];
      let ty := qWhnf { m.tms with trans := 1 } (qeIM m.tms m.tty);
      let ags := qeArgs ty;
      match qeHead ty with
      | QE.cn en _ =>
        if strEq en "Eq" && ags.length == 3 then some (QSL.mk (qsPath m.tms [qNthE ags 1] true false) n (QE.sort QL.zero) 1000 true (qsIsPerm (qeIM m.tms (qNthE ags 1)) (qeIM m.tms (qNthE ags 2))) (qsRflConst s c n))
        else none
      | _ => none))

-- rfl 定理：匯入的看 @[defeq] 標記（Lean.defeqAttr），本檔的看證明本體
partial def qsRflConst (s : QS) (c : QC) (n : String) : Bool :=
  if c.qloc.length > 0 then kIn s.env.dfqs n
  else (ofExt c.qfs "Lean.defeqAttr").any (fun x => strEq (ofName c.qfs x) n)

partial def qsRflVal (v : QE) : Bool :=
  match v with
  | QE.lam _ _ _ b => qsRflVal b
  | _ => (match qeHead v with
    | QE.cn n _ => strEq n "rfl" || strEq n "Eq.refl"
    | _ => false)

partial def qsArgLems (s : QS) (g : QG) (ns : List String) (acc : List QSL) : Option (List QSL) :=
  match ns with
  | [] => some acc.reverse
  | n :: r =>
    (match qCtxFind g.gctx n with
     | some d => (match qsHypLem s d with
       | some l => qsArgLems s g r (l :: acc)
       | none => none)
     | none =>
       (let rn := qResolve s.env n;
        let c := qFind s.env rn;
        if c.qok && qCKind c == 1 then qsArgLems s g r (QSL.mk [] rn (QE.sort QL.zero) 0 false false false :: acc)
        else (match qsConstLem s rn with
          | some l => qsArgLems s g r (l :: acc)
          | none => none)))

partial def qsArgNames (ts : TL) (acc : List String) : List String :=
  match tokOf ts with
  | Tok.id x => qsArgNames (restOf ts) (x :: acc)
  | _ => if qTok ts "," then qsArgNames (restOf ts) acc else acc.reverse

-- simp only 的內建：eq_self、iff_self
partial def qsOnlyBase : List QSL :=
  [QSL.mk ["cEq/3", "*", "*", "*"] "eq_self" (QE.sort QL.zero) 1000 true false false,
   QSL.mk ["cIff/2", "*", "*"] "iff_self" (QE.sort QL.zero) 1000 true false false]

partial def qTacSimp (s : QS) (g : QG) (rest : List QG) (a : TL) : QTR :=
  (let only := qTok a "only";
   let a1 := if only then restOf a else a;
   let br := qTok a1 "[";
   let sp := (if br then qTSplitAt (restOf a1) "]" 0 TL.nil else (TL.nil, a1));
   let names := (match sp with
     | (x, _) => if br then qsArgNames x [] else []);
   let aft := (match sp with
     | (_, y) => y);
   if qTok aft "at" then
     (let locs := qsLocNames (restOf aft) [];
      let wild := locs.any (fun x => strEq x "*");
      let doT := wild || locs.any (fun x => strEq x "⊢");
      let hs := (if wild then (g.gctx.filter (fun d => qsIsProp { s with ctx := g.gctx } (qeIM s d.dty))).reverse
        else (locs.filter (fun x => !(strEq x "*") && !(strEq x "⊢"))).foldl (fun acc x => (match qCtxFind g.gctx x with
          | some d => acc ++ [d]
          | none => acc)) []);
      qsAtHyps s g rest only names hs doT [] [] false)
   else qTacSimpT s g rest only names)

partial def qsLocNames (ts : TL) (acc : List String) : List String :=
  match tokOf ts with
  | Tok.id x => qsLocNames (restOf ts) (acc ++ [x])
  | _ => if qTok ts "*" then qsLocNames (restOf ts) (acc ++ ["*"])
    else if qTok ts "⊢" then qsLocNames (restOf ts) (acc ++ ["⊢"])
    else acc

-- simp [f]（f 是定義）：照 Lean 的 mkSimpEntryOfDeclToUnfold，非遞迴定義產生 f.eq_1（backward_defeq），simp 時用 unfold 展開
partial def qsLamN (v : QE) : Nat :=
  match v with
  | QE.lam _ _ _ b => qsLamN b + 1
  | _ => 0

partial def qsPeelPi (t : QE) (k : Nat) : QE :=
  if k == 0 then t else (match t with
    | QE.pi _ _ _ b => qsPeelPi b (k - 1)
    | _ => t)

partial def qeInstAll (e : QE) (fs : List QE) : QE := fs.foldl (fun acc f => qeInst acc 0 f) e

partial def qsOpenLams (s : QS) (v : QE) (fs : List QE) : QS :=
  match v with
  | QE.lam n bi t b => qsOpenLams (qAddLocal s n bi (qeInstAll t fs)) b (QE.fv s.nx :: fs)
  | _ => s

partial def qsEqBody (v : QE) (eqv : QE) : QE :=
  match v with
  | QE.lam n bi t b => QE.lam n bi t (qsEqBody b eqv)
  | _ => eqv

partial def qsEqTy (v : QE) (eqv : QE) : QE :=
  match v with
  | QE.lam n bi t b => QE.pi n bi t (qsEqTy b eqv)
  | _ => eqv

partial def qsLamBody (v : QE) : QE :=
  match v with
  | QE.lam _ _ _ b => qsLamBody b
  | _ => v

partial def qsBvApp (f : QE) (k : Nat) (i : Nat) : QE :=
  if i >= k then f else qsBvApp (QE.app f (QE.bv (k - 1 - i))) k (i + 1)

partial def qsEnsureEqns (s : QS) (ls : List QSL) : QS :=
  match ls with
  | [] => s
  | l :: r =>
    if !(l.sk.isEmpty) || qIsRed s.env l.sn then qsEnsureEqns s r
    else
      (let en := l.sn ++ ".eq_1";
       if (qFind s.env en).qok then qsEnsureEqns s r
       else
         (let c := qFind s.env l.sn;
          let v := qCValue c;
          let lps := qCLps c;
          let k := qsLamN v;
          let al := qsPeelPi (qCType c) k;
          let so := qsOpenLams s v [];
          let fvs := (List.range k).map (fun i => QE.fv (s.nx + i));
          let u := qsLvl so (qeInstAll al fvs.reverse);
          let lhs := qsBvApp (QE.cn l.sn (qlsOf (lps.map (fun p => QL.param p)))) k 0;
          let ty := qsEqTy v (qeMkApp (QE.cn "Eq" (qlsOf [u])) [al, lhs, qsLamBody v]);
          let val := qsEqBody v (qeMkApp (QE.cn "Eq.refl" (qlsOf [u])) [al, lhs]);
          let e2 := s.env;
          qsEnsureEqns { s with env := { e2 with locs := QLD.mk en 2 lps ty val :: e2.locs, bdfqs := en :: e2.bdfqs } } r))

partial def qsCx (s : QS) (g : QG) (only : Bool) (names : List String) : Option QSX :=
  match qsArgLems { s with ctx := g.gctx } g names [] with
  | none => none
  | some ls => some (QSX.mk ((if only then qsOnlyBase else []) ++ ls) only 0)

-- simp at h₁ h₂ ⊢：逐一化簡假設（simpGoal），最後 assert 新假設、清掉舊的
partial def qsAtHyps (s : QS) (g : QG) (rest : List QG) (only : Bool) (names : List String) (hs : List QD) (doT : Bool)
    (asr : List (String × QE × QE)) (acl : List Nat) (ch : Bool) : QTR :=
  match hs with
  | d :: r =>
    (match qsCx s g only (names.filter (fun n => !(strEq n d.dn))) with
     | none => QTR.mk (qErr s ("simp：不支援的引數 " ++ String.intercalate ", " names)) (g :: rest)
     | some cx =>
       (let s1 := { (qsEnsureEqns { s with ctx := g.gctx } cx.lems) with ctx := g.gctx };
        let t := qeIM s1 d.dty;
        let res := qsSimp s1 cx t 0;
        let s2 := res.rs;
        let isF := qsIsC res.re "False";
        let gty := qeIM s2 g.gty;
        match res.rp with
        | some p =>
          (let v := qeMkApp (QE.cn "Eq.mp" (qlsOf [QL.zero])) [t, res.re, p, QE.fv d.did];
           if isF then QTR.mk { (qGAsg s2 g.gm (qeMkApp (QE.cn "False.elim" (qlsOf [qsLvl s2 gty])) [gty, v])) with ctx := s.ctx } rest
           else qsAtHyps { s2 with ctx := s.ctx } g rest only names r doT (asr ++ [(d.dn, res.re, v)]) (acl ++ [d.did]) true)
        | none =>
          if isF then QTR.mk { (qGAsg s2 g.gm (qeMkApp (QE.cn "False.elim" (qlsOf [qsLvl s2 gty])) [gty, QE.fv d.did])) with ctx := s.ctx } rest
          else if qeEqS res.re t then qsAtHyps { s2 with ctx := s.ctx } g rest only names r doT asr acl ch
          else
            (let g2 := QG.mk g.gm (g.gctx.map (fun x => if x.did == d.did then { x with dty := res.re } else x)) g.gty;
             qsAtHyps { s2 with ctx := s.ctx } g2 rest only names r doT asr acl true)))
  | [] =>
    (let o := (if doT then qTacSimpT s g rest only names else QTR.mk s (g :: rest));
     if !(strEq o.tst.err "") then
       (if ch && (o.tst.err.splitOn "simp 沒有進展").length > 1 then qsAtHyps s g rest only names [] false asr acl ch else o)
     else if doT && o.tgs.length < (g :: rest).length then o
     else if !ch && !doT then QTR.mk (qErr s "simp 沒有進展") (g :: rest)
     else
       (match o.tgs with
        | g1 :: rest1 =>
          if asr.isEmpty then o
          else
            (let s1 := { o.tst with ctx := g1.gctx };
             let t2 := asr.foldr (fun q acc => (match q with
               | (n, ty, _) => QE.pi n 0 ty acc)) (qeIM s1 g1.gty);
             let gid := s1.nx;
             let s2 := qNewMv s1 t2;
             let v := qeMkApp (QE.mv gid) (asr.map (fun q => (match q with
               | (_, _, x) => x)));
             let s3 := { (qGAsg s2 g1.gm v) with ctx := o.tst.ctx };
             let o2 := qTacIntros s3 (QG.mk gid g1.gctx t2) rest1 (asr.map (fun q => (match q with
               | (n, _, _) => n)));
             match o2.tgs with
             | g3 :: rest3 => QTR.mk o2.tst (QG.mk g3.gm (g3.gctx.filter (fun x => !(acl.contains x.did))) g3.gty :: rest3)
             | [] => o2)
        | [] => o))

partial def qTacSimpT (s : QS) (g : QG) (rest : List QG) (only : Bool) (names : List String) : QTR :=
  (let s0 := { s with ctx := g.gctx };
   match qsArgLems s0 g names [] with
   | none => QTR.mk (qErr s ("simp：不支援的引數 " ++ String.intercalate ", " names)) (g :: rest)
   | some ls =>
     (let s1 := { (qsEnsureEqns s0 ls) with ctx := g.gctx };
      let cx := QSX.mk ((if only then qsOnlyBase else []) ++ ls) only 0;
      let t := qeIM s1 g.gty;
      let r := qsSimp s1 cx t 0;
      let s2 := r.rs;
      let isTrue := (match r.re with
        | QE.cn n _ => strEq n "True"
        | _ => false);
      if isTrue then
        (let pf := (match r.rp with
           | some p => qsOfEqTrue s2 p
           | none => QE.cn "True.intro" QLs.nil);
         QTR.mk { (qGAsg s2 g.gm pf) with ctx := s.ctx } rest)
      else if qeEqS r.re t then QTR.mk (qErr s ("simp 沒有進展：" ++ qeDbg t)) (g :: rest)
      else
        (let gid := s2.nx;
         let s3 := qNewMv s2 r.re;
         let pf := (match r.rp with
           | some p => qeMkApp (QE.cn "Eq.mpr" (qlsOf [QL.zero])) [t, r.re,
               qeMkApp (QE.cn "id" (qlsOf [QL.zero])) [qeMkApp (QE.cn "Eq" (qlsOf [QL.succ QL.zero])) [QE.sort QL.zero, t, r.re], p], QE.mv gid]
           | none => qeMkApp (QE.cn "id" (qlsOf [QL.zero])) [t, QE.mv gid]);
         QTR.mk { (qGAsg s3 g.gm pf) with ctx := s.ctx } (QG.mk gid g.gctx r.re :: rest))))

-- decide：合成 Decidable p，把 Decidable.decide p inst 化簡成 true；證明項 of_decide_eq_true p inst (id (… = true) rfl)
partial def qTacDecide (s : QS) (g : QG) (rest : List QG) : QTR :=
  (let s1 := qSynthFinal { s with ctx := g.gctx };
   let p := qeIM s1 g.gty;
   if qeAnyFv p then QTR.mk (qErr s "decide：目標裡有區域變數") (g :: rest)
   else
     (let i := s1.nx;
      let s2 := qNewMv s1 (QE.app (QE.cn "Decidable" QLs.nil) p);
      let s3 := qSynthFinal { s2 with pend := s2.pend ++ [i] };
      match qAsgLook s3.asg i with
      | none => QTR.mk (qErr s ("decide：找不到 Decidable 實例 " ++ qeDbg p)) (g :: rest)
      | some _ =>
        (let inst := qeIM s3 (QE.mv i);
         let dec := qeMkApp (QE.cn "Decidable.decide" QLs.nil) [p, inst];
         let tt := QE.cn "Bool.true" QLs.nil;
         let b := qDefEq s3 dec tt;
         if !b.ok then QTR.mk (qErr s ("decide 失敗：命題化簡成 false 或卡住 " ++ qeDbg p)) (g :: rest)
         else
           (let bt := QE.cn "Bool" QLs.nil;
            let pf := qeMkApp (QE.cn "of_decide_eq_true" QLs.nil) [p, inst,
              qeMkApp (QE.cn "id" (qlsOf [QL.zero])) [qeMkApp (QE.cn "Eq" (qlsOf [QL.succ QL.zero])) [bt, dec, tt],
                qeMkApp (QE.cn "Eq.refl" (qlsOf [QL.succ QL.zero])) [bt, tt]]];
            QTR.mk { (qGAsg b.st g.gm pf) with ctx := s.ctx } rest))))

-- trivial：True.intro、rfl、assumption
partial def qTacTriv (s : QS) (g : QG) (rest : List QG) : QTR :=
  (let gt := qeIM s g.gty;
   match gt with
   | QE.cn n _ => if strEq n "True" then QTR.mk (qGAsg s g.gm (QE.cn "True.intro" QLs.nil)) rest else qTacAsm s g rest g.gctx
   | _ =>
     (let o := qTacRfl s g rest;
      if strEq o.tst.err "" then o else qTacAsm s g rest g.gctx))

-- assumption：從最新的假設往回找型別 defeq 的
partial def qTacAsm (s : QS) (g : QG) (rest : List QG) (ds : List QD) : QTR :=
  match ds with
  | [] => QTR.mk (qErr s ("assumption：找不到符合的假設 " ++ qeDbg (qeIM s g.gty))) (g :: rest)
  | d :: r =>
    (let b := qDefEq s (qeIM s d.dty) (qeIM s g.gty);
     if b.ok then QTR.mk (qGAsg b.st g.gm (QE.fv d.did)) rest else qTacAsm s g rest r)

-- 連續 intro n 次（名稱不夠就用不可存取的名稱）
partial def qTacIntroN (s : QS) (g : QG) (ns : List String) (k : Nat) : QTR :=
  if k == 0 then QTR.mk s [g]
  else
    (let o := qTacIntro1 s g [] (match ns with
       | n :: _ => n
       | [] => "");
     match o.tgs with
     | g1 :: _ => if strEq o.tst.err "" then qTacIntroN o.tst g1 (ns.drop 1) (k - 1) else o
     | [] => o)

-- cases 的 subst：目標前面是 h : x = c；把 x 換成 c（Eq.ndrec），清掉 x 跟 h
partial def qTacSubstEq (s : QS) (g : QG) (x : QD) (ty : QE) (lG : QL) (lT : QL) : QTR :=
  match g.gctx with
  | h :: _ =>
    (let c := qNthE (qeArgs (qeIM s h.dty)) 2;
     let gt := qeIM s g.gty;
     let ab := qeAbst gt x.did 0;
     let g2 := qeInst ab 0 c;
     let cx := g.gctx.filter (fun d => d.did != x.did && d.did != h.did);
     if cx.any (fun d => qeHasFv (qeIM s d.dty) x.did) then QTR.mk (qErr s "cases：還不支援依賴這個變數的假設") [g]
     else
       (let gid := s.nx;
        let s1 := qNewMv s g2;
        let pf := qeMkApp (QE.cn "Eq.ndrec" (qlsOf [lG, lT])) [ty, c, QE.lam x.dn 0 ty ab, QE.mv gid, QE.fv x.did,
          qeMkApp (QE.cn "Eq.symm" (qlsOf [lT])) [ty, QE.fv x.did, c, QE.fv h.did]];
        QTR.mk (qGAsg s1 g.gm pf) [QG.mk gid cx g2]))
  | [] => QTR.mk (qErr s "cases：內部錯誤") [g]

-- induction x (with | c xs => tac …)、cases x (with …)：照 Lean，Nat 用 Nat.recAux／Nat.casesAuxOn，其他用 rec／casesOn；
-- cases 先把 x 一般化成等式 x = t（motive fun t => x = t → G），每個分支再用 Eq.ndrec 代換回去（Prop 的就直接清掉）
partial def qTacElim (s : QS) (g : QG) (rest : List QG) (a : TL) (isInd : Bool) : QTR :=
  (let sp := qTSplitAt a "with" 0 TL.nil;
   let xn := (match sp with | (x, _) => idText (tokOf x));
   let alts := (match sp with | (_, r) => qTacAltParse (qTacAlts r));
   let hasWith := (match sp with | (_, r) => !(isEof (tokOf r)));
   match qCtxFind g.gctx xn with
   | none => QTR.mk (qErr s ((if isInd then "induction" else "cases") ++ "：找不到區域變數 " ++ xn)) (g :: rest)
   | some x =>
     (let s1 := { s with ctx := g.gctx };
      let ty := qWhnf s1 (qeIM s1 x.dty);
      match qeHead ty with
      | QE.cn tn tls =>
        (let ps := qeArgs ty;
         let en := if strEq tn "Nat" then (if isInd then "Nat.recAux" else "Nat.casesAuxOn") else tn ++ (if isInd then ".rec" else ".casesOn");
         let c := qFind s1.env en;
         if !c.qok then QTR.mk (qErr s ("找不到消去子 " ++ en)) (g :: rest)
         else
           (let gt := qeIM s1 g.gty;
            let lG := qSortOf s1 (qInfer s1 gt);
            let lT := qSortOf s1 (qInfer s1 ty);
            let tl := qlsL tls;
            let ls := if (qCLps c).length == tl.length + 1 then lG :: tl else tl;
            let et0 := qeInstL (qCType c) (qCLps c) ls;
            let mot := if isInd then QE.lam x.dn 0 ty (qeAbst gt x.did 0)
              else QE.lam "t._@.0" 0 ty (QE.pi "h._@.0" 0 (qeMkApp (QE.cn "Eq" (qlsOf [lT])) [ty, QE.fv x.did, QE.bv 0]) gt);
            let pre := if isInd then ps ++ [mot] else ps ++ [mot, QE.fv x.did];
            let et1 := qPiInstAll et0 pre;
            let dum := qPiInstAll et0 (ps ++ [QE.fv 999999999] ++ (if isInd then [] else [QE.fv x.did]));
            let nmin := if isInd then qPiCnt dum - 1 else qPiCnt dum;
            let dbs := qPiBinders dum nmin;
            let mbs := qPiBinders et1 nmin;
            let cx0 := if isInd then g.gctx.filter (fun d => d.did != x.did) else g.gctx;
            if isInd && cx0.any (fun d => qeHasFv (qeIM s1 d.dty) x.did) then QTR.mk (qErr s "induction：還不支援依賴這個變數的假設") (g :: rest)
            else
              (let st0 := mbs.foldl (fun acc mb => (match acc with
                 | (st, ids) => (match mb with
                   | (_, mt) => (qNewMv st mt, ids ++ [st.nx])))) (s1, []);
               match st0 with
               | (s2, ids) =>
                 (let minors := ids.map (fun i => QE.mv i);
                  let pf := if isInd then qeMkApp (QE.cn en (qlsOf ls)) (pre ++ minors ++ [QE.fv x.did])
                    else qeMkApp (QE.cn en (qlsOf ls)) (pre ++ minors ++ [qeMkApp (QE.cn "Eq.refl" (qlsOf [lT])) [ty, QE.fv x.did]]);
                  let s3 := qGAsg s2 g.gm pf;
                  let work := (ids.zip (mbs.zip dbs)).foldl (fun acc q => (match acc with
                    | (st, gs) => if !(strEq st.err "") then (st, gs) else (match q with
                      | (mid, ((cn, mt), (_, dt))) =>
                        (let al := qAltFind alts cn;
                         let nms := (match al with
                           | some y => y.ans
                           | none => []);
                         let k := qPiCnt dt + (if isInd then 0 else 1);
                         let o1 := qTacIntroN st (QG.mk mid cx0 mt) nms k;
                         let o2 := (match o1.tgs with
                           | gi :: _ => if !(strEq o1.tst.err "") then o1
                             else if isInd then o1
                             else if qlEquiv lT QL.zero then QTR.mk o1.tst [QG.mk gi.gm ((gi.gctx.drop 1).filter (fun d => d.did != x.did)) gi.gty]
                             else qTacSubstEq o1.tst gi x ty lG lT
                           | [] => o1);
                         if !(strEq o2.tst.err "") then (o2.tst, gs)
                         else if !hasWith then (o2.tst, gs ++ o2.tgs)
                         else (match al with
                           | none => (qErr o2.tst ("缺少分支 " ++ cn), gs)
                           | some y =>
                             (let o3 := qTacSeq o2.tst o2.tgs (qTacItems y.abody);
                              if !(strEq o3.tst.err "") then (o3.tst, gs)
                              else (match o3.tgs with
                                | [] => (o3.tst, gs)
                                | h :: _ => (qErr o3.tst ("分支 " ++ cn ++ " 還有未解決的目標 " ++ qeDbg (qeIM o3.tst h.gty)), gs)))))))) (s3, []);
                  match work with
                  | (s4, gs) => QTR.mk { s4 with ctx := s.ctx } (gs ++ rest)))))
      | _ => QTR.mk (qErr s ("不是歸納型別 " ++ qeDbg ty)) (g :: rest)))

-- constructor：依序試目標型別的建構子
partial def qTacCtor (s : QS) (g : QG) (rest : List QG) : QTR :=
  (let s1 := { s with ctx := g.gctx };
   match qeHead (qWhnf s1 (qeIM s1 g.gty)) with
   | QE.cn ind ls =>
     (let c := qFind s.env ind;
      if !c.qok || qCKind c != 5 then QTR.mk (qErr s ("constructor：目標不是歸納型別 " ++ ind)) (g :: rest)
      else qTacCtorTry s g rest (qIndCtors c) ls)
   | _ => QTR.mk (qErr s "constructor：目標不是歸納型別") (g :: rest))

partial def qTacCtorTry (s : QS) (g : QG) (rest : List QG) (cs : List String) (ls : QLs) : QTR :=
  match cs with
  | [] => QTR.mk (qErr s "constructor 失敗") (g :: rest)
  | c :: r =>
    (let s1 := { s with ctx := g.gctx };
     let ft := qInfer s1 (QE.cn c ls);
     let ea := qPiArity s1 ft 0;
     let ta := qPiArity s1 (qeIM s1 g.gty) 0;
     let o := qTacApplyK s g rest (QE.cn c ls) ft s1 (ea - ta) ea;
     if strEq o.tst.err "" then o else qTacCtorTry s g rest r ls)

partial def qElab (s : QS) (x : QX) (exp : Option QE) : QER :=
  match x with
  | QX.tac ts => qElabTac s ts exp
  | QX.id n _ => if strEq n "‹get_elem›" then qElabAsm s exp else if strEq n "⟨⟩" then qElabAnon s [] exp
    else if startsWith n "‹sinst›" then qElabSInst s n [] exp
    else if startsWith n "‹nt›" then qElab s (qNtExp s.env n []) exp else qElabApp s x [] exp
  | QX.app _ _ =>
    (match (qAppSpine x []).px with
     | QX.id n _ => if strEq n "⟨⟩" then qElabAnon s (qAppArgs x []) exp
       else if startsWith n "‹sinst›" then qElabSInst s n (qAppArgs x []) exp
       else if startsWith n "‹nt›" then qElab s (qNtExp s.env n (qAppArgs x [])) exp
       else if strEq n "‹noexp›" then (match x with
         | QX.app _ a => qUnify (qElab s a none) exp
         | _ => qElabApp s (qAppSpine x []).px (qAppArgs x []) exp)
       else qElabApp s (qAppSpine x []).px (qAppArgs x []) exp
     | h => qElabApp s h (qAppArgs x []) exp)
  | QX.mt ds al => qElabMatch s (qxsL ds) al exp
  | QX.dob es k lc ms => qElab s (qDoStep s (qxsL es) k lc ms exp) exp
  | QX.lt n t v b =>
    (let tr := (match t with
       | QX.hole => (let tm := qMkTyMv s; QER.mk tm.ee (QE.sort QL.zero) tm.es)
       | _ => qElabType s t);
     let vr := qElab tr.es v (some tr.ee);
     let s1 := qSynthLoop vr.es;
     let tv := qeIM s1 tr.ee;
     let xid := s1.nx;
     let s2 := qAddLocal s1 (if endsWithS n "⁑" then strSub n 0 (strLen n - 3) else n) 0 tv;
     let br := qElab s2 b exp;
     let s3 := { br.es with ctx := s1.ctx };
     let body := qeAbst (qeIM s3 br.ee) xid 0;
     let bty := qeInst (qeAbst (qeIM s3 br.et) xid 0) 0 (qeIM s3 vr.ee);
     QER.mk (QE.lete n (qeIM s3 tv) (qeIM s3 vr.ee) body) bty s3)
  | QX.sort ty l0 =>
    (let f := qLvlFill s l0;
     let l := if ty then QL.succ f.lp else f.lp;
     QER.mk (QE.sort l) (QE.sort (QL.succ l)) f.lfs2)
  | QX.num n =>
    (let u := s.nx;
     let a := qMkMv (qNewLMv s) (QE.sort (QL.succ (QL.mv u)));
     let s2 := (match exp with
       | some t => (let b := qDefEq a.es a.ee t; if b.ok then b.st else a.es)
       | none => a.es);
     let lv := QLs.cons (QL.mv u) QLs.nil;
     let im := qMkInstMv s2 (qeMkApp (QE.cn "OfNat" lv) [a.ee, QE.lit n]);
     qUnify (QER.mk (qeMkApp (QE.cn "OfNat.ofNat" lv) [a.ee, QE.lit n, im.ee]) a.ee im.es) exp)
  | QX.str t => qUnify (QER.mk (QE.lstr t) (QE.cn "String" QLs.nil) s) exp
  | QX.hole => (match exp with
    | some t => qMkMv s t
    | none => (let tm := qMkTyMv s; qMkMv tm.es tm.ee))
  | QX.ascr e t =>
    (let tr0 := qElabType { s with pend := [] } t;
     let sd := qSynthDef tr0.es;
     let tr := QER.mk tr0.ee tr0.et { sd with pend := s.pend ++ sd.pend };
     let er := qElab tr.es e (some tr.ee);
     qUnify (QER.mk er.ee er.et er.es) exp)
  | QX.fn n bi t b =>
    (let dom := (match exp with
       | some et => (match qWhnf s et with
         | QE.pi _ _ d _ => some d
         | _ => none)
       | none => none);
     let tr := (match t with
       | QX.hole => (match dom with
         | some d => QER.mk d (QE.sort QL.zero) s
         | none => (let tm := qMkTyMv s; QER.mk tm.ee (QE.sort QL.zero) tm.es))
       | _ => (let te := qElabType s t;
         -- 和 Lean 的 elabFunBinders 一樣，先讓綁定子型別和預期的定義域一致
         match dom with
         | some d => (let u := qDefEq te.es te.ee d; if u.ok then QER.mk te.ee te.et u.st else te)
         | none => te));
     let bexp := (match exp with
       | some et => (match qWhnf tr.es et with
         | QE.pi _ _ _ cb => some cb
         | _ => none)
       | none => none);
     let xid := tr.es.nx;
     let s2 := qAddLocal tr.es n bi tr.ee;
     let br := qElab s2 b (match bexp with
       | some cb => some (qeInst cb 0 (QE.fv xid))
       | none => none);
     let s3 := { br.es with ctx := tr.es.ctx };
     let body := qeAbst (qeIM s3 br.ee) xid 0;
     let bty := qeAbst (qeIM s3 br.et) xid 0;
     qUnify (QER.mk (QE.lam n bi (qeIM s3 tr.ee) body) (QE.pi n bi (qeIM s3 tr.ee) bty) s3) exp)
  | QX.pi n bi t b =>
    (let tr := qElabType s t;
     let xid := tr.es.nx;
     let s2 := qAddLocal tr.es (if strEq n "" then "a✝" else n) bi tr.ee;
     let br := qElabType s2 b;
     let s3 := { br.es with ctx := tr.es.ctx };
     let body := qeAbst (qeIM s3 br.ee) xid 0;
     let l := qlNorm (qlIMax2 (qlIMS s3 (qSortOf s3 tr.et)) (qlIMS br.es (qSortOf br.es br.et)));
     qUnify (QER.mk (QE.pi (if strEq n "" then "a✝" else n) bi (qeIM s3 tr.ee) body) (QE.sort l) s3) exp)
  | QX.dot _ _ => qElabApp s x [] exp
  | QX.pre e t => qUnify (QER.mk e t s) exp
  | QX.err m => QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s m)
  | QX.bop k f a b =>
    if k <= 3 then (let lv := qOpLeaves s x; qOpToExpr (qSynthLoop lv.xst) lv.xs exp)
    else
      (let l := qOpLeaves s a;
       let r := qOpLeaves l.xst b;
       let s2 := qSynthLoop r.xst;
       let tree := QX.bop 0 f l.xs r.xs;
       let an := qAnalyze s2 tree (QAn.mk none false false);
       match an.amax with
       | some mx0 =>
         if an.aunc then qBinRelPlain s2 f l.xs r.xs exp
         else
           (let mx := if k == 5 && qDefEqRO s2 mx0 (QE.sort QL.zero) then QE.cn "Bool" QLs.nil else mx0;
            let t2 := qApplyCoe s2 tree mx "" false true;
            qUnify (qOpCore t2.xst t2.xs) exp)
       | none => qBinRelPlain s2 f l.xs r.xs exp)
  | QX.uop _ _ => (let lv := qOpLeaves s x; qOpToExpr (qSynthLoop lv.xst) lv.xs exp)
  | QX.sci m sg k =>
    (let u := s.nx;
     let a := qMkMv (qNewLMv s) (QE.sort (QL.succ (QL.mv u)));
     let s2 := (match exp with
       | some t => (let b := qDefEq a.es a.ee t; if b.ok then b.st else a.es)
       | none => a.es);
     let lv := QLs.cons (QL.mv u) QLs.nil;
     let im := qMkInstMv s2 (QE.app (QE.cn "OfScientific" lv) a.ee);
     qUnify (QER.mk (qeMkApp (QE.cn "OfScientific.ofScientific" lv) [a.ee, im.ee, QE.lit m, QE.cn (if sg then "Bool.true" else "Bool.false") QLs.nil, QE.lit k]) a.ee im.es) exp)

partial def qElabMatch (s : QS) (ds : List QX) (al : QAl) (exp : Option QE) : QER :=
  (let dr := qElabDs s ds [] [];
   let s1 := qSynthLoop dr.mdst;
   let des := dr.mdes.map (fun e => qeIM s1 e);
   let dts := dr.mdts.map (fun e => qeIM s1 e);
   let ex := (match exp with
     | some et => QER.mk et (QE.sort QL.zero) s1
     | none => qMkTyMv s1);
   match some ex.ee with
   | none => QER.mk (QE.sort QL.zero) (QE.sort QL.zero) s1
   | some et =>
     (let s1 := ex.es;
      let ret := qeIM s1 et;
      let ar := qElabAlts s1 des dts ret al [] [] [];
      if !(strEq ar.mast.err "") then QER.mk (QE.sort QL.zero) ret ar.mast
      else
        (let s2 := qSynthLoop ar.mast;
         let mk := qMkMatcher s2 des dts ar.mapats (ar.mavars.map (fun vds => vds.map (fun d => QD.mk d.did d.dn d.dbi (qeIM s2 d.dty)))) (qeIM s2 ret) (ar.maes.map (fun e => qeIM s2 e));
         QER.mk mk.mkt (qeIM mk.mks ret) mk.mks)))

partial def qElabDs (s : QS) (ds : List QX) (es : List QE) (ts : List QE) : QMDs :=
  match ds with
  | [] => QMDs.mk es ts s
  | d :: r => (let x := qElab s d none; qElabDs x.es r (es ++ [x.ee]) (ts ++ [x.et]))

partial def qElabPats (s : QS) (ps : List QX) (ts : List QE) (acc : QMPs) : QMPs :=
  match ps with
  | [] => { acc with mpst := s }
  | p :: r => (match ts with
    | [] => { acc with mpst := qErr s "pattern 太多" }
    | t :: tr =>
      (let v := qPatVars s p acc.mpids acc.mpws;
       let x := qElab v.pvs v.pvx (some t);
       qElabPats x.es r tr (QMPs.mk (acc.mpos ++ [x.ee]) v.pvids v.pvw x.es)))

partial def qElabAlts (s : QS) (des : List QE) (dts : List QE) (ret : QE) (al : QAl) (pats : List (List QE)) (vars : List (List QD)) (es : List QE) : QMAs :=
  match al with
  | QAl.nil => QMAs.mk pats vars es s
  | QAl.cons ps rhs rest =>
    (let ctx0 := s.ctx;
     let pl := qxsL ps;
     if pl.length != des.length then QMAs.mk pats vars es (qErr s "pattern 的個數與判別式不同")
     else
       (let pr := qElabPats s pl dts (QMPs.mk [] [] [] s);
        let s1 := qSynthLoop pr.mpst;
        let origs := pr.mpos.map (fun e => qeIM s1 e);
        let nr := qPatNormFs s1 pr.mpws origs [] [];
        let s2 := nr.fss;
        let s3 := { s2 with ctx := s2.ctx.map (fun d => if qMemN pr.mpids d.did then QD.mk d.did d.dn d.dbi (qeIM s2 d.dty) else d) };
        let rr := qElab s3 rhs (some (qReplAll ret des origs));
        let s4 := qSynthLoop rr.es;
        let body := qeIM s4 rr.ee;
        let vds := pr.mpids.map (fun i => (let d := qCtxLook s4.ctx i; QD.mk d.did d.dn d.dbi (qeIM s4 d.dty)));
        let ae := if vds.isEmpty then QE.lam "x._@.0" 0 (QE.cn "Unit" QLs.nil) body else qLamFv vds body;
        qElabAlts { s4 with ctx := ctx0 } des dts ret rest (pats ++ [nr.fs]) (vars ++ [vds]) (es ++ [ae])))

-- xs[i] 的證明：先合成待解的 instance，再找型別相符的區域假設（get_elem_tactic 的 assumption）
partial def qElabAsm (s : QS) (exp : Option QE) : QER :=
  (let s1 := qSynthLoop s;
   match exp with
   | some t =>
     (let t1 := qeIM s1 t;
      match qFindAsm s1 s1.ctx t1 with
      | some st => QER.mk (QE.fv st.nx) t1 { st with nx := s1.nx }
      | none => QER.mk (QE.sort QL.zero) t1 (qErr s1 "無法證明索引在範圍內"))
   | none => QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s1 "無法證明索引在範圍內"))

-- 找到的假設編號暫放在 nx
partial def qFindAsm (s : QS) (ds : List QD) (t : QE) : Option QS :=
  match ds with
  | [] => none
  | d :: r => (let b := qDefEq s d.dty t; if b.ok then some { b.st with nx := d.did } else qFindAsm s r t)

-- ⟨a, b, …⟩：期望型別是只有一個建構子的歸納型別，多出來的引數併成最後一個欄位
partial def qElabAnon (s : QS) (args : List QX) (exp : Option QE) : QER :=
  (let bad := QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s "⟨⟩ 需要已知的期望型別");
   match exp with
   | none => bad
   | some t =>
     (match qeHead (qWhnf s (qeIM s t)) with
      | QE.cn ind _ =>
        (let c := qFind s.env ind;
         if !c.qok || qCKind c != 5 then bad
         else (match qIndCtors c with
           | [k] =>
             (let kc := qFind s.env k;
              let nf := (match qCtorNums kc with
                | [_, f] => f
                | _ => 0);
              let xs := if nf > 0 && args.length > nf then args.take (nf - 1) ++ [(args.drop (nf - 1)).foldl (fun acc a => QX.app acc a) (QX.id "⟨⟩" false)] else args;
              qElabApp1 s (QX.id k false) xs exp)
           | _ => bad))
      | _ => bad))

-- 結構實例：參數從型別來；有給的欄位依欄位型別 elaborate，其餘取來源的投影（S.f ps src）或預設值（展開 S.f._default）
partial def qElabSInst (s : QS) (tag : String) (args : List QX) (exp : Option QE) : QER :=
  (let info := strSub tag 7 (strLen tag);
   let fl := (match info.splitOn ":" with
     | a :: _ => a
     | [] => "");
   let ns := (match info.splitOn ":" with
     | _ :: b :: _ => if strEq b "" then [] else b.splitOn ","
     | _ => []);
   let hasW := (fl.splitOn "w").length > 1;
   let hasT := (fl.splitOn "t").length > 1;
   let srcX := if hasW then args.take 1 else [];
   let rest := if hasW then args.drop 1 else args;
   let vals := rest.take ns.length;
   let tyX := if hasT then rest.drop ns.length else [];
   match srcX with
   | [sx] =>
     (match sx with
      | QX.id n _ => (match qCtxName s.ctx n with
        | some _ => qElabSInst2 s ns vals tyX srcX exp
        | none => qElab s (QX.lt "__src⁑" QX.hole sx (qxsOfApp (QX.id tag false) (QX.id "__src" false :: rest))) exp)
      | _ => qElab s (QX.lt "__src⁑" QX.hole sx (qxsOfApp (QX.id tag false) (QX.id "__src" false :: rest))) exp)
   | _ => qElabSInst2 s ns vals tyX srcX exp)

partial def qElabSInst2 (s : QS) (ns : List String) (vals : List QX) (tyX : List QX) (srcX : List QX) (exp : Option QE) : QER :=
  (let tr := (match tyX with
     | [t] => (let r := qElabType s t; some (QER.mk r.ee r.ee r.es))
     | _ => (match srcX with
       | [sx] => (let r := qElab s sx none; some (QER.mk r.ee (qeIM r.es r.et) r.es))
       | _ => (match exp with
         | some t => some (QER.mk (QE.sort QL.zero) (qeIM s t) s)
         | none => none)));
   match tr with
   | none => qSIBad s "結構實例需要已知的期望型別"
   | some r0 =>
     (let s0 := r0.es;
      let srcE := (match srcX with
        | [_] => [r0.ee]
        | _ => []);
      let t := qWhnf s0 (qeIM s0 r0.et);
      match qeHead t with
      | QE.cn ind ls =>
        (let c := qFind s0.env ind;
         if !c.qok || qCKind c != 5 then qSIBad s0 ("不是結構：" ++ ind)
         else (match qIndCtors c with
           | [k] =>
             (let kc := qFind s0.env k;
              let np := qIndNParams c;
              let ps := (qeArgs t).take np;
              let kt := qSIInstPs (qeInstL (qCType kc) (qCLps kc) (qlsL ls)) ps;
              let r := qSIFlds s0 ind ls ps (List.zip ns vals) srcE kt [];
              if !(strEq r.sfe "") then qSIBad r.sfs r.sfe
              else
                (let e := qeMkApp (QE.cn k ls) (ps ++ r.sfv.reverse.map (fun p => (match p with | (_, v) => v)));
                 qUnify (QER.mk e t r.sfs) exp))
           | _ => qSIBad s0 ("不是結構：" ++ ind)))
      | _ => qSIBad s0 "結構實例需要已知的結構型別"))

partial def qSIFlds (s : QS) (ind : String) (ls : QLs) (ps : List QE) (gv : List (String × QX)) (src : List QE) (kt : QE) (done : List (String × QE)) : QSIF :=
  match kt with
  | QE.pi n _ d b =>
    (let f := qBaseName n;
     match qSILook gv f with
     | some x =>
       (let ar := qElab s x (some (qeIM s d));
        let v := qeIM ar.es ar.ee;
        qSIFlds ar.es ind ls ps gv src (qeInst b 0 v) ((f, v) :: done))
     | none =>
       (match src with
        | [se] =>
          (let v := qeMkApp (QE.cn (ind ++ "." ++ f) ls) (ps ++ [se]);
           qSIFlds s ind ls ps gv src (qeInst b 0 v) ((f, v) :: done))
        | _ =>
          (match qFindLoc s.env.locs (ind ++ "." ++ f ++ "._default") with
           | dd :: _ =>
             (let v := qSIDflt (qeInstL dd.ldv dd.ldps (qlsL ls)) ps done;
              qSIFlds s ind ls ps gv src (qeInst b 0 v) ((f, v) :: done))
           | [] => QSIF.mk done s ("欄位 " ++ f ++ " 沒有給值"))))
  | _ => QSIF.mk done s ""

-- binrel% 沒有共同型別時：rhs 照 lhs 的型別
partial def qBinRelPlain (s : QS) (f : String) (a : QX) (b : QX) (exp : Option QE) : QER :=
  (let le := qOpCore s a;
   let re := qOpCore le.es b;
   let re2 := qUnify re (some (qeIM re.es le.et));
   qElabApp1 re2.es (QX.id f false) [QX.pre le.ee le.et, QX.pre re2.ee re2.et] exp)

-- 樹的葉子先 elaborate（沒有期望型別）
partial def qOpLeaves (s : QS) (x : QX) : QXS :=
  match x with
  | QX.bop k f a b =>
    if k <= 3 then
      (let l := if k == 2 then qOpLeaf s a else qOpLeaves s a;
       let r := if k == 3 then qOpLeaf l.xst b else qOpLeaves l.xst b;
       QXS.mk (QX.bop k f l.xs r.xs) r.xst)
    else qOpLeaf s x
  | QX.uop f a => (let l := qOpLeaves s a; QXS.mk (QX.uop f l.xs) l.xst)
  | _ => qOpLeaf s x

partial def qOpLeaf (s : QS) (x : QX) : QXS :=
  (let r := qElab s x none; QXS.mk (QX.pre (qeIM r.es r.ee) (qeIM r.es r.et)) r.es)

-- 把樹組成函式套用
partial def qOpCore (s : QS) (x : QX) : QER :=
  match x with
  | QX.pre e t => QER.mk (qeIM s e) (qeIM s t) s
  | QX.bop _ f a b =>
    (let l := qOpCore s a;
     let r := qOpCore l.es b;
     qElabApp1 r.es (QX.id f false) [QX.pre l.ee l.et, QX.pre r.ee r.et] none)
  | QX.uop f a => (let r := qOpCore s a; qElabApp1 r.es (QX.id f false) [QX.pre r.ee r.et] none)
  | _ => qElab s x none

-- 葉子的型別要是 mx（Lean 會插入 coercion；目前只做 unification）
partial def qApplyCoe (s : QS) (x : QX) (mx : QE) (f : String) (lhs : Bool) (isPred : Bool) : QXS :=
  match x with
  | QX.bop k g l r =>
    if k == 2 then (let r2 := qApplyCoe s r mx "" false false; QXS.mk (QX.bop k g l r2.xs) r2.xst)
    else if k == 3 then (let l2 := qApplyCoe s l mx "" false false; QXS.mk (QX.bop k g l2.xs r) l2.xst)
    else if isPred || qHasHomInst s g mx then
      (let l2 := qApplyCoe s l mx g true false;
       let r2 := qApplyCoe l2.xst r mx g false false;
       QXS.mk (QX.bop k g l2.xs r2.xs) r2.xst)
    else
      (let le := qOpToExpr s l none;
       let re := qOpToExpr le.es r none;
       let e := qElabApp1 re.es (QX.id g false) [QX.pre le.ee le.et, QX.pre re.ee re.et] none;
       QXS.mk (QX.pre e.ee e.et) e.es)
  | QX.uop g a => (let a2 := qApplyCoe s a mx "" false false; QXS.mk (QX.uop g a2.xs) a2.xst)
  | QX.pre _ t =>
    (let ty := qeIM s t;
     if qIsUnknown ty && !(strEq f "") && qHasHetDefault s f mx lhs then QXS.mk x s
     else (let b := qDefEq s mx ty;
       if b.ok then QXS.mk x b.st
       else (match x with
         | QX.pre e _ => (match qCoerce s (qeIM s e) ty (qeIM s mx) with
           | some c => QXS.mk (QX.pre c.ee c.et) c.es
           | none => QXS.mk x s)
         | _ => QXS.mk x s)))
  | _ => QXS.mk x s

partial def qOpToExpr (s : QS) (x : QX) (exp : Option QE) : QER :=
  (let ex := (match exp with
     | some t => (let t2 := qeIM s t; if qIsUnknown t2 then none else some t2)
     | none => none);
   let an := qAnalyze s x (QAn.mk ex false false);
   match an.amax with
   | some mx =>
     if an.aunc then qUnify (qOpCore s x) exp
     else
       (let t2 := qApplyCoe s x mx "" false false;
        let r := qOpCore t2.xst t2.xs;
        let s3 := if an.aunk then r.es else (let b := qDefEq r.es r.et mx; if b.ok then b.st else r.es);
        qUnify (QER.mk r.ee r.et s3) exp)
   | none => qUnify (qOpCore s x) exp)

-- 型別位置：結果的型別必須是 Sort
partial def qElabType (s : QS) (x : QX) : QER :=
  (let r := qElab s x none;
   match qWhnf r.es r.et with
   | QE.sort _ => r
   | QE.mv _ => (let u := r.es.nx; let s1 := qNewLMv r.es; qUnify (QER.mk r.ee r.et s1) (some (QE.sort (QL.mv u))))
   | _ => QER.mk r.ee r.et (qErr r.es "需要型別"))

-- 函式頭部：區域變數或常數（@ 時不補隱式參數）
partial def qElabHead (s : QS) (h : QX) : QER :=
  match h with
  | QX.id n _ =>
    (match qCtxName s.ctx n with
     | some d => QER.mk (QE.fv d.did) d.dty s
     | none =>
       (let c := qFind s.env (qResolve s.env n);
        if c.qok then
          (let ls := qFreshLs s (qCLps c) [];
           let e := QE.cn (qResolve s.env n) (qLsOf ls.ee);
           QER.mk e (qeInstL (qCType c) (qCLps c) (qlsL (qLsOf ls.ee))) ls.es)
        else QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s ("不認識的名稱 " ++ n))))
  | _ => qElab s h none

partial def qElabApp (s : QS) (h0 : QX) (args : List QX) (exp : Option QE) : QER :=
  match h0 with
  | QX.id n0 _ =>
    if startsWith n0 "#dotc:" then
      (match exp with
       | some t =>
         (let c0 := qDotHead (qeIM s t);
          let c := if strEq c0 "" then qDotHead (qWhnf s (qeIM s t)) else c0;
          if strEq c "" then QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s ("無法解析 ." ++ strSub n0 6 (strLen n0)))
          else qElabApp s (QX.id (c ++ "." ++ strSub n0 6 (strLen n0)) false) args exp)
       | none => QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr s ("." ++ strSub n0 6 (strLen n0) ++ " 需要期望型別")))
    else qElabApp0 s h0 args exp
  | _ => qElabApp0 s h0 args exp

partial def qElabApp0 (s : QS) (h0 : QX) (args : List QX) (exp : Option QE) : QER :=
  match qDotOf s h0 with
  | QX.dot e f => qElabDot s e f args exp
  | h => qElabApp1 s h args exp

-- 欄位記號 e.f a…：f 在 e 的型別的 namespace 裡，e 放在第一個型別相符的明確參數
partial def qElabDot (s : QS) (x : QX) (f : String) (args : List QX) (exp : Option QE) : QER :=
  (let xr0 := qElab s x none;
   let xr := if strEq (qDotHead (qeIM xr0.es xr0.et)) "" then { xr0 with es := qSynthLoop xr0.es } else xr0;
   let ty := qeIM xr.es xr.et;
   let c0 := qDotHead ty;
   let c := if strEq c0 "" then qDotHead (qWhnf xr.es ty) else c0;
   let full := c ++ "." ++ f;
   let k := qFind xr.es.env full;
   if strEq c "" || !k.qok then QER.mk (QE.sort QL.zero) (QE.sort QL.zero) (qErr xr.es ("無法解析欄位記號 ." ++ f))
   else (let i := qDotPos (qCType k) c 0;
     qElabApp1 xr.es (QX.id full false) (args.take i ++ [QX.pre xr.ee xr.et] ++ args.drop i) exp))

partial def qElabApp1 (s : QS) (h : QX) (args : List QX) (exp : Option QE) : QER :=
  (let expl := (match h with
     | QX.id _ b => b
     | _ => false);
   let hr := qElabHead s h;
   let r := qElabArgs hr args expl exp;
   let r2 := if expl then r else qFillOpt (qInsImpl r);
   let r3 := qUnify r2 exp;
   QER.mk r3.ee r3.et (qSynthLoop r3.es))

-- 引數用完時，後面的 optParam 填入預設值
partial def qFillOpt (r : QER) : QER :=
  match qWhnf r.es r.et with
  | QE.pi _ bi t b =>
    if bi == 0 then (match qeHead t with
      | QE.cn n _ => if strEq n "optParam" then (match qeArgs t with
          | [_, d] => qFillOpt (qInsImpl (QER.mk (QE.app r.ee d) (qeInst b 0 d) r.es))
          | _ => r) else r
      | _ => r)
    else r
  | _ => r

partial def qElabArgs (r : QER) (args : List QX) (expl : Bool) (pe : Option QE) : QER :=
  match args with
  | [] => r
  | a :: rest =>
    (match qWhnf r.es r.et with
     | QE.pi _ bi t b =>
       if bi != 0 && !expl then
         (let m := if bi == 3 then qMkPendMv r.es t else qMkMv r.es t; qElabArgs (QER.mk (QE.app r.ee m.ee) (qeInst b 0 m.ee) m.es) args expl pe)
       else if bi == 3 && qIsHole a then
         (let m := qMkPendMv r.es t; qElabArgs (QER.mk (QE.app r.ee m.ee) (qeInst b 0 m.ee) m.es) rest expl pe)
       else
         (let pp := (match pe with
            | some et => if qPropOk a then qPropagate r.es r.et (args.length) expl et else none
            | none => none);
          let s1 := (match pp with
            | some x => x
            | none => r.es);
          let pe2 := (match pp with
            | some _ => none
            | none => pe);
          let s1b := (match a with
            | QX.fn _ _ _ _ => if s1.pend.isEmpty then s1 else qSynthLoop s1
            | _ => s1);
          let ar := qElab s1b a (some (qeIM s1b t));
          let av := qeIM ar.es ar.ee;
          qElabArgs (QER.mk (QE.app r.ee av) (qeInst b 0 av) ar.es) rest expl pe2)
     | _ => QER.mk r.ee r.et (qErr r.es "太多引數"))

end

-- ---- delaborator：照真 Lean 的預設 pp 選項印出 ----
-- 有巨集範圍的名稱（x._@.M._hyg.N）顯示成 x✝
-- 綁定子型別外面有 mdata（例如 @& 借用標記）時，名稱後面加上 ⁂：只影響綁定子的分組
def qMd (n : String) : Bool := endsWithS n "⁂"

def qDispName (n0 : String) : String :=
  (let n := if qMd n0 then strSub n0 0 (strLen n0 - 3) else n0;
  match n.splitOn "._@." with
  | a :: _ :: _ => a ++ "✝"
  | _ => n)

def qInacc (n : String) : Bool := (n.splitOn "._@.").length > 1 || strEq n "" || (n.splitOn "✝").length > 1

-- export 別名裡最短的那個（例如 Option.some → some）
-- v3.10：目前的 namespace 與 open 讓較短的後綴能解析回同一個常數時，用最短的那個
partial def qNsShort (env : QEnv) (cs : List String) (k : Nat) (n : String) : String :=
  if k >= cs.length then n
  else (let c := String.intercalate "." (cs.drop (cs.length - k));
    if strEq (qResolve env c) n then c else qNsShort env cs (k + 1) n)

partial def qShortName (env : QEnv) (n : String) : String :=
  (let a := (env.als.filter (fun p => (match p with | (_, t) => strEq t n))).foldl
     (fun acc p => (match p with | (a, _) => if strLen a < strLen acc then a else acc)) n;
   if strEq env.cns "" && env.opens.isEmpty then a
   else (let b := qNsShort env (n.splitOn ".") 1 n; if strLen b < strLen a then b else a))

-- ---- 排版器：Lean 的 Std.Format（Wadler 風格，group 有 allOrNone 與 fill 兩種） ----
inductive QF where
  | nil
  | line
  | text (s : String)
  | nest (n : Nat) (f : QF)
  | dedent (n : Nat) (f : QF)
  | cat (a : QF) (b : QF)
  | group (f : QF) (fill : Bool)
  | opn (f : QF)
  deriving Inhabited

structure QSp where
  fl : Bool
  fh : Bool
  sp : Nat
  deriving Inhabited

def qfMerge (w : Nat) (r1 : QSp) (r2 : QSp) : QSp :=
  if r1.sp > w || r1.fl then r1 else QSp.mk r2.fl r2.fh (r1.sp + r2.sp)

-- 字串到第一個換行為止的字元數；有沒有換行
partial def qfTextLen (cs : List Char) (n : Nat) : QSp :=
  match cs with
  | [] => QSp.mk false false n
  | c :: r => if c == '\n' then QSp.mk true true n else qfTextLen r (n + 1)

partial def qfSpace (f : QF) (flat : Bool) (w : Nat) : QSp :=
  match f with
  | QF.nil => QSp.mk false false 0
  | QF.line => if flat then QSp.mk false false 1 else QSp.mk true false 0
  | QF.text s => (let r := qfTextLen s.toList 0; QSp.mk r.fl (flat && r.fh) r.sp)
  | QF.cat a b =>
    (let r1 := qfSpace a flat w;
     if r1.sp > w || r1.fl then r1 else (let r2 := qfSpace b flat (w - r1.sp); QSp.mk r2.fl r2.fh (r1.sp + r2.sp)))
  | QF.nest _ g => qfSpace g flat w
  | QF.dedent _ g => qfSpace g flat w
  | QF.opn g => qfSpace g flat w
  | QF.group g _ => qfSpace g true w

structure QWI where
  wf : QF
  wind : Nat
  deriving Inhabited

-- fla：0 不可攤平、1 可但放不下、2 攤平
structure QWG where
  fla : Nat
  fill : Bool
  items : List QWI
  deriving Inhabited

partial def qfSpaceG (gs : List QWG) (w : Nat) : QSp :=
  match gs with
  | [] => QSp.mk false false 0
  | g :: rest => (match g.items with
    | [] => qfSpaceG rest w
    | i :: is =>
      (let r1 := qfSpace i.wf (g.fla == 2) w;
       if r1.sp > w || r1.fl then r1
       else (let r2 := qfSpaceG (QWG.mk g.fla g.fill is :: rest) (w - r1.sp); QSp.mk r2.fl r2.fh (r1.sp + r2.sp))))

-- 輸出狀態：已輸出的片段（反序）與目前欄位
structure QFO where
  out : List String
  col : Nat
  deriving Inhabited

def qfPush (o : QFO) (s : String) : QFO := QFO.mk (s :: o.out) (o.col + s.length)

def qfNewline (o : QFO) (ind : Nat) : QFO := QFO.mk ("".pushn ' ' ind :: "\n" :: o.out) ind

def qfPushGroup (fill : Bool) (items : List QWI) (gs : List QWG) (w : Nat) (o : QFO) : List QWG :=
  (let k := o.col;
   let g := QWG.mk (if fill then 1 else 2) fill items;
   let r := qfSpaceG [g] (w - k);
   let r2 := (if r.sp > w - k || r.fl then r else (let x := qfSpaceG gs (w - k - r.sp); QSp.mk x.fl x.fh (r.sp + x.sp)));
   QWG.mk (if !r.fh && r2.sp <= w - k then 2 else 1) fill items :: gs)

mutual
-- fill 裡的換行：換行後剩下的項目重新成為一個 fill 群
partial def qfBrk (w : Nat) (is : List QWI) (rest : List QWG) (ind : Nat) (o : QFO) : QFO :=
  (let o2 := qfNewline o ind; qfBe w (qfPushGroup true is rest w o2) o2)

partial def qfBe (w : Nat) (gs : List QWG) (o : QFO) : QFO :=
  match gs with
  | [] => o
  | g :: rest => (match g.items with
    | [] => qfBe w rest o
    | i :: is =>
      (let up := fun (xs : List QWI) => QWG.mk g.fla g.fill xs :: rest;
       match i.wf with
       | QF.nil => qfBe w (up is) o
       | QF.cat a b => qfBe w (up (QWI.mk a i.wind :: QWI.mk b i.wind :: is)) o
       | QF.nest n f => qfBe w (up (QWI.mk f (i.wind + n) :: is)) o
       | QF.opn f => qfBe w (up (QWI.mk f i.wind :: is)) o
       | QF.dedent n f => qfBe w (up (QWI.mk f (i.wind - n) :: is)) o
       | QF.text s =>
         (match s.splitOn "\n" with
          | [_] => qfBe w (up is) (qfPush o s)
          | a :: more =>
            (let o2 := qfNewline (qfPush o a) i.wind;
             let is2 := QWI.mk (QF.text (String.intercalate "\n" more)) i.wind :: is;
             if g.fla == 0 then qfBe w (up is2) o2 else qfBe w (qfPushGroup g.fill is2 rest w o2) o2)
          | [] => qfBe w (up is) o)
       | QF.line =>
         if !g.fill then
           (if g.fla == 2 then qfBe w (up is) (qfPush o " ") else qfBe w (up is) (qfNewline o i.wind))
         else
           (if g.fla == 2 then
              (let gs2 := qfPushGroup true is rest (w - 1) o;
               match gs2 with
               | g2 :: _ => if g2.fla == 2 then qfBe w gs2 (qfPush o " ") else qfBrk w is rest i.wind o
               | [] => qfBrk w is rest i.wind o)
            else qfBrk w is rest i.wind o)
       | QF.group f fl =>
         if g.fla == 2 then qfBe w (up (QWI.mk f i.wind :: is)) o
         else qfBe w (qfPushGroup fl [QWI.mk f i.wind] (up is) w o) o))

end

def qfPretty (f : QF) (w : Nat) : String :=
  String.join (qfBe w [QWG.mk 0 false [QWI.mk f 0]] (QFO.mk [] 0)).out.reverse

def qfCat (xs : List QF) : QF := xs.foldr (fun a b => QF.cat a b) QF.nil


def qParen (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

partial def qLvlOff (l : QL) : Nat :=
  match l with
  | QL.succ a => qLvlOff a + 1
  | _ => 0

partial def qLvlCore (l : QL) : QL :=
  match l with
  | QL.succ a => qLvlCore a
  | _ => l

partial def qPPLvl (l : QL) (arg : Bool) : String :=
  (let k := qLvlOff l;
   let b := qLvlCore l;
   match b with
   | QL.zero => toString k
   | QL.param n => if k == 0 then n else qParen arg (n ++ " + " ++ toString k)
   | QL.mv i => if k == 0 then "?u." ++ toString i else qParen arg ("?u." ++ toString i ++ " + " ++ toString k)
   | QL.max x y => (let s := "max " ++ qPPLvl x true ++ " " ++ qPPLvl y true; if k == 0 then qParen arg s else qParen arg (s ++ " + " ++ toString k))
   | QL.imax x y => (let s := "imax " ++ qPPLvl x true ++ " " ++ qPPLvl y true; if k == 0 then qParen arg s else qParen arg (s ++ " + " ++ toString k))
   | _ => "?")

-- Lean 的 Level.dec：max／imax 兩邊都能減一才行
partial def qlDecP (l : QL) : Option QL :=
  match l with
  | QL.succ a => some a
  | QL.max a b => (match qlDecP a with
    | some x => (match qlDecP b with
      | some y => some (QL.max x y)
      | none => none)
    | none => none)
  | QL.imax a b => (match qlDecP a with
    | some x => (match qlDecP b with
      | some y => some (QL.max x y)
      | none => none)
    | none => none)
  | _ => none

def qPPSort (l : QL) (p : Nat) : String :=
  match l with
  | QL.zero => "Prop"
  | QL.succ QL.zero => "Type"
  | _ => (match qlDecP l with
    | some a => qParen (p > 1024) ("Type " ++ qPPLvl a true)
    | none => qParen (p > 1024) ("Sort " ++ qPPLvl l true))


-- 記法：常數、引數個數、顯示的兩個引數位置、符號、優先序、左右的優先序
structure QNt where
  nn : String
  na : Nat
  ni : Nat
  nj : Nat
  nsym : String
  np : Nat
  nl : Nat
  nr : Nat
  deriving Inhabited

def qNotations : List QNt :=
  [QNt.mk "Eq" 3 1 2 "=" 50 51 51, QNt.mk "Ne" 3 1 2 "≠" 50 51 51, QNt.mk "HEq" 4 1 3 "≍" 50 51 51,
   QNt.mk "LT.lt" 4 2 3 "<" 50 51 51, QNt.mk "LE.le" 4 2 3 "≤" 50 51 51,
   QNt.mk "GT.gt" 4 2 3 ">" 50 51 51, QNt.mk "GE.ge" 4 2 3 "≥" 50 51 51,
   QNt.mk "HAdd.hAdd" 6 4 5 "+" 65 65 66, QNt.mk "HSub.hSub" 6 4 5 "-" 65 65 66,
   QNt.mk "HMul.hMul" 6 4 5 "*" 70 70 71, QNt.mk "HDiv.hDiv" 6 4 5 "/" 70 70 71,
   QNt.mk "HMod.hMod" 6 4 5 "%" 70 70 71, QNt.mk "HPow.hPow" 6 4 5 "^" 75 76 75,
   QNt.mk "HAppend.hAppend" 6 4 5 "++" 65 65 66, QNt.mk "Prod" 2 0 1 "×" 35 36 35,
   QNt.mk "And" 2 0 1 "∧" 35 36 35, QNt.mk "Or" 2 0 1 "∨" 30 31 30, QNt.mk "Iff" 2 0 1 "↔" 20 21 21,
   QNt.mk "BEq.beq" 4 2 3 "==" 50 51 51, QNt.mk "Membership.mem" 5 4 3 "∈" 50 51 51,
   QNt.mk "List.cons" 3 1 2 "::" 67 68 67, QNt.mk "Function.comp" 5 3 4 "∘" 90 91 90,
   QNt.mk "Dvd.dvd" 4 2 3 "∣" 50 51 51,
   QNt.mk "HOr.hOr" 6 4 5 "|||" 55 55 56, QNt.mk "HXor.hXor" 6 4 5 "^^^" 58 58 59,
   QNt.mk "HAnd.hAnd" 6 4 5 "&&&" 60 60 61, QNt.mk "HShiftLeft.hShiftLeft" 6 4 5 "<<<" 75 75 76,
   QNt.mk "HShiftRight.hShiftRight" 6 4 5 ">>>" 75 75 76,
   QNt.mk "and" 2 0 1 "&&" 35 35 36, QNt.mk "or" 2 0 1 "||" 30 30 31,
   QNt.mk "Bool.and" 2 0 1 "&&" 35 35 36, QNt.mk "Bool.or" 2 0 1 "||" 30 30 31, QNt.mk "Bool.xor" 2 0 1 "^^" 33 33 34,
   QNt.mk "Functor.map" 6 4 5 "<$>" 100 101 100, QNt.mk "HSMul.hSMul" 6 4 5 "•" 73 74 73]

-- 只看明確引數的二元中綴記法（名稱, (符號, [優先序, 左, 右])）
def qInfixG : List (String × (String × List Nat)) :=
  [("bne", ("!=", [50, 51, 51])),
   ("HasEquiv.Equiv", ("≈", [50, 51, 51])),
   ("HasSSubset.SSubset", ("⊂", [50, 51, 51])),
   ("HasSubset.Subset", ("⊆", [50, 51, 51])),
   ("Superset", ("⊇", [50, 51, 51])),
   ("SSuperset", ("⊃", [50, 51, 51])),
   ("SDiff.sdiff", ("\\", [70, 71, 71])),
   ("List.IsPrefix", ("<+:", [50, 50, 51])),
   ("List.IsSuffix", ("<:+", [50, 50, 51])),
   ("List.IsInfix", ("<:+:", [50, 50, 51])),
   ("Union.union", ("∪", [65, 65, 66])),
   ("Inter.inter", ("∩", [70, 70, 71])),
   ("Functor.mapRev", ("<&>", [100, 101, 100])),
   ("orM", ("<||>", [30, 31, 30])),
   ("Sum", ("⊕", [30, 31, 30])),
   ("PSum", ("⊕'", [30, 31, 30])),
   ("andM", ("<&&>", [35, 36, 35])),
   ("PProd", ("×'", [35, 36, 35])),
   ("Bind.kleisliLeft", ("<=<", [55, 56, 55])),
   ("Bind.bindLeft", ("=<<", [55, 56, 55])),
   ("Bind.kleisliRight", (">=>", [55, 56, 55])),
   ("Seq.seq", ("<*>", [60, 60, 61])),
   ("SeqLeft.seqLeft", ("<*", [60, 60, 61])),
   ("SeqRight.seqRight", ("*>", [60, 60, 61])),
   ("Bind.bind", (">>=", [55, 55, 56])),
   ("HOrElse.hOrElse", ("<|>", [20, 20, 21])),
   ("HAndThen.hAndThen", (">>", [60, 60, 61]))]

partial def qInfixLook (xs : List (String × (String × List Nat))) (n : String) : Option (String × List Nat) :=
  match xs with
  | [] => none
  | (m, v) :: r => if strEq m n then some v else qInfixLook r n

-- 常數型別的 pi 個數
partial def qPiCount (s : QS) (t : QE) (k : Nat) : Nat :=
  match qWhnf s t with
  | QE.pi _ _ _ b => qPiCount s b (k + 1)
  | _ => k

-- 前綴記法：名稱、引數個數、運算元位置、符號、優先序、運算元優先序
structure QPre where
  pn : String
  pa : Nat
  pi : Nat
  psym : String
  pp : Nat
  parg : Nat
  deriving Inhabited

def qPrefixes : List QPre :=
  [QPre.mk "Not" 1 0 "¬" 1024 40, QPre.mk "not" 1 0 "!" 1024 40, QPre.mk "Bool.not" 1 0 "!" 1024 40, QPre.mk "Neg.neg" 3 2 "-" 75 75,
   QPre.mk "Complement.complement" 3 2 "~~~" 100 100]

partial def qFindPre (ns : List QPre) (n : String) (k : Nat) : Option QPre :=
  match ns with
  | [] => none
  | x :: r => if strEq x.pn n && x.pa == k then some x else qFindPre r n k

partial def qNth (xs : List QE) (i : Nat) : QE :=
  match xs with
  | [] => QE.sort QL.zero
  | x :: r => if i == 0 then x else qNth r (i - 1)

partial def qFindNt (ns : List QNt) (n : String) (k : Nat) : Option QNt :=
  match ns with
  | [] => none
  | x :: r => if strEq x.nn n && x.na == k then some x else qFindNt r n k

-- OfScientific.ofScientific _ _ m true e → 小數
def qIsSciLit (e : QE) : Bool :=
  (match qeHead e with
   | QE.cn n _ => strEq n "OfScientific.ofScientific"
   | _ => false) && (match qeArgs e with
   | [_, _, QE.lit _, QE.cn b _, QE.lit _] => strEq b "Bool.true" || strEq b "Bool.false"
   | _ => false)

-- 跟 Lean 的 delabOfScientific 一樣
def qSciStr (e : QE) : String :=
  match qeArgs e with
  | [_, _, QE.lit m, QE.cn b _, QE.lit k] =>
    (let t := toString m;
     let sg := strEq b "Bool.true";
     if sg && k == strLen t then "0." ++ t
     else if sg && k < strLen t then strSub t 0 (strLen t - k) ++ "." ++ strSub t (strLen t - k) (strLen t)
     else t ++ "e" ++ (if sg then "-" else "") ++ toString k)
  | _ => "?"

-- 數字字面量（OfNat.ofNat _ n _ 或原始的 lit）
def qNumLit (e : QE) : Option Nat :=
  match e with
  | QE.lit n => some n
  | _ => (match qeHead e with
    | QE.cn n _ => if strEq n "OfNat.ofNat" && (qeArgs e).length == 3 then
        (match qNth (qeArgs e) 1 with
         | QE.lit k => some k
         | _ => none)
      else none
    | _ => none)

-- 串列字面量的元素
partial def qListLit (e : QE) : Option (List QE) :=
  match qeHead e with
  | QE.cn n _ =>
    if strEq n "List.nil" && (qeArgs e).length == 1 then some []
    else if strEq n "List.cons" && (qeArgs e).length == 3 then
      (match qListLit (qNth (qeArgs e) 2) with
       | some r => some (qNth (qeArgs e) 1 :: r)
       | none => none)
    else none
  | _ => none

-- 常數型別的各個參數的 binderInfo（不夠時用 0），以及 args 之後下一個 binder 是否隱式
partial def qBisGo (s : QS) (t : QE) (ags : List QE) (acc : List Nat) : List Nat :=
  match ags with
  | [] => (match qWhnf s t with
    | QE.pi _ bi _ _ => (bi :: acc).reverse
    | _ => (0 :: acc).reverse)
  | a :: r => (match qWhnf s t with
    | QE.pi _ bi _ b => qBisGo s (qeInst b 0 a) r (bi :: acc)
    | _ => qBisGo s t r (0 :: acc))

-- optParam T d 的預設值 d
def qOptDef (t : QE) : Option QE :=
  match t with
  | QE.app (QE.app (QE.cn c _) _) d => if strEq c "optParam" then some d else none
  | _ => none

-- 每個引數是不是等於它的 optParam 預設值
partial def qOptMask (s : QS) (t : QE) (ags : List QE) : List Bool :=
  match ags with
  | [] => []
  | a :: r => (match qWhnf s t with
    | QE.pi _ _ d b => (match qOptDef d with
      | some v => qeEqS v a
      | none => false) :: qOptMask s (qeInst b 0 a) r
    | _ => false :: qOptMask s t r)

-- 去掉結尾那些等於預設值的明確引數（Lean 印出時省略 optParam 的預設值）
partial def qDropOpt (xs : List (QE × (Nat × Bool))) : List (QE × (Nat × Bool)) :=
  match xs with
  | (_, (bi, m)) :: r => if bi == 0 && m then qDropOpt r else xs
  | [] => xs

-- 在第一個明確綁定子之前（含）有沒有叫 motive 的參數（Lean 不對這種函數用欄位記法）
partial def qMotiveFirst (s : QS) (t : QE) (k : Nat) : Bool :=
  if k == 0 then false
  else (match qWhnf s t with
    | QE.pi n bi _ b => strEq (qDispName n) "motive" || (bi != 0 && qMotiveFirst s b (k - 1))
    | _ => false)

partial def qLast (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | [x] => x
  | _ :: r => qLast r

partial def qExplArgs (ags : List QE) (bis : List Nat) : List QE :=
  match ags with
  | [] => []
  | a :: r => (match bis with
    | [] => a :: qExplArgs r []
    | b :: q => if b == 0 then a :: qExplArgs r q else qExplArgs r q)

def qPrefix (n : String) : String :=
  (let cs := n.splitOn ".";
   if cs.length < 2 then "" else String.intercalate "." (cs.take (cs.length - 1)))

-- 綁定子群的結果：排版、剩下的本體、狀態
structure QGR where
  gf : QF
  ge : QE
  gs : QS
  deriving Inhabited

def qfT (s : String) : QF := QF.text s

-- 一個 term 語法節點：Lean 的 categoryParser.formatter 把每個節點包成 fill (nest 2 …)
def qfN (f : QF) : QF := QF.group (QF.nest 2 f) true

partial def qfIsNode (f : QF) : Bool :=
  match f with
  | QF.group _ b => b
  | QF.opn g => qfIsNode g
  | _ => false

-- 右邊開放的項（fun、∀、∃、let…的本體延伸到最後）：後面還有東西時要加括號
partial def qfIsOpen (f : QF) : Bool :=
  match f with
  | QF.opn _ => true
  | QF.cat a b => (match b with
    | QF.nil => qfIsOpen a
    | _ => qfIsOpen b)
  | QF.group g _ => qfIsOpen g
  | QF.nest _ g => qfIsOpen g
  | QF.dedent _ g => qfIsOpen g
  | _ => false

-- 字元字面值（Char.quote）
def qHexD (d : Nat) : String := String.singleton (Char.ofNat (if d < 10 then 48 + d else 87 + d))

def qCharQuote (n : Nat) : String :=
  "'" ++ (if n == 10 then "\\n" else if n == 9 then "\\t" else if n == 92 then "\\\\" else if n == 34 then "\\\""
    else if n == 39 then "\\'" else if n <= 31 || n == 127 then "\\x" ++ qHexD (n / 16) ++ qHexD (n % 16)
    else utf8Str n) ++ "'"

-- 排版結果的第一段文字
partial def qfFirst (f : QF) : String :=
  match f with
  | QF.text t => t
  | QF.cat a b => (let x := qfFirst a; if strEq x "" then qfFirst b else x)
  | QF.group g _ => qfFirst g
  | QF.nest _ g => qfFirst g
  | QF.dedent _ g => qfFirst g
  | QF.opn g => qfFirst g
  | _ => ""

-- 優先序的編碼：p ≥ 10000 表示在最右邊（後面沒有東西），實際優先序是 p - 10000
def qPr (p : Nat) : Nat := if p >= 10000 then p - 10000 else p
def qRm (p : Nat) : Bool := p >= 10000

-- 括號：ppDedentIfGrouped，內層是節點時往回縮 2
def qfParen (b : Bool) (f : QF) : QF :=
  if b then qfN (qfCat [qfT "(", (if qfIsNode f then QF.dedent 2 f else f), qfT ")"]) else f

-- a line b line c
partial def qfLines (xs : List QF) : QF :=
  match xs with
  | [] => QF.nil
  | [x] => x
  | x :: r => qfCat [x, QF.line, qfLines r]

-- a, b, c（逗號後可換行）
partial def qfCommas (xs : List QF) : QF :=
  match xs with
  | [] => QF.nil
  | [x] => x
  | x :: r => qfCat [x, qfT ",", QF.line, qfCommas r]

-- 中綴：a op⏎b
def qfInfix (a : QF) (op : String) (b : QF) : QF := qfN (qfCat [a, qfT (" " ++ op), QF.line, b])

-- 本體是否用到顯示名稱為 nm 的區域變數
partial def qeUsesName (s : QS) (e : QE) (nm : String) : Bool :=
  match e with
  | QE.fv i => strEq (qDispName (qCtxLook s.ctx i).dn) nm
  | QE.app f a => qeUsesName s f nm || qeUsesName s a nm
  | QE.lam _ _ t b => qeUsesName s t nm || qeUsesName s b nm
  | QE.pi _ _ t b => qeUsesName s t nm || qeUsesName s b nm
  | QE.lete _ t v b => qeUsesName s t nm || qeUsesName s v nm || qeUsesName s b nm
  | QE.proj _ _ x => qeUsesName s x nm
  | _ => false

partial def qCtxUses (xs : List QD) (nm : String) : Bool :=
  match xs with
  | [] => false
  | d :: r => strEq (qDispName d.dn) nm || qCtxUses r nm

-- 常數名稱：短名跟區域變數同名時加 _root_.
def qCName (s : QS) (n : String) : String :=
  (let sn := qShortName s.env n;
   if (sn.splitOn ".").length == 1 && qCtxUses s.ctx sn then "_root_." ++ sn else sn)

partial def qNth1 (xs : List String) (i : Nat) : String :=
  match xs with
  | [] => ""
  | x :: r => if i == 0 then x else qNth1 r (i - 1)

partial def qFreshIdx (s : QS) (base : String) (i : Nat) : String :=
  (let c := base ++ "_" ++ toString i;
   if qCtxUses s.ctx c then qFreshIdx s base (i + 1) else c)

-- fun／∀ 的綁定子名稱（Lean 的 getUnusedName）：去掉巨集範圍；跟現有的名稱衝突而且本體用到它時改成 x_1…
def qBinderName (s : QS) (n0 : String) (body : QE) : String :=
  (let mk := if qMd n0 then "⁂" else "";
   let n := qDispName n0;
   let b0 := (match n.splitOn "✝" with
     | a :: _ => a
     | [] => n);
   let base := if strEq b0 "" then "a" else b0;
   (if !(qCtxUses s.ctx base) || !(qeUsesName s body base) then base else qFreshIdx s base 1) ++ mk)

-- 加入綁定子：簽名模式保留原名（不可存取的顯示成 x✝），其他改用 qBinderName
-- 簽名裡跟前面同名的綁定子會被遮蔽，Lean 把它顯示成 a✝
def qSigInacc (s : QS) (n : String) : Bool := qInacc n || qCtxUses s.ctx (qDispName n)

def qAddB (s : QS) (n : String) (bi : Nat) (t : QE) (body : QE) (sig : Bool) : QS :=
  if sig then
    (if !(qInacc n) && qCtxUses s.ctx (qDispName n) then qAddLocal s (qDispName n ++ "._@.c" ++ (if qMd n then "⁂" else "")) bi t
     else qAddLocal s n bi t)
  else qAddLocal s (qBinderName s n body) bi t

def qLastDn (s : QS) : String :=
  match s.ctx with
  | d :: _ => d.dn
  | [] => ""

-- 非原子的證明項（型別的型別是 Prop）：Lean 預設 pp.proofs false，印成 ⋯
def qIsProof (s : QS) (e : QE) : Bool :=
  (let nonAtomic := (match e with
     | QE.app _ _ => true
     | QE.lam _ _ _ _ => true
     | QE.lete _ _ _ _ => true
     | QE.proj _ _ _ => true
     | _ => false);
   nonAtomic && (match qWhnf s (qInfer s (qInfer s e)) with
     | QE.sort l => (match qlSimp l with
       | QL.zero => true
       | _ => false)
     | _ => false))

partial def qStLook (xs : List (String × List (String × String))) (n : String) : Option (List (String × String)) :=
  match xs with
  | [] => none
  | (m, v) :: r => if strEq m n then some v else qStLook r n

-- 是不是結構建構子的完整套用：回傳 (結構名, 欄位, numParams)
def qStructApp (s : QS) (e : QE) : Option (String × (List (String × String) × Nat)) :=
  match qeHead e with
  | QE.cn n _ =>
    (let c := qFind s.env n;
     if c.qok && qCKind c == 6 then
       (match qCtorNums c with
        | [np, nf] => if (qeArgs e).length == np + nf then
            (match qStLook s.env.sts (qCtorInd c) with
             | some fs => some (qCtorInd c, (fs, np))
             | none => none)
          else none
        | _ => none)
     else none)
  | _ => none

partial def qMatLook (xs : List (String × (List Nat × List String))) (n : String) : Option (List Nat × List String) :=
  match xs with
  | [] => none
  | (m, v) :: r => if strEq m n then some v else qMatLook r n

partial def qPiInst (s : QS) (t : QE) (ags : List QE) : QE :=
  match ags with
  | [] => t
  | a :: r => (match qWhnf s t with
    | QE.pi _ _ _ b => qPiInst s (qeInst b 0 a) r
    | _ => t)

-- 數到第 k 個 pi 綁定子之後的本體，同時加入區域變數（名稱用 ns）
partial def qPiOpen (s : QS) (t : QE) (ns : List String) : QS × QE :=
  match ns with
  | [] => (s, t)
  | n :: r => (match qWhnf s t with
    | QE.pi _ bi d b => (let x := s.nx; qPiOpen (qAddLocal s n bi d) (qeInst b 0 (QE.fv x)) r)
    | _ => (s, t))

partial def qCoeLook (cs : List (String × List Nat)) (n : String) : List Nat :=
  match cs with
  | [] => []
  | (m, v) :: r => if strEq m n then v else qCoeLook r n

-- 會印成 ↑x 的套用（當欄位記法或 [i] 的左邊時要加括號）
def qIsCoeApp (s : QS) (e : QE) : Bool :=
  match qeHead e with
  | QE.cn n _ => (match qCoeLook s.env.coes n with
    | [na, _, _] => (qeArgs e).length == na
    | _ => false)
  | _ => false

-- 範圍記法 a...=b 等（名稱 → [左符號, 中符號]，"" 表示沒有那一邊）
def qRangeSyms (n : String) : List String :=
  if strEq n "Std.Rcc.mk" then ["", "...="] else if strEq n "Std.Rco.mk" then ["", "..."]
  else if strEq n "Std.Roc.mk" then ["", "<...="] else if strEq n "Std.Roo.mk" then ["", "<..."]
  else if strEq n "Std.Rci.mk" then ["", "...*"] else if strEq n "Std.Roi.mk" then ["", "<...*"]
  else if strEq n "Std.Ric.mk" then ["*...=", ""] else if strEq n "Std.Rio.mk" then ["*...", ""]
  else if strEq n "Std.Rii.mk" then ["*...*", ""] else []

mutual
-- tuple 的其餘部分：(a, b, c) 是 Prod.mk a (Prod.mk b c)
partial def qPPTup (s : QS) (e : QE) : List QF :=
  (let ags := qeArgs e;
   match qeHead e with
   | QE.cn n _ => if strEq n "Prod.mk" && ags.length == 4 then qPP s (qNth ags 2) 10000 :: qPPTup s (qNth ags 3) else [qPP s e 10000]
   | _ => [qPP s e 10000])

partial def qPP (s : QS) (e : QE) (p : Nat) : QF :=
  (let f := if !s.pprf && qIsProof s e then qfT "⋯" else qPP0 s e p;
   if !(qRm p) && qfIsOpen f then qfParen true f else f)

partial def qPP0 (s : QS) (e : QE) (p0 : Nat) : QF :=
  (let p := qPr p0;
  match e with
  | QE.bv i => qfT ("#" ++ toString i)
  | QE.fv i => qfT (qDispName (qCtxLook s.ctx i).dn)
  | QE.mv i => qfT ("?m." ++ toString i)
  | QE.sort l => qfT (qPPSort (qlSimp l) p)
  | QE.cn n _ =>
    (match qPPUnexp s n [] p with
     | some uf => uf
     | none =>
      (match qWhnf s (qInfer s e) with
       | QE.pi _ bi _ _ => if bi != 0 then qfN (qfT ("@" ++ qCName s n)) else qfT (qCName s n)
       | _ => qfT (qCName s n)))
  | QE.app _ _ => qPPApp s e p
  | QE.lam _ _ _ _ => QF.opn (qfCat [qfT "fun", qfN (qPPLamBs s e), QF.line, qPPLamBody s e])
  | QE.pi _ _ _ _ => qPPPi s e p
  | QE.lit n => qfT (toString n)
  | QE.lstr t => qfT ("\"" ++ t ++ "\"")
  | QE.lete n t v b =>
    (let hv := endsWithS n "⁑";
     let n1 := if hv then strSub n 0 (strLen n - 3) else n;
     let x := s.nx; let s2 := qAddB s n1 0 t b false;
     qfParen (p > 1022) (QF.opn (qfN (qfCat [qfT (if hv then "have" else "let"), QF.line, qfT (qDispName (qLastDn s2)), qfT " :=", QF.line, qPP s v 10000,
       QF.dedent 2 (qfCat [qfT ";", qfT "\n", qPP s2 (qeInst b 0 (QE.fv x)) 10000])]))))
  | QE.proj _ i x => qfN (qfCat [qPP s x 1025, qfT ("." ++ toString (i + 1))]))

-- fun 的綁定子：⏎x⏎y =>
partial def qPPLamBs (s : QS) (e : QE) : QF :=
  match e with
  | QE.lam n bi t b =>
    (let x := s.nx; let s2 := qAddB s n bi t b false;
     let nm := qDispName (qLastDn s2);
     let bd := if bi == 1 then "{" ++ nm ++ "}" else if bi == 2 then "⦃" ++ nm ++ "⦄" else if bi == 3 then "[" ++ nm ++ "]" else nm;
     qfCat [QF.line, (if bi == 3 && qInacc n then qfCat [qfT "[", qPP s t 10000, qfT "]"] else qfT bd), qPPLamBs s2 (qeInst b 0 (QE.fv x))])
  | _ => qfT " =>"

partial def qPPLamBody (s : QS) (e : QE) : QF :=
  match e with
  | QE.lam n bi t b => (let x := s.nx; qPPLamBody (qAddB s n bi t b false) (qeInst b 0 (QE.fv x)))
  | _ => qPP s e 10000

-- 引數：最後一個在最右邊
partial def qPPArgs (s : QS) (ags : List QE) : List QF :=
  match ags with
  | [] => []
  | [a] => [qPP s a 11025]
  | a :: r => qPP s a 1025 :: qPPArgs s r

partial def qPPApp (s : QS) (e : QE) (p : Nat) : QF :=
  (let h := qeHead e;
   let ags := qeArgs e;
   match qNumLit e with
   | some n => qfT (toString n)
   | none => if qIsSciLit e then qfT (qSciStr e) else (match qListLit e with
     | some xs => qfN (qfCat [qfT "[", qfCommas (xs.map (fun x => qPP s x 10000)), qfT "]"])
     | none => (match h with
       | QE.cn n _ =>
         (match qCoeLook s.env.coes n with
          | [na, ci, ty] =>
            if ags.length >= na then
              (let f := qfN (qfCat [qfT (if ty == 0 then "↑" else if ty == 1 then "⇑" else "↥"), qPP s (qNth ags ci) 1025]);
               if ags.length == na then f else qfParen (qPr p > 1024) (qfN (qfLines (f :: qPPArgs s (ags.drop na)))))
            else qPPApp1 s n h ags p
          | _ => qPPApp1 s n h ags p)
       | _ => qfParen (qPr p > 1024) (qfN (qfLines (qPP s h 1024 :: qPPArgs s ags))))))

-- v3.13：使用者記法的 unexpander：符號片段（"" 是引數位置）與 [引數個數, 優先序, (引數位置, 優先序)…]
partial def qNthN (xs : List Nat) (i : Nat) : Nat :=
  match xs.drop i with
  | x :: _ => x
  | [] => 0

partial def qPPUser (s : QS) (syms : List String) (nums : List Nat) (xs : List QE) (k : Nat) (acc : List QF) : List QF :=
  match syms with
  | [] => acc.reverse
  | y :: r =>
    if strEq y "" then
      (let j := qNthN nums (2 + 2 * k);
       let pr := qNthN nums (3 + 2 * k);
       qPPUser s r nums xs (k + 1) (qPP s (qNth xs j) (if r.isEmpty then pr + 10000 else pr) :: acc))
    else qPPUser s r nums xs k (qfT y :: acc)

partial def qUnxLook (us : List (String × (List String × List Nat))) (n : String) : Option (List String × List Nat) :=
  match us.find? (fun q => (match q with | (k, _) => strEq k n)) with
  | some (_, v) => some v
  | none => none

partial def qPPApp1 (s : QS) (n : String) (h : QE) (ags : List QE) (p : Nat) : QF :=
  match (match qUnxLook s.env.unxs n with
    | some (syms, nums) => if ags.length == qPiCount s (qInfer s h) 0 then
        (let xs := qExplArgs ags (qBisGo s (qInfer s h) ags []);
         if xs.length == qNthN nums 0 then some (syms, (nums, xs)) else none)
      else none
    | none => none) with
  | some (syms, (nums, xs)) => qfParen (qPr p > qNthN nums 1) (qfN (qfCat (qPPUser s syms nums xs 0 [])))
  | none => qPPApp2 s n h ags p

partial def qPPApp2 (s : QS) (n : String) (h : QE) (ags : List QE) (p : Nat) : QF :=
         (match qFindNt qNotations n ags.length with
          | some nt => qfParen (qPr p > nt.np) (qfInfix (qPP s (qNth ags nt.ni) nt.nl) nt.nsym (qPP s (qNth ags nt.nj) (nt.nr + 10000)))
          | none =>
            (match qFindPre qPrefixes n ags.length with
             | some pr =>
               (let af := qPP s (qNth ags pr.pi) (pr.parg + 10000);
                let sym := if strEq pr.psym "-" && startsWith (qfFirst af) "-" then "- " else pr.psym;
                qfParen (qPr p > pr.pp || (!(qRm p) && qPr p > pr.parg)) (qfN (qfCat [qfT sym, af])))
             | none =>
              match (match qInfixLook qInfixG n with
                | some v => if ags.length == qPiCount s (qInfer s h) 0 then
                    (let xs := qExplArgs ags (qBisGo s (qInfer s h) ags []);
                     if xs.length == 2 then some (v, xs) else none)
                  else none
                | none => none) with
              | some ((sym, [pr, lp, rp]), [a, b]) => qfParen (qPr p > pr) (qfInfix (qPP s a lp) sym (qPP s b (rp + 10000)))
              | _ =>
              if strEq n "Prod.mk" && ags.length == 4 then qfN (qfCat [qfT "(", qfCommas (qPP s (qNth ags 2) 10000 :: qPPTup s (qNth ags 3)), qfT ")"])
              else qPPConstApp s n h ags p))

-- 欄位記法／[i] 的左邊：↑x 要加括號
partial def qPPLhs (s : QS) (x : QE) : QF :=
  if qIsCoeApp s x then qfParen true (qPP s x 1025) else qPP s x 1025

-- 結構實例的欄位：{ x := a, y := b }，子物件（父結構）攤平
partial def qStFields (s : QS) (fs : List (String × String)) (vs : List QE) : List QF :=
  match fs with
  | [] => []
  | (fnm, par) :: r =>
    (let v := qNth vs 0;
     let rest := qStFields s r (vs.drop 1);
     let flat := (if strEq par "" then none else (match qStructApp s v with
       | some (sn, (fs2, np2)) => if strEq sn par then some (qStFields s fs2 ((qeArgs v).drop np2)) else none
       | none => none));
     match flat with
     | some xs => xs ++ rest
     | none => qfN (qfCat [qfT (fnm ++ " :="), QF.line, qPP s v 10000]) :: rest)

partial def qPPStruct (s : QS) (n : String) (h : QE) (ags : List QE) : Option QF :=
  if !(qRangeSyms n).isEmpty then none else qPPStruct0 s h ags

partial def qPPStruct0 (s : QS) (h : QE) (ags : List QE) : Option QF :=
  match qStructApp s (qeMkApp h ags) with
  | some (sn, (fs, np)) =>
    if s.env.anons.any (fun a => strEq a sn) then
      (let bis := (qBisGo s (qInfer s h) ags []).drop np;
       let vs := ((ags.drop np).zip bis).filter (fun q => (match q with
         | (_, b) => b == 0));
       some (qfN (qfCat [qfT "⟨", qfCommas (vs.map (fun q => (match q with
         | (v, _) => qPP s v 10000))), qfT "⟩"])))
    else
      (let fl := qStFields s fs (ags.drop np);
       if fl.isEmpty then some (qfT "{ }")
       else some (qfN (qfCat [qfT "{", QF.line, qfCommas fl, qfT " }"])))
  | none => none

-- 分支的右邊：跳過 k 個綁定子（不是 lambda 時 eta 展開），回傳 (變數名, 右邊)
partial def qAltRhs (s : QS) (e : QE) (k : Nat) (hs : List String) (acc : List String) : List String × QF :=
  if k == 0 then (acc.reverse, qPP s e 10000)
  else (match e with
    | QE.lam n bi t b =>
      (let x := s.nx;
       let base := qDispName n;
       let s2 := (if k <= hs.length then qAddLocal s (qNth1 hs (hs.length - k)) bi t
         else if acc.any (fun a => strEq a (qDispName (qBinderName s n b))) then qAddLocal s (qFreshIdx s base 1) bi t
         else qAddB s n bi t b false);
       qAltRhs s2 (qeInst b 0 (QE.fv x)) (k - 1) hs (qDispName (qLastDn s2) :: acc))
    | _ => (match qWhnf s (qInfer s e) with
      | QE.pi n bi t _ =>
        (let isUnit := (match qWhnf s t with
           | QE.cn c _ => strEq c "Unit" || strEq c "PUnit"
           | _ => false);
         if isUnit then qAltRhs s (QE.lam n bi t (QE.app e (QE.cn "Unit.unit" QLs.nil))) k hs acc
         else qAltRhs s (QE.lam n bi t (QE.app e (QE.bv 0))) k hs acc)
      | _ => (acc.reverse, qPP s e 10000)))

partial def qPPMatch (s : QS) (n : String) (h : QE) (ags : List QE) (p : Nat) : Option QF :=
  match qMatLook s.env.mats n with
  | some (np :: nd :: alts, hs) =>
    (let ar := np + 1 + nd + alts.length;
     if ags.length < ar then none
     else
       (let ps := ags.take np;
        let discrs := (ags.drop (np + 1)).take nd;
        let altAs := (ags.drop (np + 1 + nd)).take alts.length;
        let ty0 := qPiInst s (qInfer s h) ps;
        -- motive 換成新的區域變數，讓分支型別的本體是 motive p1 … pn
        let mx := s.nx;
        let sM := qAddLocal s "motive" 0 (QE.sort QL.zero);
        let ty1 := (match qWhnf s ty0 with
          | QE.pi _ _ _ b => qPiInst sM (qeInst b 0 (QE.fv mx)) discrs
          | _ => ty0);
        let hns := hs.filter (fun x => !(strEq x ""));
        let altFs := qPPAlts sM ty1 altAs alts hns s;
        let dF := qfCommas ((discrs.zip hs).map (fun q => (match q with
          | (d, hn) => if strEq hn "" then qPP s d 10000 else qfCat [qfT (hn ++ " :"), QF.line, qPP s d 10000])));
        let mf := QF.opn (qfN (qfCat [qfT "match", QF.line, dF, qfT " with", QF.dedent 2 (qfCat altFs)]));
        if ags.length == ar then some (qfParen (qPr p > 1022) mf)
        else some (qfParen (qPr p > 1024) (qfN (qfLines (qfParen true mf :: qPPArgs s (ags.drop ar)))))))
  | _ => none

-- 每個分支：| pats => rhs（模式來自 matcher 型別中分支綁定子的型別）
partial def qPPAlts (sM : QS) (ty : QE) (altAs : List QE) (ks : List Nat) (hns : List String) (s : QS) : List QF :=
  match altAs with
  | [] => []
  | a :: r => (match ks with
    | k :: kr => (match qWhnf sM ty with
      | QE.pi _ _ at0 b =>
        (let rr := qAltRhs s a k hns [];
         let names := (match rr with
           | (ns, _) => ns);
         let rhs := (match rr with
           | (_, f) => f);
         let op := qPiOpen s at0 names;
         let pats := (match op with
           | (s2, body) => (qeArgs body).map (fun x => qPP s2 x 10000));
         qfCat [qfT "\n", qfT "|", QF.line, QF.nest 2 (qfCat [qfCommas pats, qfT " =>", QF.line, rhs])] ::
           qPPAlts sM (qeInst b 0 a) r kr hns s)
      | _ => [])
    | [] => [])

partial def qPPConstApp (s : QS) (n : String) (h : QE) (ags : List QE) (p : Nat) : QF :=
  match qPPMatch s n h ags p with
  | some f => f
  | none =>
  match qPPStruct s n h ags with
  | some f => f
  | none =>
  (let bis0 := qBisGo s (qInfer s h) ags [];
   let msk := qOptMask s (qInfer s h) ags;
   let kept := (qDropOpt (ags.zip (bis0.zip msk)).reverse).reverse;
   let ags := kept.map (fun q => (match q with
     | (a, _) => a));
   let bis := qBisGo s (qInfer s h) ags [];
   let fieldOk := !(qMotiveFirst s (qInfer s h) (ags.length + 1)) && qCKind (qFind s.env n) != 2;
   if qLast bis != 0 then qfParen (p > 1024) (qfN (qfLines (qfN (qfT ("@" ++ qCName s n)) :: qPPArgs s ags)))
   else
     (let xs := qExplArgs ags bis;
      match qPPUnexp s n xs p with
      | some uf => uf
      | none =>
      match xs with
      | [] => qfT (qCName s n)
      | x :: rest =>
        (let tn := (match qeHead (qWhnfCore s (qeIM s (qInfer s x))) with
           | QE.cn m _ => m
           | _ => "");
         let isNum := (match qNumLit x with
           | some _ => true
           | none => false) || qIsSciLit x || (match qeHead x with
           | QE.mv _ => true
           | _ => false);
         if fieldOk && !(strEq (qPrefix n) "") && strEq (qPrefix n) tn && !isNum then
           (let fld := qfN (qfCat [qPPLhs s x, qfT ("." ++ qLastComp n)]);
            if rest.isEmpty then fld else qfParen (p > 1024) (qfN (qfLines (fld :: qPPArgs s rest))))
         else qfParen (p > 1024) (qfN (qfLines (qfT (qCName s n) :: qPPArgs s xs))))))

-- if c then t else e 的排版：
-- ppRealGroup(ppRealFill(ppIndent("if " c " then") ppSpace t) ppDedent(ppSpace) ppRealFill("else " e))
partial def qPPIf (hdr : List QF) (t : QF) (e : QF) (p : Nat) : QF :=
  qfParen (qPr p > 1022) (QF.opn (qfN (QF.group (qfCat [QF.group (qfCat [QF.nest 2 (qfCat hdr), QF.line, t]) true,
    QF.dedent 2 QF.line, QF.group (qfCat [qfT "else", QF.line, e]) true]) false)))

-- ∃ x y, p：連續的 Exists fun 併在一起（lam 是 Exists 的述詞）
partial def qPPExists (s : QS) (lam : QE) (acc : List String) (p : Nat) : QF :=
  match lam with
  | QE.lam n bi t b =>
    (let x := s.nx; let s2 := qAddB s n bi t b false;
     let acc2 := qDispName (qLastDn s2) :: acc;
     let body := qeInst b 0 (QE.fv x);
     let inner := (match qeHead body with
       | QE.cn c _ => if strEq c "Exists" && (qeArgs body).length == 2 then
           (match qNth (qeArgs body) 1 with
            | QE.lam _ _ _ _ => some (qNth (qeArgs body) 1)
            | _ => none)
         else none
       | _ => none);
     match inner with
     | some l2 => qPPExists s2 l2 acc2 p
     | none => qfParen (qPr p > 1022) (QF.opn (qfN (qfCat [qfT "∃", QF.line, qfLines (acc2.reverse.map qfT), qfT ",", QF.line, qPP s2 body 10000]))))
  | _ => qfT "?"

-- app_unexpander：用明確引數改寫成記法
partial def qPPUnexp (s : QS) (n : String) (xs : List QE) (p : Nat) : Option QF :=
  (let k := xs.length;
   if (strEq n "ite" || strEq n "cond") && k == 3 then
     some (qPPIf [qfT (if strEq n "ite" then "if" else "bif"), QF.line, qPP s (qNth xs 0) 10000, qfT " then"]
       (qPP s (qNth xs 1) 10000) (qPP s (qNth xs 2) 10000) p)
   else if strEq n "dite" && k == 3 then
     (match qNth xs 1 with
      | QE.lam hn hbi ht hb => (match qNth xs 2 with
        | QE.lam _ ebi et eb =>
          (let x := s.nx; let s2 := qAddB s hn hbi ht hb false;
           let hnm := qDispName (qLastDn s2);
           let y := s.nx; let s3 := qAddLocal s hnm ebi et;
           some (qPPIf [qfT "if", QF.line, qfT hnm, qfT " :", QF.line, qPP s (qNth xs 0) 10000, qfT " then"]
             (qPP s2 (qeInst hb 0 (QE.fv x)) 10000) (qPP s3 (qeInst eb 0 (QE.fv y)) 10000) p))
        | _ => none)
      | _ => none)
   else if strEq n "GetElem.getElem" && k == 3 then
     some (qfN (qfCat [qPPLhs s (qNth xs 0), qfT "[", qPP s (qNth xs 1) 10000, qfT "]"]))
   else if strEq n "GetElem?.getElem?" && k == 2 then
     some (qfN (qfCat [qPPLhs s (qNth xs 0), qfT "[", qPP s (qNth xs 1) 10000, qfT "]?"]))
   else if strEq n "GetElem?.getElem!" && k == 2 then
     some (qfN (qfCat [qPPLhs s (qNth xs 0), qfT "[", qPP s (qNth xs 1) 10000, qfT "]!"]))
   else if strEq n "Exists" && k == 1 then
     (match qNth xs 0 with
      | QE.lam _ _ _ _ => some (qPPExists s (qNth xs 0) [] p)
      | _ => none)
   else if strEq n "Subtype" && k == 1 then
     (match qNth xs 0 with
      | QE.lam bn bbi bt bb =>
        (let x := s.nx; let s2 := qAddB s bn bbi bt bb false;
         some (qfN (qfCat [qfT "{ ", qfT (qDispName (qLastDn s2)), qfT " //", QF.line, qPP s2 (qeInst bb 0 (QE.fv x)) 10000, qfT " }"])))
      | _ => none)
   else if !(qRangeSyms n).isEmpty then
     (match qRangeSyms n with
      | [pre, mid] =>
        if strEq pre "" then
          (if k == 2 then some (qfParen (qPr p > 51) (qfN (qfCat [qPP s (qNth xs 0) 52, qfT mid, qPP s (qNth xs 1) 10052])))
           else if k == 1 then some (qfParen (qPr p > 51) (qfN (qfCat [qPP s (qNth xs 0) 52, qfT mid])))
           else none)
        else if k == 1 then some (qfParen (!(qRm p) && qPr p > 52) (qfN (qfCat [qfT pre, qPP s (qNth xs 0) 10052])))
        else if k == 0 then some (qfT pre) else none
      | _ => none)
   else if strEq n "Unit.unit" && k == 0 then some (qfT "()")
   else if strEq n "Char.ofNat" && k == 1 then
     (match qNumLit (qNth xs 0) with
      | some c => some (qfT (qCharQuote c))
      | none => none)
   else if strEq n "BitVec.ofNat" && k == 2 then
     (match qNumLit (qNth xs 1) with
      | some c => some (qfN (qfCat [qfT (toString c ++ "#"), qPP s (qNth xs 0) 1025]))
      | none => none)
   else if strEq n "Inv.inv" && k == 1 then some (qfN (qfCat [qPP s (qNth xs 0) 1025, qfT "⁻¹"]))
   else if strEq n "Array.empty" && k == 0 then some (qfT "#[]")
   else if strEq n "List.toArray" && k == 1 then
     (match qListLit (qNth xs 0) with
      | some ys => some (qfN (qfCat [qfT "#[", qfCommas (ys.map (fun y => qPP s y 10000)), qfT "]"]))
      | none => none)
   else if (strEq n "Eq.ndrec" || strEq n "Eq.rec") && k == 2 then
     some (qfParen (qPr p > 75) (qfInfix (qPP s (qNth xs 1) 76) "▸" (qPP s (qNth xs 0) 10075)))
   else none)

-- 綁定子群：(x y : A)、{x : A}、[A]；ppGroup 是 fill (nest 2 …)
partial def qBdF (bi : Nat) (ns : List String) (ty : QF) : QF :=
  (let names := qfLines (ns.map qfT);
   if bi == 3 then (match ns with
     | [x] => if qInacc x then qfN (qfCat [qfT "[", ty, qfT "]"]) else qfN (qfCat [qfT ("[" ++ x ++ " :"), QF.line, ty, qfT "]"])
     | _ => qfN (qfCat [qfT "[", ty, qfT "]"]))
   else
     (let op := if bi == 1 then "{" else if bi == 2 then "⦃" else "(";
      let cl := if bi == 1 then "}" else if bi == 2 then "⦄" else ")";
      qfN (qfCat [qfT op, names, qfT " :", QF.line, ty, qfT cl])))

-- 同 binderInfo、同型別、都是依值（或非明確）的連續綁定子併成一群
partial def qGroup (s : QS) (e : QE) (bi : Nat) (t : QE) (ns : List String) (sig : Bool) : QGR :=
  match e with
  | QE.pi n bj u b =>
    if bj == bi && qeEqS u t && qMd n == (match ns with
        | m :: _ => qMd m
        | [] => false) && bj != 3 && (qeHasBv b 0 || bj != 0 || sig) && !(sig && qSigInacc s n && !(qeHasBv b 0)) then
      (let x := s.nx; let s2 := qAddB s n bj u b sig;
       qGroup s2 (qeInst b 0 (QE.fv x)) bi t (qLastDn s2 :: ns) sig)
    else QGR.mk (qBdF bi (ns.reverse.map qDispName) (qBdTy s t sig bi)) e s
  | _ => QGR.mk (qBdF bi (ns.reverse.map qDispName) (qBdTy s t sig bi)) e s

-- 簽名裡的 optParam：(x : T := d)
partial def qBdTy (s : QS) (t : QE) (sig : Bool) (bi : Nat) : QF :=
  match (if sig && bi == 0 then qOptDef t else none) with
  | some d => (match t with
    | QE.app (QE.app _ ty) _ => qfCat [qPP s ty 10000, qfT " :=", QF.line, qPP s d 10000]
    | _ => qPP s t 10000)
  | none => qPP s t 10000

-- ∀ 的綁定子：連續的依值或非明確綁定子
-- 型別 t 本身是命題（t : Prop）
partial def qIsPropTy (s : QS) (t : QE) : Bool :=
  match qWhnf s (qInfer s t) with
  | QE.sort l => (match qlNorm (qlIMS s l) with
    | QL.zero => true
    | _ => false)
  | _ => false

partial def qForallBs (s : QS) (e : QE) (acc : List QF) : QGR :=
  match e with
  | QE.pi n bi t b =>
    if qeHasBv b 0 || bi != 0 || !(qIsPropTy s t) then
      (let x := s.nx; let s2 := qAddB s n bi t b false;
       let g := qGroup s2 (qeInst b 0 (QE.fv x)) bi t [if bi == 3 && qInacc n then "x._@.i" else qLastDn s2] false;
       qForallBs g.gs g.ge (g.gf :: acc))
    else QGR.mk (qfLines acc.reverse) e s
  | _ => QGR.mk (qfLines acc.reverse) e s

partial def qPPPi (s : QS) (e : QE) (p : Nat) : QF :=
  match e with
  | QE.pi n bi t b =>
    (let isProp := (match qWhnf s (qInfer s e) with
       | QE.sort l => (match qlNorm (qlIMS s l) with
         | QL.zero => true
         | _ => false)
       | _ => false);
     if !(qeHasBv b 0) && bi == 0 && (!isProp || qIsPropTy s t) then
       (let x := s.nx; let s2 := qAddLocal s n bi t;
        qfParen (p > 25) (qfInfix (qPP s t 26) "→" (qPP s2 (qeInst b 0 (QE.fv x)) 10025)))
     else if isProp then
       (let g := qForallBs s e [];
        qfParen (p > 1022) (QF.opn (qfN (qfCat [qfT "∀", QF.line, g.gf, qfT ",", QF.line, qPP g.gs g.ge 10000]))))
     else
       (let x := s.nx; let s2 := qAddB s n bi t b false;
        let g := qGroup s2 (qeInst b 0 (QE.fv x)) bi t [if bi == 3 && qInacc n then "x._@.i" else qLastDn s2] false;
        qfParen (p > 25) (qfInfix g.gf "→" (qPP g.gs g.ge 10025))))
  | _ => qPP s e p
end

-- 最外層：categoryFormatter 一定包一層 fill (nest 2 …)
def qPPTop (s : QS) (e : QE) : QF := (let f := qPP0 s e 10000; if qfIsNode f then f else qfN f)

-- 簽名：名稱.{u, v} 綁定子 : 型別
partial def qSigBs (s : QS) (e : QE) (acc : List QF) : QGR :=
  match e with
  | QE.pi n bi t b =>
    if qSigInacc s n && bi != 3 && !(qeHasBv b 0) then QGR.mk (qfCat (acc.reverse.map (fun x => QF.cat QF.line x))) e s
    else
      (let x := s.nx; let s2 := qAddB s n bi t b true;
       let g := qGroup s2 (qeInst b 0 (QE.fv x)) bi t [qLastDn s2] true;
       qSigBs g.gs g.ge (g.gf :: acc))
  | _ => QGR.mk (qfCat (acc.reverse.map (fun x => QF.cat QF.line x))) e s

def qPPSig (s : QS) (n : String) : String :=
  (let c := qFind s.env n;
   let lps := qCLps c;
   let g := qSigBs s (qCType c) [];
   let nm := if lps.isEmpty then qfT n else qfN (qfCat [qfT (n ++ ".{"), qfCommas (lps.map qfT), qfT "}"]);
   qfPretty (qfN (qfCat [nm, g.gf, qfT " :", QF.line, qPPTop g.gs g.ge])) 120)

-- ---- #check ----
partial def qGenLvls (s : QS) (ms : List Nat) (i : Nat) : QS :=
  match ms with
  | [] => s
  | m :: r => qGenLvls { s with lasg := (m, QL.param ("u_" ++ toString i)) :: s.lasg } r (i + 1)

def qIsIdent (x : QX) : String :=
  match x with
  | QX.id n b => if b then "" else n
  | _ => ""

-- 詞法分析前：∧ ∨ ¬ ≠ 換成 #check 專用的符號（lean0 的詞法把它們當成 && || ! !=），運算子前後加空白
def qCheckPre (src : String) : String :=
  (let r0 := (((((((src.replace "<<<" " ⁅shl⁆ ").replace ">>>" " ⁅shr⁆ ").replace "<$>" " ⁅fmap⁆ ").replace ">>=" " ⁅bind⁆ ").replace "|||" " ⁅bor⁆ ").replace "&&&" " ⁅band⁆ ").replace "^^^" " ⁅bxor⁆ ");
   let r1 := ((((r0.replace "∧" " ⋀ ").replace "∨" " ⋁ ").replace "¬" " ⌐ ").replace "≠" " ≭ ");
   ((((((r1.replace "∘" " ∘ ").replace "∣" " ∣ ").replace "∈" " ∈ ").replace "↔" " ↔ ").replace "•" " • ").replace "×" " × "))

def qCheckOne (s0 : QS) (src : String) : String :=
  (let p := qpTerm (lexFrom (qCheckPre src) 0);
   let nm := qIsIdent p.px;
   if !(strEq nm "") && (qFind s0.env (qResolve s0.env nm)).qok && (match qCtxName s0.ctx nm with | some _ => false | none => true) then
     qPPSig s0 (qResolve s0.env nm)
   else if !(isEof (tokOf p.pr)) then "錯誤: 無法剖析 " ++ qTokStr (tokOf p.pr)
   else
     (let r0 := qElab s0 p.px none;
      let r := QER.mk r0.ee r0.et (qSynthFinal r0.es);
      if !(strEq r.es.err "") then "錯誤: " ++ r.es.err
      else
        (let e1 := qeIM r.es r.ee;
         let t1 := qeIM r.es (qInfer r.es e1);
         let s2 := qGenLvls r.es (qEMvs t1 (qEMvs e1 [])) 1;
         let e := qeIM s2 e1;
         let t := qeIM s2 t1;
         qfPretty (qfCat [qPPTop { s2 with pprf := qIsProof s2 e } e, qfT " : ", qPPTop s2 t]) 120)))

-- ---- v3.10：命令 ----
-- 檔案切成命令：第 0 欄開頭、不是註解的行開始一個新命令，縮排的行接在前一個命令後面
partial def qCmdSplit (ls : List String) (cur : String) (inBlk : Bool) (acc : List String) : List String :=
  match ls with
  | [] => (if strEq cur "" then acc else cur :: acc).reverse
  | l :: r =>
    if inBlk then qCmdSplit r cur ((l.splitOn "-/").length < 2) acc
    else if startsWith l "/-" then qCmdSplit r cur ((l.splitOn "-/").length < 2) acc
    else if startsWith l "--" || strEq l "" then qCmdSplit r cur false acc
    else if startsWith l " " || startsWith l "\t" then qCmdSplit r (if strEq cur "" then "" else cur ++ "\n" ++ l) false acc
    else qCmdSplit r l false (if strEq cur "" then acc else cur :: acc)

def qFreshS (env : QEnv) : QS := QS.mk env [] [] [] [] 1 "" [] 0 false 0 0 [] false "" false 1 []

-- section／namespace 的堆疊：進入前的 namespace、open、universe、variable
structure QSc where
  sns : Bool
  sname : String
  scns : String
  sopens : List String
  sunivs : List String
  svars : List QBd
  deriving Inhabited

structure QCO where
  ost : QS
  ostr : String
  ovars : List QBd
  ostk : List QSc
  deriving Inhabited

-- 項裡出現的名稱（不管遮蔽）
mutual
partial def qxIds (x : QX) (acc : List String) : List String :=
  match x with
  | QX.id n _ => n :: (match n.splitOn "." with
    | h :: _ :: _ => h :: acc
    | _ => acc)
  | QX.app f a => qxIds a (qxIds f acc)
  | QX.fn _ _ t b => qxIds b (qxIds t acc)
  | QX.pi _ _ t b => qxIds b (qxIds t acc)
  | QX.ascr e t => qxIds t (qxIds e acc)
  | QX.dot e _ => qxIds e acc
  | QX.bop _ _ a b => qxIds b (qxIds a acc)
  | QX.uop _ a => qxIds a acc
  | QX.lt _ t v b => qxIds b (qxIds v (qxIds t acc))
  | QX.mt ds al => qxIdsAl al ((qxsL ds).foldl (fun a d => qxIds d a) acc)
  | _ => acc

partial def qxIdsAl (al : QAl) (acc : List String) : List String :=
  match al with
  | QAl.nil => acc
  | QAl.cons _ r rest => qxIdsAl rest (qxIds r acc)
end

def qMem (xs : List String) (x : String) : Bool := xs.any (fun y => strEq x y)

-- 用到的 variable：名稱出現在宣告裡，或出現在已納入的 variable 的型別裡；instance 參數的型別提到的 variable 全部納入時也納入
partial def qVarsUsed (vs : List QBd) (used : List String) : List String :=
  (let more := vs.foldl (fun acc d => if qMem acc d.bn then (qxIds d.bt []).foldl (fun a n => if qMem a n then a else n :: a) acc else acc) used;
   if more.length == used.length then used else qVarsUsed vs more)

def qPickVars (vs : List QBd) (ids : List String) : List QBd :=
  (let used := qVarsUsed vs (ids.foldl (fun a n => if qMem a n then a else n :: a) []);
   let names := vs.map (fun d => d.bn);
   vs.filter (fun d => qMem used d.bn || (d.bb == 3 &&
     (let ms := (qxIds d.bt []).filter (fun n => qMem names n);
      !ms.isEmpty && ms.all (fun n => qMem used n)))))

def qFullName (env : QEnv) (n : String) : String :=
  if strEq env.cns "" then n else if startsWith n "_root_." then strSub n 7 (strLen n) else env.cns ++ "." ++ n

-- level 參數的順序：universe 宣告過的（依宣告順序）在前，其餘依出現順序
def qOrderLps (univs : List String) (used : List String) : List String :=
  univs.filter (fun u => qMem used u) ++ used.filter (fun u => !(qMem univs u))

-- def／theorem／abbrev／example：標頭（binders : 型別）與值一起 elaborate，加進環境
-- ---- Lean 的 Meta.letToHave：本體不必展開 x 就能通過型別檢查的 let 改成 have ----
-- 檢查 e 的型別是否正確（區域變數沒有值，所以 let x 不會被展開；內層的 let 直接代入）
mutual
partial def qChk (s : QS) (e : QE) : Bool :=
  match e with
  | QE.app _ _ =>
    (let h := qeHead e; let args := qeArgs e;
     qChk s h && args.all (fun a => qChk s a) && qChkArgs s (qInfer s h) args)
  | QE.lam n bi t b => qChk s t && (let x := s.nx; qChk (qAddLocal s n bi t) (qeInst b 0 (QE.fv x)))
  | QE.pi n bi t b => qChk s t && (let x := s.nx; qChk (qAddLocal s n bi t) (qeInst b 0 (QE.fv x)))
  | QE.lete _ t v b => qChk s t && qChk s v && qDefEqRO s (qInfer s v) t && qChk s (qeInst b 0 v)
  | QE.proj _ _ x => qChk s x
  | _ => true

partial def qChkArgs (s : QS) (fty : QE) (args : List QE) : Bool :=
  match args with
  | [] => true
  | a :: r => (match qWhnf s fty with
    | QE.pi _ _ d b => qDefEqRO s (qInfer s a) d && qChkArgs s (qeInstB b 0 a) r
    | _ => false)
end

def qHaveNm (n : String) : String := if endsWithS n "⁑" then n else n ++ "⁑"

partial def qL2H (s : QS) (e : QE) : QE :=
  match e with
  | QE.lete n t v b =>
    (let x := s.nx;
     let s2 := qAddLocal s (if endsWithS n "⁑" then strSub n 0 (strLen n - 3) else n) 0 t;
     let bi := qeInst b 0 (QE.fv x);
     let nd := qChk s2 bi;
     QE.lete (if nd then qHaveNm n else n) t (qL2H s v) (qeAbst (qL2H s2 bi) x 0))
  | QE.lam n bi t b => (let x := s.nx; let s2 := qAddLocal s n bi t; QE.lam n bi (qL2H s t) (qeAbst (qL2H s2 (qeInst b 0 (QE.fv x))) x 0))
  | QE.pi n bi t b => (let x := s.nx; let s2 := qAddLocal s n bi t; QE.pi n bi (qL2H s t) (qeAbst (qL2H s2 (qeInst b 0 (QE.fv x))) x 0))
  | QE.app f a => QE.app (qL2H s f) (qL2H s a)
  | QE.proj n i x => QE.proj n i (qL2H s x)
  | _ => e

partial def qeHasLet (e : QE) : Bool :=
  match e with
  | QE.lete _ _ _ _ => true
  | QE.app f a => qeHasLet f || qeHasLet a
  | QE.lam _ _ t b => qeHasLet t || qeHasLet b
  | QE.pi _ _ t b => qeHasLet t || qeHasLet b
  | QE.proj _ _ x => qeHasLet x
  | _ => false

def qLetToHave (s : QS) (e : QE) : QE := if qeHasLet e then qL2H s e else e

-- ---- v3.12：結構遞迴（照真 Lean 的 Elab.PreDefinition.Structural）----
-- def f 的值裡呼叫了 f 自己時，產生 f._f（abbrev，對 below 的轉換）、f := I.brecOn … (f._f 固定參數)、
-- f._unsafe_rec（opaque、partial，執行用）、f._sunfold（smart unfolding 的 mdata 標記），以及 recExt、eqnInfoExt。

partial def qeHasCn (e : QE) (nm : String) : Bool :=
  match e with
  | QE.cn n _ => strEq n nm
  | QE.app f a => qeHasCn f nm || qeHasCn a nm
  | QE.lam _ _ t b => qeHasCn t nm || qeHasCn b nm
  | QE.pi _ _ t b => qeHasCn t nm || qeHasCn b nm
  | QE.lete _ t v b => qeHasCn t nm || qeHasCn v nm || qeHasCn b nm
  | QE.proj _ _ x => qeHasCn x nm
  | _ => false

-- 常數 nm 換成 r（宇宙參數換成 ls）
partial def qeRenCn (e : QE) (nm : String) (r : String) (ls : QLs) : QE :=
  match e with
  | QE.cn n _ => if strEq n nm then QE.cn r ls else e
  | QE.app f a => QE.app (qeRenCn f nm r ls) (qeRenCn a nm r ls)
  | QE.lam n bi t b => QE.lam n bi (qeRenCn t nm r ls) (qeRenCn b nm r ls)
  | QE.pi n bi t b => QE.pi n bi (qeRenCn t nm r ls) (qeRenCn b nm r ls)
  | QE.lete n t v b => QE.lete n (qeRenCn t nm r ls) (qeRenCn v nm r ls) (qeRenCn b nm r ls)
  | QE.proj s i x => QE.proj s i (qeRenCn x nm r ls)
  | _ => e

-- 有沒有指向 e 外面的 bound variable（k = e 裡已經跨過的綁定子數）
partial def qeLoose (e : QE) (k : Nat) : Bool :=
  match e with
  | QE.bv i => i >= k
  | QE.app f a => qeLoose f k || qeLoose a k
  | QE.lam _ _ t b => qeLoose t k || qeLoose b (k + 1)
  | QE.pi _ _ t b => qeLoose t k || qeLoose b (k + 1)
  | QE.lete _ t v b => qeLoose t k || qeLoose v k || qeLoose b (k + 1)
  | QE.proj _ _ x => qeLoose x k
  | _ => false

partial def qsrNthE (xs : List QE) (i : Nat) : Option QE :=
  match xs with
  | [] => none
  | x :: r => if i == 0 then some x else qsrNthE r (i - 1)

partial def qsrNthB (xs : List Bool) (i : Nat) : Bool :=
  match xs with
  | [] => false
  | x :: r => if i == 0 then x else qsrNthB r (i - 1)

partial def qsrNthD (xs : List QD) (i : Nat) : QD :=
  match xs with
  | [] => QD.mk 0 "" 0 (QE.sort QL.zero)
  | x :: r => if i == 0 then x else qsrNthD r (i - 1)

-- e 裡有沒有 nm 的呼叫，第 pos 個引數含有鬆散的 bound variable（Lean 的 recArgHasLooseBVarsAt）
partial def qRecArgLoose (e : QE) (nm : String) (pos : Nat) : Bool :=
  (let hit := (match qeHead e with
     | QE.cn n _ => strEq n nm && (match qsrNthE (qeArgs e) pos with
       | some a => qeLoose a 0
       | none => false)
     | _ => false);
   hit || (match e with
     | QE.app f a => qRecArgLoose f nm pos || qRecArgLoose a nm pos
     | QE.lam _ _ t b => qRecArgLoose t nm pos || qRecArgLoose b nm pos
     | QE.pi _ _ t b => qRecArgLoose t nm pos || qRecArgLoose b nm pos
     | QE.lete _ t v b => qRecArgLoose t nm pos || qRecArgLoose v nm pos || qRecArgLoose b nm pos
     | QE.proj _ _ x => qRecArgLoose x nm pos
     | _ => false))

-- 所有遞迴呼叫的引數（只看整條 app 鏈）
partial def qRecCalls (e : QE) (nm : String) (acc : List (List QE)) : List (List QE) :=
  match e with
  | QE.app _ _ =>
    (let h := qeHead e;
     let as := qeArgs e;
     let acc1 := (match h with
       | QE.cn n _ => if strEq n nm then as :: acc else acc
       | _ => qRecCalls h nm acc);
     as.foldl (fun a x => qRecCalls x nm a) acc1)
  | QE.lam _ _ t b => qRecCalls b nm (qRecCalls t nm acc)
  | QE.pi _ _ t b => qRecCalls b nm (qRecCalls t nm acc)
  | QE.lete _ t v b => qRecCalls b nm (qRecCalls v nm (qRecCalls t nm acc))
  | QE.proj _ _ x => qRecCalls x nm acc
  | QE.cn n _ => if strEq n nm then [] :: acc else acc
  | _ => acc

def qSrAddFv (s : QS) (n : String) (bi : Nat) (t : QE) : QS :=
  { s with ctx := QD.mk s.nx n bi t :: s.ctx, nx := s.nx + 1 }

structure QOp where
  ods : List QD
  obody : QE
  ost : QS
  deriving Inhabited

-- 打開最多 k 個 λ（變成 fvar）
partial def qSrOpenN (s : QS) (e : QE) (k : Nat) (ds : List QD) : QOp :=
  if k == 0 then QOp.mk ds e s
  else
    (match e with
     | QE.lam n bi t b => qSrOpenN (qSrAddFv s n bi t) (qeInst b 0 (QE.fv s.nx)) (k - 1) (ds ++ [QD.mk s.nx n bi t])
     | _ => QOp.mk ds e s)

partial def qSrOpenPiN (s : QS) (e : QE) (k : Nat) (ds : List QD) : QOp :=
  if k == 0 then QOp.mk ds e s
  else
    (match e with
     | QE.pi n bi t b => qSrOpenPiN (qSrAddFv s n bi t) (qeInst b 0 (QE.fv s.nx)) (k - 1) (ds ++ [QD.mk s.nx n bi t])
     | _ => QOp.mk ds e s)

-- pi 型別依序代入引數
partial def qSrInstPis (t : QE) (xs : List QE) : Option QE :=
  match xs with
  | [] => some t
  | x :: r => (match t with
    | QE.pi _ _ _ b => qSrInstPis (qeInst b 0 x) r
    | _ => none)

-- matcher 的資訊（[numParams, numDiscrs, 各分支參數個數…]）
partial def qSrMat (ms : List (String × (List Nat × List String))) (n : String) : List Nat :=
  match ms with
  | [] => []
  | m :: r => (match m with
    | (k, (ks, _)) => if strEq k n then ks else qSrMat r n)

structure QSrC where
  snm : String
  sn : Nat
  sfx : List Bool
  srp : Nat
  snp : Nat
  deriving Inhabited

structure QSrR where
  re : QE
  rs : QS
  deriving Inhabited

structure QSrL where
  rl : List QE
  rls : QS
  deriving Inhabited

def qSrEq (s : QS) (a : QE) (b : QE) : Bool := qeEqS a b || (qDefEq s a b).ok

-- searchPProd：在 below 的 PProd 字典裡找 C recArg
partial def qSrSearch (s : QS) (c : Nat) (e : QE) (f : QE) (arg : QE) : Option QE :=
  (let w := qWhnf s e;
   let as := qeArgs w;
   match qeHead w with
   | QE.cn n _ =>
     if strEq n "PProd" then
       (match as with
        | [d1, d2] => (match qSrSearch s c d1 (QE.proj "PProd" 0 f) arg with
          | some r => some r
          | none => qSrSearch s c d2 (QE.proj "PProd" 1 f) arg)
        | _ => none)
     else none
   | QE.fv i => if i == c then (match as.reverse with
       | a :: _ => if qSrEq s a arg then some f else none
       | [] => none) else none
   | _ => none)

-- toBelow：遞迴呼叫的主引數 ra 對應到 below（bl）的哪個投影
def qSrToBelow (s : QS) (c : QSrC) (bl : QE) (ra : QE) : Option QE :=
  match bl with
  | QE.fv i =>
    (let bt := (qCtxLook s.ctx i).dty;
     let as := qeArgs bt;
     let cid := s.nx;
     let s1 := qSrAddFv s "C" 0 (QE.sort QL.zero);
     qSrSearch s1 cid (qeMkApp (qeHead bt) (as.take c.snp ++ [QE.fv cid] ++ as.drop (c.snp + 1))) bl ra)
  | _ => none

-- 遞迴呼叫要傳給 below 投影的引數：去掉固定參數與主引數
partial def qSrRest (c : QSrC) (as : List QE) (i : Nat) : List QE :=
  match as with
  | [] => []
  | a :: r =>
    (let keep := if i < c.sn then !(qsrNthB c.sfx i) && i != c.srp else true;
     if keep then a :: qSrRest c r (i + 1) else qSrRest c r (i + 1))

def qSrAbs1 (acc : QE) (p : QE × QD) : QE :=
  match p with
  | (QE.fv j, m) => qReplFv acc j (QE.fv m.did)
  | _ => acc

partial def qSrPiTail (t : QE) : QE :=
  match t with
  | QE.pi _ _ _ b => qSrPiTail b
  | _ => t

partial def qSrIdx (xs : List String) (p : String) (i : Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: r => if strEq x p then some i else qSrIdx r p (i + 1)

-- matcher 的 motive 用哪個宇宙參數（Prop 的 matcher 沒有）：第 k 個綁定子（motive）型別的 Sort
partial def qSrUElim (t : QE) (k : Nat) (lps : List String) : Option Nat :=
  match t with
  | QE.pi _ _ d b =>
    if k == 0 then (match qSrPiTail d with
      | QE.sort l => (match l with
        | QL.param p => qSrIdx lps p 0
        | _ => none)
      | _ => none)
    else qSrUElim b (k - 1) lps
  | _ => none

partial def qSrSetL (ls : List QL) (p : Nat) (l : QL) : List QL :=
  match ls with
  | [] => []
  | x :: r => if p == 0 then l :: r else x :: qSrSetL r (p - 1) l

def qSrMd (k : String) (e : QE) : QE := QE.app (QE.cn ("‹md›" ++ k) QLs.nil) e

mutual
-- replaceRecApps：把遞迴呼叫換成 below 的投影
partial def qSrLoop (c : QSrC) (s : QS) (bl : QE) (e : QE) : QSrR :=
  if !(qeHasCn e c.snm) then QSrR.mk e s
  else
    (match e with
     | QE.lam n bi t b =>
       (let r1 := qSrLoop c s bl t;
        let i := r1.rs.nx;
        let r2 := qSrLoop c (qSrAddFv r1.rs n bi r1.re) bl (qeInst b 0 (QE.fv i));
        QSrR.mk (QE.lam n bi r1.re (qeAbst r2.re i 0)) r2.rs)
     | QE.pi n bi t b =>
       (let r1 := qSrLoop c s bl t;
        let i := r1.rs.nx;
        let r2 := qSrLoop c (qSrAddFv r1.rs n bi r1.re) bl (qeInst b 0 (QE.fv i));
        QSrR.mk (QE.pi n bi r1.re (qeAbst r2.re i 0)) r2.rs)
     | QE.lete n t v b =>
       (let r1 := qSrLoop c s bl t;
        let r2 := qSrLoop c r1.rs bl v;
        let i := r2.rs.nx;
        let r3 := qSrLoop c (qSrAddFv r2.rs n 0 r1.re) bl (qeInst b 0 (QE.fv i));
        QSrR.mk (QE.lete n r1.re r2.re (qeAbst r3.re i 0)) r3.rs)
     | QE.proj sn i x => (let r := qSrLoop c s bl x; QSrR.mk (QE.proj sn i r.re) r.rs)
     | QE.app _ _ => qSrApp c s bl e
     | _ => QSrR.mk e (qErr s "遞迴函式沒有套用引數"))

partial def qSrLoopL (c : QSrC) (s : QS) (bl : QE) (es : List QE) : QSrL :=
  match es with
  | [] => QSrL.mk [] s
  | x :: r => (let a := qSrLoop c s bl x; let b := qSrLoopL c a.rs bl r; QSrL.mk (a.re :: b.rl) b.rls)

partial def qSrProc (c : QSrC) (s : QS) (bl : QE) (h : QE) (as : List QE) : QSrR :=
  match h with
  | QE.cn n _ =>
    if strEq n c.snm then
      (match qsrNthE as c.srp with
       | none => QSrR.mk h (qErr s "遞迴呼叫的引數不夠")
       | some ra =>
         (let r1 := qSrLoop c s bl ra;
          match qSrToBelow r1.rs c bl r1.re with
          | none => QSrR.mk h (qErr r1.rs "無法消去遞迴呼叫（不是結構遞迴）")
          | some fb => (let r2 := qSrLoopL c r1.rs bl (qSrRest c as 0); QSrR.mk (qeMkApp fb r2.rl) r2.rls)))
    else (let r2 := qSrLoopL c s bl as; QSrR.mk (qeMkApp h r2.rl) r2.rls)
  | _ => (let r1 := qSrLoop c s bl h; let r2 := qSrLoopL c r1.rs bl as; QSrR.mk (qeMkApp r1.re r2.rl) r2.rls)

-- 各分支多一個 below 參數（型別由 matcher 的型別在 pattern 上實例化得到）
partial def qSrAlts (c : QSrC) (s : QS) (at0 : QE) (alts : List QE) (ns : List Nat) : QSrL :=
  match alts with
  | [] => QSrL.mk [] s
  | alt :: r =>
    (let k := (match ns with
       | x :: _ => x
       | [] => 0);
     match at0 with
     | QE.pi _ _ dom rest =>
       (let o := qSrOpenN s alt k [];
        if o.ods.length != k then QSrL.mk [] (qErr s "matcher 的分支參數不夠")
        else
          (match qSrInstPis dom (o.ods.map (fun d => QE.fv d.did)) with
           | none => QSrL.mk [] (qErr s "matcher 的分支型別不對")
           | some d1 =>
             (match qeBetaHead d1 with
              | QE.pi xn xbi xt _ =>
                (let xi := o.ost.nx;
                 let r1 := qSrLoop c (qSrAddFv o.ost xn xbi xt) (QE.fv xi) o.obody;
                 let na := qLamFv (o.ods ++ [QD.mk xi xn xbi xt]) r1.re;
                 let r2 := qSrAlts c r1.rs (qeInst rest 0 na) r (ns.drop 1);
                 QSrL.mk (na :: r2.rl) r2.rls)
              | _ => QSrL.mk [] (qErr s "matcher 的分支型別不是函數"))))
     | _ => QSrL.mk [] (qErr s "matcher 的型別不對"))

-- MatcherApp.addArg：motive 變成 fun xs => below[xs] → motive[xs]，最後多傳 below
partial def qSrAddArg (c : QSrC) (s : QS) (bl : QE) (mn : String) (lvs : List QL) (as : List QE) (np : Nat) (nd : Nat) (ns : List Nat) : Option QSrR :=
  (let ps := as.take np;
   let mot := (match qsrNthE as np with
     | some m => m
     | none => QE.sort QL.zero);
   let ds := (as.drop (np + 1)).take nd;
   let na := ns.length;
   let altEs := (as.drop (np + 1 + nd)).take na;
   let rest := as.drop (np + 1 + nd + na);
   let mo := qSrOpenN s mot nd [];
   if mo.ods.length != nd then none
   else
     (let et := (match bl with
        | QE.fv i => (qCtxLook s.ctx i).dty
        | _ => QE.sort QL.zero);
      let eta := (ds.zip mo.ods).foldr (fun p acc => qSrAbs1 acc p) et;
      let efv := qeFvs eta [];
      if !(mo.ods.any (fun d => qMemN efv d.did)) then none
      else
        (let s1 := mo.ost;
         let nb := QE.pi "x" 0 eta mo.obody;
         let mc := qFind s1.env mn;
         let mlps := qCLps mc;
         let lvs1 := (match qSrUElim (qCType mc) np mlps with
           | some p => qSrSetL lvs p (qSortOf s1 (qInfer s1 nb))
           | none => lvs);
         let mot1 := qLamFv mo.ods nb;
         match qSrInstPis (qeInstL (qCType mc) mlps lvs1) (ps ++ [mot1] ++ ds) with
         | none => none
         | some at0 =>
           (let r := qSrAlts c s1 at0 altEs ns;
            some (QSrR.mk (qeMkApp (QE.cn mn (qlsOf lvs1)) (ps ++ [mot1] ++ ds ++ r.rl ++ [bl] ++ rest)) r.rls)))))

partial def qSrApp (c : QSrC) (s : QS) (bl : QE) (e : QE) : QSrR :=
  (let h := qeHead e;
   let as := qeArgs e;
   match h with
   | QE.cn mn lvs =>
     (match qSrMat s.env.mats mn with
      | np :: nd :: ns =>
        if as.length >= np + 1 + nd + ns.length && qRecArgLoose e c.snm c.srp then
          (match qSrAddArg c s bl mn (qlsL lvs) as np nd ns with
           | some r => r
           | none => qSrProc c s bl h as)
        else qSrProc c s bl h as
      | _ => qSrProc c s bl h as)
   | _ => qSrProc c s bl h as)
end

mutual
-- smart unfolding：遞迴呼叫在分支裡的 match 加上 sunfoldMatch，各分支加上 sunfoldMatchAlt
partial def qSuVisit (c : QSrC) (s : QS) (e : QE) : QSrR :=
  match e with
  | QE.lam _ _ _ _ => (let o := qSrOpenN s e 1000000 []; let r := qSuVisit c o.ost o.obody; QSrR.mk (qLamFv o.ods r.re) r.rs)
  | QE.pi _ _ _ _ => (let o := qSrOpenPiN s e 1000000 []; let r := qSuVisit c o.ost o.obody; QSrR.mk (qPiFv o.ods r.re) r.rs)
  | QE.lete n t v b =>
    (let r1 := qSuVisit c s v;
     let i := r1.rs.nx;
     let r2 := qSuVisit c (qSrAddFv r1.rs n 0 t) (qeInst b 0 (QE.fv i));
     QSrR.mk (QE.lete n t r1.re (qeAbst r2.re i 0)) r2.rs)
  | QE.proj sn i x => (let r := qSuVisit c s x; QSrR.mk (QE.proj sn i r.re) r.rs)
  | QE.app _ _ => qSuApp c s e
  | _ => QSrR.mk e s

partial def qSuL (c : QSrC) (s : QS) (es : List QE) : QSrL :=
  match es with
  | [] => QSrL.mk [] s
  | x :: r => (let a := qSuVisit c s x; let b := qSuL c a.rs r; QSrL.mk (a.re :: b.rl) b.rls)

partial def qSuAlts (c : QSrC) (s : QS) (alts : List QE) (ns : List Nat) : QSrL :=
  match alts with
  | [] => QSrL.mk [] s
  | alt :: r =>
    (let k := (match ns with
       | x :: _ => x
       | [] => 0);
     let o := qSrOpenN s alt k [];
     let r1 := qSuVisit c o.ost o.obody;
     let b := if qeHasCn r1.re "‹md›sunfoldMatch" then r1.re else qSrMd "sunfoldMatchAlt" r1.re;
     let r2 := qSuAlts c r1.rs r (ns.drop 1);
     QSrL.mk (qLamFv o.ods b :: r2.rl) r2.rls)

partial def qSuApp (c : QSrC) (s : QS) (e : QE) : QSrR :=
  (let h := qeHead e;
   let as := qeArgs e;
   let ks := (match h with
     | QE.cn mn _ => qSrMat s.env.mats mn
     | _ => []);
   match ks with
   | np :: nd :: ns =>
     if as.length >= np + 1 + nd + ns.length && qRecArgLoose e c.snm c.srp then
       (let r := qSuAlts c s ((as.drop (np + 1 + nd)).take ns.length) ns;
        QSrR.mk (qSrMd "sunfoldMatch" (qeMkApp h (as.take (np + 1 + nd) ++ r.rl ++ as.drop (np + 1 + nd + ns.length)))) r.rls)
     else (let r := qSuL c s as; QSrR.mk (qeMkApp h r.rl) r.rls)
   | _ => (let r1 := qSuVisit c s h; let r := qSuL c r1.rs as; QSrR.mk (qeMkApp r1.re r.rl) r.rls))
end

-- getParamRevDeps：參數 i 之後、型別用到參數 i 的參數
partial def qSrDepOf (xs : List QD) (d : QD) (i : Nat) (j : Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: r => if j > i && qMemN (qeFvs x.dty []) d.did then j :: qSrDepOf r d i (j + 1) else qSrDepOf r d i (j + 1)

partial def qSrDepsGo (ds : List QD) (all : List QD) (i : Nat) : List (List Nat) :=
  match ds with
  | [] => []
  | d :: r => qSrDepOf all d i 0 :: qSrDepsGo r all (i + 1)

def qSrArgIs (i : Nat) (d : QD) (as : List QE) : Bool :=
  match qsrNthE as i with
  | some a => qeEqS a (QE.fv d.did)
  | none => false

-- 固定參數：每個遞迴呼叫在這個位置都傳參數自己
partial def qSrFix0 (ds : List QD) (calls : List (List QE)) (i : Nat) : List Bool :=
  match ds with
  | [] => []
  | d :: r => calls.all (fun as => qSrArgIs i d as) :: qSrFix0 r calls (i + 1)

def qSrFixOk1 (j : Nat) (p : Bool × List Nat) : Bool :=
  match p with
  | (b, ds) => b || !(qMemN ds j)

-- 型別依賴於變動參數的參數也是變動的
partial def qSrFixP (f0 : List Bool) (deps : List (List Nat)) (j : Nat) (acc : List Bool) : List Bool :=
  match f0 with
  | [] => acc
  | b :: r => qSrFixP r deps (j + 1) (acc ++ [b && (acc.zip deps).all (fun p => qSrFixOk1 j p)])

partial def qSrPerm (fx : List Bool) (k : Nat) : List Nat :=
  match fx with
  | [] => []
  | b :: r => if b then (k + 1) :: qSrPerm r (k + 1) else 0 :: qSrPerm r k

partial def qSrSel (ds : List QD) (fx : List Bool) (want : Bool) : List QD :=
  match ds with
  | [] => []
  | d :: r => (match fx with
    | b :: q => if b == want then d :: qSrSel r q want else qSrSel r q want
    | [] => if want then qSrSel r [] want else d :: qSrSel r [] want)

structure QSrOut where
  sok : Bool
  serr : String
  sds : List QLD
  sinf : QSRI
  deriving Inhabited

def qSrBad (m : String) : QSrOut := QSrOut.mk false m [] (QSRI.mk "" [] (QE.sort QL.zero) (QE.sort QL.zero) 0 0 [] [])

-- 試著用第 ri 個參數做結構遞迴
def qSrTry (s : QS) (nm : String) (lps : List String) (t : QE) (e : QE) (ds : List QD) (rt : QE) (body : QE) (fx : List Bool) (deps : List (List Nat)) (ri : Nat) : QSrOut :=
  if qsrNthB fx ri then qSrBad ""
  else
    (let dr := qsrNthD ds ri;
     let w := qWhnf s dr.dty;
     match qeHead w with
     | QE.cn ind us =>
       (let ic := qFind s.env ind;
        if !ic.qok || qCKind ic != 5 then qSrBad ""
        else
          (let iv := ofFld ic.qfs ic.qa 0;
           let np := qIndNParams ic;
           let ni := ofNat (ofFld ic.qfs iv 2);
           let nall := (ofList ic.qfs (ofFld ic.qfs iv 3)).length;
           let ips := (qeArgs w).take np;
           let vs := qSrSel ds fx false;
           let fs := qSrSel ds fx true;
           let os := vs.filter (fun d => d.did != dr.did);
           let vids := vs.map (fun d => d.did);
           if ni != 0 || nall != 1 || ips.any (fun p => (qeFvs p []).any (fun j => qMemN vids j)) then qSrBad ""
           else
             (let ot := qPiFv os rt;
              let u := qSortOf s (qInfer s ot);
              if qlEqS u QL.zero then qSrBad "結構遞迴：結果是命題的函式還不支援"
              else
                (let mot := qLamFv [dr] ot;
                 let lv := qlsOf (u :: qlsL us);
                 let blw := qeMkApp (QE.cn (ind ++ ".below") lv) (ips ++ [mot, QE.fv dr.did]);
                 let bid := s.nx;
                 let c := QSrC.mk nm ds.length fx ri np;
                 let r := qSrLoop c (qSrAddFv s "f" 0 blw) (QE.fv bid) body;
                 if !(strEq r.rs.err "") then qSrBad r.rs.err
                 else
                   (let ls := qlsOf (lps.map (fun p => QL.param p));
                    let fn := nm ++ "._f";
                    let bs := fs ++ [dr, QD.mk bid "f" 0 blw] ++ os;
                    let fvs := fs.map (fun d => QE.fv d.did);
                    let mainV := qLamFv ds (qeMkApp (QE.cn (ind ++ ".brecOn") lv) (ips ++ [mot, QE.fv dr.did, qeMkApp (QE.cn fn ls) fvs] ++ os.map (fun d => QE.fv d.did)));
                    let su := qSuVisit c (qFreshS s.env) (qLetToHave { s with env := { s.env with locs := QLD.mk nm 0 lps t (QE.sort QL.zero) :: s.env.locs } } e);
                    let inf := QSRI.mk nm lps t e ri fs.length (qSrPerm fx 0) deps;
                    QSrOut.mk true "" [QLD.mk fn 1 lps (qPiFv bs rt) (qLamFv bs r.re), QLD.mk nm 1 lps t mainV,
                      QLD.mk (nm ++ "._unsafe_rec") 1 lps t (qeRenCn e nm (nm ++ "._unsafe_rec") ls), QLD.mk (nm ++ "._sunfold") 1 lps t su.re] inf)))))
     | _ => qSrBad "")

partial def qSrTryAll (s : QS) (nm : String) (lps : List String) (t : QE) (e : QE) (ds : List QD) (rt : QE) (body : QE) (fx : List Bool) (deps : List (List Nat)) (i : Nat) (last : String) : QSrOut :=
  if i >= ds.length then qSrBad (if strEq last "" then "找不到可以做結構遞迴的參數" else last)
  else
    (let r := qSrTry s nm lps t e ds rt body fx deps i;
     if r.sok then r else qSrTryAll s nm lps t e ds rt body fx deps (i + 1) (if strEq r.serr "" then last else r.serr))

def qStructRec (s0 : QS) (nm : String) (lps : List String) (t : QE) (e : QE) : QSrOut :=
  (let o := qSrOpenN s0 e 1000000 [];
   let ds := o.ods;
   match qSrInstPis t (ds.map (fun d => QE.fv d.did)) with
   | none => qSrBad "函式的參數比型別多"
   | some rt =>
     (let deps := qSrDepsGo ds ds 0;
      let fx := qSrFixP (qSrFix0 ds (qRecCalls o.obody nm []) 0) deps 0 [];
      qSrTryAll o.ost nm lps t e ds rt o.obody fx deps 0 ""))


structure QHA where
  htr : QER
  hbs : List QBd
  deriving Inhabited

-- autoImplicit：標頭裡不認識的單一名稱 x 變成最前面的 {x : Sort _}，重新 elaborate（Lean 的 withAutoBoundImplicit）
partial def qHdrAuto (sx : QS) (nm : String) (kind : Nat) (bs : List QBd) (ty : QX) (pre : List QBd) (fuel : Nat) : QHA :=
  (let tr := qElabType { sx with dnm := nm, dthm := kind == 2, mcnt := 1 } (qMkPi (pre ++ bs) ty);
   match tr.es.err.splitOn "不認識的名稱 " with
   | [a, x] => if fuel > 0 && strEq a "" && !(strEq x "") && (x.splitOn ".").length == 1 && !(pre.any (fun d => strEq d.bn x))
       then qHdrAuto sx nm kind bs ty (pre ++ [QBd.mk x 1 (QX.sort false (QL.param "_"))]) (fuel - 1)
       else QHA.mk tr (pre ++ bs)
   | _ => QHA.mk tr (pre ++ bs))

def qDeclElab (s0 : QS) (kind : Nat) (red : Bool) (nm0 : String) (bs0 : List QBd) (ty : QX) (v : QX) (vs : List QBd) (stk : List QSc) : QCO :=
  (let nm1 := qFullName s0.env nm0;
   let nmc := nm1.splitOn ".";
   let pre := String.intercalate "." (nmc.take (nmc.length - 1));
   -- def A.f 的型別與值在 namespace A 裡 elaborate（Lean 的 expandDeclNamespace?）
   let sx := if kind == 9 || strEq pre "" || strEq pre s0.env.cns then s0 else { s0 with env := { s0.env with cns := pre } };
   let nm := nm1;
   let hdr := qxIds ty (bs0.foldl (fun a d => qxIds d.bt a) []);
   let ids := if kind == 2 then hdr else qxIds v hdr;
   let ha := qHdrAuto sx nm kind bs0 ty (qPickVars vs ids) 16;
   let tr := ha.htr;
   let bs := ha.hbs;
   let s1 := qSynthLoop tr.es;
   let ty0 := qeIM s1 tr.ee;
   let recOk := kind == 1 && !(qeAnyMv ty0);
   let s1r := if recOk then { s1 with env := { s1.env with locs := QLD.mk nm 0 [] ty0 (QE.sort QL.zero) :: s1.env.locs } } else s1;
   let vr := qElab s1r (qMkFn bs v) (some ty0);
   let s2 := qSynthFinal vr.es;
   if !(strEq s2.err "") then QCO.mk s0 (nm ++ ": 錯誤: " ++ s2.err ++ "\n") vs stk
   else
     (let t1 := qeIM s2 tr.ee;
      let e1 := qeIM s2 vr.ee;
      if qeAnyMv t1 || qeAnyMv e1 then QCO.mk s0 (nm ++ ": 錯誤: 無法推導出所有的型別\n") vs stk
      else
        (let ms := qEMvs t1 (qEMvs e1 []);
         let s3 := qGenLvls s2 ms 1;
         let t := qeIM s3 t1;
         let e := qeIM s3 e1;
         if kind == 9 then QCO.mk s0 "" vs stk
         else
           (let env0 := { s2.env with cns := s0.env.cns };
            let env := if recOk then { env0 with locs := env0.locs.filter (fun d => !(strEq d.ldn nm)) } else env0;
            let lps := qOrderLps env.univs (qEParams e (qEParams t []));
            let h := (olName nm).nh.toNat;
            let rds := if red then env.reds.set! (h % 4096) (h :: qRedGet env.reds (h % 4096)) else env.reds;
            if qeHasCn e nm then
              (let o := qStructRec (qFreshS env) nm lps t (qeRenCn e nm nm (qlsOf (lps.map (fun p => QL.param p))));
               if !o.sok then QCO.mk s0 (nm ++ ": 錯誤: " ++ o.serr ++ "\n") vs stk
               else
                 (let fh := (olName (nm ++ "._f")).nh.toNat;
                  QCO.mk (qFreshS { env with locs := o.sds.reverse ++ env.locs, reds := rds.set! (fh % 4096) (fh :: qRedGet rds (fh % 4096)), srecs := o.sinf :: env.srecs }) "" vs stk))
            else
              (let e2 := if kind == 1 && !(qIsPropTy (qFreshS env) t) then qLetToHave (qFreshS env) e else e;
               QCO.mk (qFreshS { env with locs := QLD.mk nm kind lps t e2 :: env.locs, reds := rds }) "" vs stk)))))

def qTokW (ts : TL) (w : String) : Bool := isKw (tokOf ts) w || isSym (tokOf ts) w

partial def qSkipTo (ts : TL) (w : String) : TL :=
  if isEof (tokOf ts) then ts else if qTokW ts w then restOf ts else qSkipTo (restOf ts) w

-- 跳過修飾：@[…]、noncomputable、private、protected；回傳是否有 @[reducible]
partial def qSkipMods (ts : TL) (red : Bool) : (TL × Bool) :=
  if qTokW ts "@[" || (qTokW ts "@" && qTokW (restOf ts) "[") then
    (let ts1 := if qTokW ts "@[" then restOf ts else restOf (restOf ts);
     let r1 := red || qTokW ts1 "reducible";
     qSkipMods (qSkipTo ts1 "]") r1)
  else if qTokW ts "noncomputable" || qTokW ts "private" || qTokW ts "protected" then qSkipMods (restOf ts) red
  else (ts, red)

partial def qRangeN (i : Nat) (n : Nat) : List Nat := if i > n then [] else i :: qRangeN (i + 1) n

def qDeclCmd (s : QS) (kind : Nat) (red : Bool) (ts : TL) (vs : List QBd) (stk : List QSc) : QCO :=
  (let nm := if kind == 9 then "example" else idText (tokOf ts);
   if strEq nm "" then QCO.mk s "錯誤: 宣告需要名稱\n" vs stk
   else
     (let b := qpBinders (if kind == 9 then ts else restOf ts) [];
      let tyP := if qTok b.pbr ":" then qpTerm (restOf b.pbr) else QP.mk QX.hole b.pbr;
      if qTok tyP.pr "|" then
        (let al := qpAlts tyP.pr;
         let n := (match al.palts with
           | QAl.cons ps _ _ => (qxsL ps).length
           | QAl.nil => 0);
         let xs := (qRangeN 1 n).map (fun i => "x‹" ++ toString i ++ "›");
         let v := xs.foldr (fun x acc => QX.fn (x ++ "._@.0") 0 QX.hole acc) (QX.mt (qxsOf (xs.map (fun x => QX.id (x ++ "✝") false))) al.palts);
         if !(isEof (tokOf al.par)) then QCO.mk s (nm ++ ": 錯誤: 無法剖析 " ++ qTokStr (tokOf al.par) ++ "\n") vs stk
         else qDeclElab s kind red nm b.pbs tyP.px v vs stk)
      else if !(qTok tyP.pr ":=") then QCO.mk s (nm ++ ": 錯誤: 需要 :=，看到 " ++ qTokStr (tokOf tyP.pr) ++ "\n") vs stk
      else
        (let v := qpTerm (restOf tyP.pr);
         if !(isEof (tokOf v.pr)) then QCO.mk s (nm ++ ": 錯誤: 無法剖析 " ++ qTokStr (tokOf v.pr) ++ "\n") vs stk
         else qDeclElab s kind red nm b.pbs tyP.px v.px vs stk)))

-- 一串名稱（open A B、universe u v）
partial def qIdList (ts : TL) (acc : List String) : List String :=
  match tokOf ts with
  | Tok.id x => if qIsKwd x then acc.reverse else qIdList (restOf ts) (x :: acc)
  | _ => acc.reverse

def qSetEnv (s : QS) (env : QEnv) : QS := { s with env := env }

-- open A：A 依目前的 namespace 解析（A.B 在 namespace A 裡可以寫成 B）
def qOpenNs (env : QEnv) (a : String) : String :=
  (let ps := qNsPrefixes env.cns;
   match ps.filter (fun p => env.locs.any (fun d => startsWith d.ldn (p ++ "." ++ a ++ "."))) with
   | p :: _ => p ++ "." ++ a
   | [] => a)

def qEnd (s : QS) (vs : List QBd) (stk : List QSc) : QCO :=
  match stk with
  | [] => QCO.mk s "錯誤: 多餘的 end\n" vs stk
  | sc :: r => QCO.mk (qSetEnv s { s.env with cns := sc.scns, opens := sc.sopens, univs := sc.sunivs }) "" sc.svars r

-- v3.10／v3.16：QE 寫成 kernel Expr（v3.16 起 inductive 產生器也要用，移到這裡）
partial def kOfL (l : QL) : KL :=
  match l with
  | QL.succ a => kLSucc (kOfL a)
  | QL.max a b => kLMax (kOfL a) (kOfL b)
  | QL.imax a b =>
    (let x := kOfL a; let y := kOfL b;
     let d := kH32 (olMix 2267 (olMix (kH32 x.ld) (kH32 y.ld))) ||| kLFlags (x.ld ||| y.ld) ||| ((kMax (kLDep x.ld) (kLDep y.ld) + 1) <<< 40);
     KL.mk (OV.ctor 3 (olList [x.lv, y.lv]) (kSc d)) d)
  | QL.param n =>
    (let nm := olName n;
     let d := kH32 (olMix 2239 nm.nh) ||| ((1 : UInt64) <<< 33);
     KL.mk (OV.ctor 4 (olList [nm.nv]) (kSc d)) d)
  | _ => KL.mk kLvlZero 2221

-- 綁定子名稱去掉 lean0 內部的標記（⁂ mdata、⁑ have、✝ 無法存取）
def kBName (md : String) (n : String) : String :=
  (let m := (n.replace "⁂" "").replace "⁑" "";
   match m.splitOn "._@." with
   | h :: _ :: _ => h ++ "._@." ++ md ++ "._hyg.1"
   | _ => if endsWithS m "✝" then m.replace "✝" "" ++ "._@." ++ md ++ "._hyg.1" else m)

def kLet (x : String) (t v b : KE) (nonDep : Bool) : KE :=
  (let dep := kMax (kMax (kDep t.kd) (kDep v.kd)) (kDep b.kd) + 1;
   let rb := kRng b.kd;
   let d := kPack (olMix dep (olMix (kH32 t.kd) (olMix (kH32 v.kd) (kH32 b.kd)))) (kMax (kMax (kRng t.kd) (kRng v.kd)) (if rb == 0 then 0 else rb - 1)) dep (kFlg (t.kd ||| v.kd ||| b.kd));
   KE.mk (OV.ctor 8 (olList [(olName x).nv, t.kv, v.kv, b.kv]) ((kSc d).push (if nonDep then 1 else 0))) d)

-- v3.12：Expr.mdata（tag 10）：KVMap（單一欄位的結構 = List (Name × DataValue)），值是 DataValue.ofBool true
def kMData (k : String) (e : KE) : KE :=
  (let dep := kDep e.kd + 1;
   let d := kPack (olMix dep (kH32 e.kd)) (kRng e.kd) dep (kFlg e.kd);
   KE.mk (OV.ctor 10 (olList [kListOV [OV.ctor 0 (olList [(olName k).nv, OV.ctor 1 OVL.nil (olBytes [1])]) ByteArray.empty], e.kv]) (kSc d)) d)

partial def kOfE (md : String) (e : QE) : KE :=
  match e with
  | QE.bv i => kBVar i
  | QE.sort l => kSortK (kOfL l)
  | QE.cn n ls => kConstLs n ((qlsL ls).map kOfL)
  | QE.app f a => (match f with
    | QE.cn n _ => if strEq n "‹md›borrowed" then kMData "borrowed" (kOfE md a)
      else if strEq n "‹md›sunfoldMatch" then kMData "sunfoldMatch" (kOfE md a)
      else if strEq n "‹md›sunfoldMatchAlt" then kMData "sunfoldMatchAlt" (kOfE md a)
      else kApp (kOfE md f) (kOfE md a)
    | _ => kApp (kOfE md f) (kOfE md a))
  | QE.lam n bi t b => kBindI 6 (kBName md n) (kOfE md t) (kOfE md b) bi
  | QE.pi n bi t b => kBindI 7 (kBName md n) (kOfE md t) (kOfE md b) bi
  | QE.lete n t v b => kLet (kBName md n) (kOfE md t) (kOfE md v) (kOfE md b) (endsWithS n "⁑")
  | QE.lit n => kNatLit n
  | QE.lstr x => kStrLit x
  | QE.proj sn i x => kProj sn i (kOfE md x)
  | _ => kBVar 0

-- ---- v3.11：inductive 的輔助常數（跟真 Lean 4.36 的 mkRecOn、mkCtorIdx、mkNoConfusion、mkCtorElim、mkSizeOf、
--      mkInjectiveTheorems、brecOn.eq 產生的常數相同）。型別、建構子、遞迴子、casesOn、below、brecOn 由 v3.4 產生器提供。
def qiL1 : QL := QL.succ QL.zero
def qiU : QL := QL.param "u"
def qiC (n : String) (ls : List QL) : QE := QE.cn n (qlsOf ls)
def qiFv (d : QD) : QE := QE.fv d.did
def qiFvs (ds : List QD) : List QE := ds.map (fun d => QE.fv d.did)
def qiArr (a : QE) (b : QE) : QE := QE.pi "a" 0 a b
def qiNat : QE := qiC "Nat" []
def qiType : QE := QE.sort qiL1
def qiEq (lv : QL) (t a b : QE) : QE := qeMkApp (qiC "Eq" [lv]) [t, a, b]
def qiHEq (t a t2 b : QE) : QE := qeMkApp (qiC "HEq" [qiL1]) [t, a, t2, b]
def qiOne : QE := qeMkApp (qiC "OfNat.ofNat" [QL.zero]) [qiNat, QE.lit 1, QE.app (qiC "instOfNatNat" []) (QE.lit 1)]
def qiAdd (a b : QE) : QE := qeMkApp (qiC "HAdd.hAdd" [QL.zero, QL.zero, QL.zero]) [qiNat, qiNat, qiNat, qeMkApp (qiC "instHAdd" [QL.zero]) [qiNat, qiC "instAddNat" []], a, b]
def qiImpl (ds : List QD) : List QD := ds.map (fun d => QD.mk d.did d.dn 1 d.dty)
def qiExpl (ds : List QD) : List QD := ds.map (fun d => QD.mk d.did d.dn 0 d.dty)
def qiRen (ds : List QD) (suf : String) : List QD := ds.map (fun d => QD.mk d.did (d.dn ++ suf) d.dbi d.dty)
def qiAbbrev (n : String) (ps : List String) (t v : QE) : QLD := QLD.mk n 1 ps t v
def qiThm (n : String) (t v : QE) : QLD := QLD.mk n 2 [] t v

structure QIO where
  ods : List QD
  obody : QE
  deriving Inhabited

-- 把型別前面 n 個 ∀ 換成新的自由變數（編號 base、base+1…）
partial def qiOpen (t : QE) (base : Nat) (j : Nat) (n : Nat) (acc : List QD) : QIO :=
  if n == 0 then QIO.mk acc.reverse t
  else (match t with
    | QE.pi nm bi d b => qiOpen (qeInst b 0 (QE.fv (base + j))) base (j + 1) (n - 1) (QD.mk (base + j) nm bi d :: acc)
    | _ => QIO.mk acc.reverse t)

partial def qiInstPs (t : QE) (ps : List QE) : QE :=
  match ps with
  | [] => t
  | p :: r => (match t with
    | QE.pi _ _ _ b => qiInstPs (qeInst b 0 p) r
    | _ => t)

-- 建構子的欄位（參數代入 ps）
def qiFields (env : QEnv) (c : String) (ps : List QE) (base : Nat) : List QD :=
  (qiOpen (qiInstPs (qCType (qFind env c)) ps) base 0 1000 []).ods

def qiIsRecF (iname : String) (d : QD) : Bool :=
  match qeHead d.dty with
  | QE.cn n _ => strEq n iname
  | _ => false

def qiIsPi (t : QE) : Bool :=
  match t with
  | QE.pi _ _ _ _ => true
  | _ => false

-- 欄位的型別含有自由變數（參數或前面的欄位）時，noConfusion 用 HEq
def qiDep (d : QD) : Bool := !((qeFvs d.dty []).isEmpty)

def qiEqOf (a b : QD) : QE := if qiDep a then qiHEq a.dty (qiFv a) b.dty (qiFv b) else qiEq qiL1 a.dty (qiFv a) (qiFv b)

def qiReflOf (a : QD) : QE := if qiDep a then qeMkApp (qiC "HEq.refl" [qiL1]) [a.dty, qiFv a] else qeMkApp (qiC "Eq.refl" [qiL1]) [a.dty, qiFv a]

def qiArrs (as : List QE) (b : QE) : QE := as.foldr (fun a acc => qiArr a acc) b

partial def qiZip (xs : List QD) (ys : List QD) : List (QD × QD) :=
  match xs with
  | [] => []
  | x :: r => (match ys with
    | [] => []
    | y :: s => (x, y) :: qiZip r s)

def qiPairEqs (xs ys : List QD) : List QE := (qiZip xs ys).map (fun p => (match p with | (a, b) => qiEqOf a b))

-- 資訊：名稱、參數、建構子
structure QII where
  qin : String
  qnp : Nat
  qcs : List String
  qpds : List QD
  deriving Inhabited

def qiInfo (env : QEnv) (n : String) : QII :=
  (let c := qFind env n;
   let np := qIndNParams c;
   QII.mk n np (qIndCtors c) (qiOpen (qCType c) 1000 0 np []).ods)

def qiTy (ii : QII) (ps : List QE) : QE := qeMkApp (qiC ii.qin []) ps
def qiCtorApp (c : String) (ps : List QE) (fs : List QD) : QE := qeMkApp (qiC c []) (ps ++ qiFvs fs)
def qiFB (i : Nat) : Nat := 100000 + 1000 * i
def qiFB2 (i : Nat) : Nat := 200000 + 1000 * i

partial def qiIdx (xs : List String) (i : Nat) : List (Nat × String) :=
  match xs with
  | [] => []
  | x :: r => (i, x) :: qiIdx r (i + 1)

def qiIsRec (env : QEnv) (ii : QII) : Bool :=
  ii.qcs.any (fun c => (qiFields env c (qiFvs ii.qpds) 100000).any (fun d => qiIsRecF ii.qin d))

def qiIsEnum (env : QEnv) (ii : QII) : Bool :=
  ii.qnp == 0 && ii.qcs.all (fun c => (qiFields env c [] 100000).isEmpty)

-- casesOn 的分支：有欄位時 fun 欄位 => body
def qiMinor (fs : List QD) (b : QE) : QE := if fs.isEmpty then b else qLamFv fs b

-- recOn：遞迴子的主要參數移到分支前
def qiRecOn (env : QEnv) (ii : QII) : QLD :=
  (let o := qiOpen (qCType (qFind env (ii.qin ++ ".rec"))) 5000 0 1000 [];
   let n := o.ods.length;
   let pre := o.ods.take (ii.qnp + 1);
   let mins := (o.ods.drop (ii.qnp + 1)).take (n - ii.qnp - 2);
   let t := o.ods.drop (n - 1);
   qiAbbrev (ii.qin ++ ".recOn") ["u"] (qPiFv (pre ++ t ++ mins) o.obody)
     (qLamFv (pre ++ t ++ mins) (qeMkApp (qiC (ii.qin ++ ".rec") [qiU]) (qiFvs (pre ++ mins ++ t)))))

-- ctorIdx：fun {ps} x => casesOn … 0 1 …（只有一個建構子時是 0）
def qiCtorIdx (env : QEnv) (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let x := QD.mk 5100 "x" 0 (qiTy ii ps);
   let body := if ii.qcs.length == 1 then QE.lit 0
     else qeMkApp (qiC (ii.qin ++ ".casesOn") [qiL1]) (ps ++ [QE.lam "x" 0 (qiTy ii ps) qiNat, qiFv x] ++
       (qiIdx ii.qcs 0).map (fun p => (match p with
         | (i, c) => qiMinor (qiFields env c ps (qiFB i)) (QE.lit i))));
   QLD.mk (ii.qin ++ ".ctorIdx") 1 [] (qPiFv (qiImpl ii.qpds ++ [x]) qiNat) (qLamFv (qiImpl ii.qpds ++ [x]) body))

def qiCtorIdxImpl (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let x := QD.mk 5100 "x" 0 (qiTy ii ps);
   QLD.mk (ii.qin ++ ".ctorIdx._impl") 1 [] (qPiFv (qiImpl ii.qpds ++ [x]) qiNat)
     (qLamFv (qiImpl ii.qpds ++ [x]) (qeMkApp (qiC "getObjTagNat" [qiL1]) [qiTy ii ps, qiFv x])))

-- 列舉型別的 universe 名稱（Lean 的巨集範圍：v._@.模組.名稱雜湊._hygCtx._hyg.N）
def qiHygV (env : QEnv) (ii : QII) (k : Nat) : String :=
  "v._@." ++ env.mdn ++ "." ++ toString ((olName (qLastComp ii.qin)).nh.toNat % 4294967296) ++ "._hygCtx._hyg." ++ toString k

-- noConfusionType
def qiNCT (env : QEnv) (ii : QII) : QLD :=
  if qiIsEnum env ii then
    (let v := qiHygV env ii (if ii.qcs.length == 1 then 4 else 5);
     let sv := QE.sort (QL.param v);
     let pP := QD.mk 5200 "P" 0 sv;
     let x := QD.mk 5201 "x" 0 (qiTy ii []);
     let y := QD.mk 5202 "y" 0 (qiTy ii []);
     let body := if ii.qcs.length == 1 then qiArr (qiFv pP) (qiFv pP)
       else qeMkApp (qiC "noConfusionTypeEnum" [qiL1, QL.param v]) [qiTy ii [], qiC (ii.qin ++ ".ctorIdx") [], qiFv pP, qiFv x, qiFv y];
     qiAbbrev (ii.qin ++ ".noConfusionType") [v] (qPiFv [pP, x, y] sv) (qLamFv [pP, x, y] body))
  else
    (let su := QE.sort qiU;
     let ps := qiFvs ii.qpds;
     let pds2 := (qiOpen (qCType (qFind env ii.qin)) 1100 0 ii.qnp []).ods;
     let ps2 := qiFvs pds2;
     let pP := QD.mk 5200 "P" 0 su;
     let t := QD.mk 5201 "t" 0 (qiTy ii ps);
     let t2 := QD.mk 5202 "t'" 0 (qiTy ii ps2);
     let casesU := qiC (ii.qin ++ ".casesOn") [QL.succ qiU];
     let body := qeMkApp casesU (ps ++ [QE.lam "t" 0 (qiTy ii ps) su, qiFv t] ++ (qiIdx ii.qcs 0).map (fun p => (match p with
       | (i, c) =>
         (let fs := qiFields env c ps (qiFB i);
          qiMinor fs (qeMkApp casesU (ps2 ++ [QE.lam "t" 0 (qiTy ii ps2) su, qiFv t2] ++ (qiIdx ii.qcs 0).map (fun q => (match q with
            | (j, c2) =>
              (let fs2 := qiRen (qiFields env c2 ps2 (qiFB2 j)) "'";
               qiMinor fs2 (if i != j then qiFv pP
                 else if fs.isEmpty then qiArr (qiFv pP) (qiFv pP)
                 else qiArr (qiArrs (qiPairEqs fs fs2) (qiFv pP)) (qiFv pP)))))))))));
     let bs := [pP] ++ qiImpl ii.qpds ++ [t] ++ qiImpl pds2 ++ [t2];
     qiAbbrev (ii.qin ++ ".noConfusionType") ["u"] (qPiFv bs su) (qLamFv bs body))

def qiNCTc (_env : QEnv) (ii : QII) (lv : QL) (args : List QE) : QE := qeMkApp (qiC (ii.qin ++ ".noConfusionType") [lv]) args

-- noConfusion 的 casesOn 分支：fun 欄位 (k : (a = a → …) → P) => k rfl …
def qiNCMinor (env : QEnv) (ps : List QE) (pP : QD) (i : Nat) (c : String) : QE :=
  (let fs := qiFields env c ps (qiFB i);
   let k := QD.mk (qiFB i + 900) "k" 0 (if fs.isEmpty then qiFv pP else qiArrs (qiPairEqs fs fs) (qiFv pP));
   qLamFv (fs ++ [k]) (qeMkApp (qiFv k) (fs.map (fun d => qiReflOf d))))

def qiNC (env : QEnv) (ii : QII) : QLD :=
  if qiIsEnum env ii then
    (let v := qiHygV env ii 6;
     let sv := QE.sort (QL.param v);
     let pP := QD.mk 5300 "P" 1 sv;
     let x := QD.mk 5301 "x" 1 (qiTy ii []);
     let y := QD.mk 5302 "y" 1 (qiTy ii []);
     let h := QD.mk 5303 "h" 0 (qiEq qiL1 (qiTy ii []) (qiFv x) (qiFv y));
     let ty := qPiFv [pP, x, y, h] (qiNCTc env ii (QL.param v) [qiFv pP, qiFv x, qiFv y]);
     if ii.qcs.length == 1 then
       (let p := QD.mk 5304 "p" 0 (qiFv pP);
        qiAbbrev (ii.qin ++ ".noConfusion") [v] ty (qLamFv [pP, x, y, h, p] (qiFv p)))
     else qiAbbrev (ii.qin ++ ".noConfusion") [v] ty (qLamFv [pP, x, y, h]
       (qeMkApp (qiC "noConfusionEnum" [qiL1, QL.param v]) [qiTy ii [], qiC (ii.qin ++ ".ctorIdx") [], qiFv pP, qiFv x, qiFv y, qiFv h])))
  else
    (let su := QE.sort qiU;
     let ps := qiFvs ii.qpds;
     let pP := QD.mk 5300 "P" 1 su;
     let t := QD.mk 5301 "t" 1 (qiTy ii ps);
     let t2 := QD.mk 5302 "t'" 1 (qiTy ii ps);
     let mins := (qiIdx ii.qcs 0).map (fun p => (match p with | (i, c) => qiNCMinor env ps pP i c));
     let t3 := QD.mk 5305 "t'" 1 (qiTy ii ps);
     let t4 := QD.mk 5306 "t" 1 (qiTy ii ps);
     let cases := qeMkApp (qiC (ii.qin ++ ".casesOn") [qiU]) (ps ++ [qLamFv [t4] (qiNCTc env ii qiU ([qiFv pP] ++ ps ++ [qiFv t4] ++ ps ++ [qiFv t4])), qiFv t] ++ mins);
     let mot := qLamFv [t3] (qiNCTc env ii qiU ([qiFv pP] ++ ps ++ [qiFv t] ++ ps ++ [qiFv t3]));
     if ii.qnp == 0 then
       (let eq := QD.mk 5303 "eq" 0 (qiEq qiL1 (qiTy ii []) (qiFv t) (qiFv t2));
        qiAbbrev (ii.qin ++ ".noConfusion") ["u"] (qPiFv [pP, t, t2, eq] (qiNCTc env ii qiU [qiFv pP, qiFv t, qiFv t2]))
          (qLamFv [pP, t, t2, eq] (qeMkApp (qiC "Eq.ndrec" [qiU, qiL1]) [qiTy ii [], qiFv t, mot, cases, qiFv t2, qiFv eq])))
     else
       (let a := (match ii.qpds with
          | d :: _ => d
          | [] => QD.mk 0 "" 0 qiType);
        let a2 := QD.mk 1100 (a.dn ++ "'") 1 qiType;
        let tB := QD.mk 5302 "t'" 1 (qiTy ii [qiFv a2]);
        let e1 := QD.mk 5307 "eq_1" 0 (qiEq (QL.succ qiL1) qiType (qiFv a) (qiFv a2));
        let e2 := QD.mk 5308 "eq_2" 0 (qiHEq (qiTy ii ps) (qiFv t) (qiTy ii [qiFv a2]) (qiFv tB));
        let a3 := QD.mk 5309 (a.dn ++ "'") 1 qiType;
        let t5 := QD.mk 5310 "t'" 1 (qiTy ii [qiFv a3]);
        let m1 := qLamFv [a3] (qPiFv [t5] (qiArr (qiHEq (qiTy ii ps) (qiFv t) (qiTy ii [qiFv a3]) (qiFv t5)) (qiNCTc env ii qiU [qiFv pP, qiFv a, qiFv t, qiFv a3, qiFv t5])));
        let t6 := QD.mk 5311 "t'" 1 (qiTy ii ps);
        let e3 := QD.mk 5312 "eq_2" 0 (qiHEq (qiTy ii ps) (qiFv t) (qiTy ii ps) (qiFv t6));
        let mot2 := qLamFv [t3] (qiNCTc env ii qiU [qiFv pP, qiFv a, qiFv t, qiFv a, qiFv t3]);
        let f := qLamFv [t6, e3] (qeMkApp (qiC "Eq.ndrec" [qiU, qiL1]) [qiTy ii ps, qiFv t, mot2, cases, qiFv t6,
          qeMkApp (qiC "eq_of_heq" [qiL1]) [qiTy ii ps, qiFv t, qiFv t6, qiFv e3]]);
        let bs := [pP, QD.mk a.did a.dn 1 a.dty, t, a2, tB, e1, e2];
        qiAbbrev (ii.qin ++ ".noConfusion") ["u"] (qPiFv bs (qiNCTc env ii qiU [qiFv pP, qiFv a, qiFv t, qiFv a2, qiFv tB]))
          (qLamFv bs (qeMkApp (qiC "Eq.ndrec" [qiU, QL.succ qiL1]) [qiType, qiFv a, m1, f, qiFv a2, qiFv e1, qiFv tB, qiFv e2]))))

-- C.noConfusion（有欄位的建構子）
def qiCtorNC (env : QEnv) (ii : QII) (i : Nat) (c : String) : QLD :=
  (let su := QE.sort qiU;
   let ps := qiFvs ii.qpds;
   let pP := QD.mk 5300 "P" 1 su;
   let fs := qiImpl (qiFields env c ps (qiFB i));
   let fs2 := qiRen (qiImpl (qiFields env c ps (qiFB2 i))) "'";
   let lhs := qiCtorApp c ps fs;
   let rhs := qiCtorApp c ps fs2;
   let eq := QD.mk 5303 "eq" 0 (qiEq qiL1 (qiTy ii ps) lhs rhs);
   let k := QD.mk 5304 "k" 0 (qiArrs (qiPairEqs fs fs2) (qiFv pP));
   let bs := (if ii.qnp == 0 then [pP] else qiImpl ii.qpds ++ [pP]) ++ fs ++ fs2 ++ [eq, k];
   let nc := if ii.qnp == 0 then qeMkApp (qiC (ii.qin ++ ".noConfusion") [qiU]) [qiFv pP, lhs, rhs, qiFv eq, qiFv k]
     else qeMkApp (qiC (ii.qin ++ ".noConfusion") [qiU]) ([qiFv pP] ++ ps ++ [lhs] ++ ps ++ [rhs] ++
       ps.map (fun p => qeMkApp (qiC "Eq.refl" [QL.succ qiL1]) [qiType, p]) ++
       [qeMkApp (qiC "heq_of_eq" [qiL1]) [qiTy ii ps, lhs, rhs, qiFv eq], qiFv k]);
   qiAbbrev (c ++ ".noConfusion") ["u"] (qPiFv bs (qiFv pP)) (qLamFv bs (qeMkApp (qiC "id" [qiU]) [qiFv pP, nc])))

-- ctorElimType／ctorElim／C.elim（兩個以上的建構子）
def qiMotiveD (ii : QII) (ps : List QE) : QD := QD.mk 5400 "motive" 1 (QE.pi "t" 0 (qiTy ii ps) (QE.sort qiU))

def qiAlt (env : QEnv) (_ii : QII) (ps : List QE) (mo : QD) (i : Nat) (c : String) : QE :=
  (let fs := qiFields env c ps (qiFB i); qPiFv fs (QE.app (qiFv mo) (qiCtorApp c ps fs)))

def qiLvM : QL := QL.max qiL1 qiU

def qiPU (a : QE) : QE := qeMkApp (qiC "PULift" [qiU, qiU]) [a]

partial def qiCond (env : QEnv) (ii : QII) (ps : List QE) (mo : QD) (ix : QD) (cs : List (Nat × String)) : QE :=
  match cs with
  | [] => QE.sort QL.zero
  | [(i, c)] => qiPU (qiAlt env ii ps mo i c)
  | _ =>
    (let h := cs.length / 2;
     let l := cs.take h;
     let k := (match l.drop (h - 1) with
       | (i, _) :: _ => i
       | [] => 0);
     qeMkApp (qiC "cond" [QL.succ qiLvM]) [QE.sort qiLvM, qeMkApp (qiC "Nat.ble" []) [qiFv ix, QE.lit k], qiCond env ii ps mo ix l, qiCond env ii ps mo ix (cs.drop h)])

def qiCET (env : QEnv) (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let mo := qiMotiveD ii ps;
   let ix := QD.mk 5401 "ctorIdx" 0 qiNat;
   let bs := qiImpl ii.qpds ++ [mo];
   qiAbbrev (ii.qin ++ ".ctorElimType") ["u"] (qPiFv bs (qiArr qiNat (QE.sort qiLvM))) (qLamFv (bs ++ [ix]) (qiCond env ii ps mo ix (qiIdx ii.qcs 0))))

def qiCIdxApp (ii : QII) (ps : List QE) (t : QE) : QE := qeMkApp (qiC (ii.qin ++ ".ctorIdx") []) (ps ++ [t])
def qiCETApp (ii : QII) (ps : List QE) (mo : QD) (ix : QE) : QE := qeMkApp (qiC (ii.qin ++ ".ctorElimType") [qiU]) (ps ++ [qiFv mo, ix])

def qiCE (env : QEnv) (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let mo := qiMotiveD ii ps;
   let ix := QD.mk 5401 "ctorIdx" 0 qiNat;
   let t := QD.mk 5402 "t" 0 (qiTy ii ps);
   let h := QD.mk 5403 "h" 0 (qiEq qiL1 qiNat (qiFv ix) (qiCIdxApp ii ps (qiFv t)));
   let k := QD.mk 5404 "k" 0 (qiCETApp ii ps mo (qiFv ix));
   let t2 := QD.mk 5405 "t" 0 (qiTy ii ps);
   let mot := qLamFv [t2] (qiArr (qiEq qiL1 qiNat (qiFv ix) (qiCIdxApp ii ps (qiFv t2))) (QE.app (qiFv mo) (qiFv t2)));
   let mins := (qiIdx ii.qcs 0).map (fun p => (match p with
     | (i, c) =>
       (let fs := qiFields env c ps (qiFB i);
        let hh := QD.mk (qiFB i + 900) "h" 0 (qiEq qiL1 qiNat (qiFv ix) (QE.lit i));
        qLamFv (fs ++ [hh]) (qeMkApp (qeMkApp (qiC "PULift.down" [qiU, qiU]) [qiAlt env ii ps mo i c,
          qeMkApp (qiC "Eq.ndrec" [qiLvM, qiL1]) [qiNat, qiFv ix, qeMkApp (qiC (ii.qin ++ ".ctorElimType") [qiU]) (ps ++ [qiFv mo]), qiFv k, QE.lit i, qiFv hh]]) (qiFvs fs)))));
   let bs := qiImpl ii.qpds ++ [mo, ix, t, h, k];
   qiAbbrev (ii.qin ++ ".ctorElim") ["u"] (qPiFv bs (QE.app (qiFv mo) (qiFv t)))
     (qLamFv bs (qeMkApp (qeMkApp (qiC (ii.qin ++ ".casesOn") [qiU]) (ps ++ [mot, qiFv t] ++ mins)) [qiFv h])))

def qiCElim (env : QEnv) (ii : QII) (i : Nat) (c : String) : QLD :=
  (let ps := qiFvs ii.qpds;
   let mo := qiMotiveD ii ps;
   let t := QD.mk 5402 "t" 0 (qiTy ii ps);
   let h := QD.mk 5403 "h" 0 (qiEq qiL1 qiNat (qiCIdxApp ii ps (qiFv t)) (QE.lit i));
   let alt := qiAlt env ii ps mo i c;
   let k := QD.mk 5404 (strSub c (strLen ii.qin + 1) (strLen c)) 0 alt;
   let bs := qiImpl ii.qpds ++ [mo, t, h, k];
   qiAbbrev (c ++ ".elim") ["u"] (qPiFv bs (QE.app (qiFv mo) (qiFv t)))
     (qLamFv bs (qeMkApp (qiC (ii.qin ++ ".ctorElim") [qiU]) (ps ++ [qiFv mo, QE.lit i, qiFv t,
       qeMkApp (qiC "Eq.symm" [qiL1]) [qiNat, qiCIdxApp ii ps (qiFv t), QE.lit i, qiFv h],
       qeMkApp (qiC "PULift.up" [qiU, qiU]) [alt, qiFv k]]))))

-- ---- sizeOf：_sizeOf_1（用遞迴子）、_sizeOf_inst、C.sizeOf_spec ----
def qiSynth (env : QEnv) (ctx : List QD) (ty : QE) : Option QE :=
  (let s1 := qFreshS env;
   let s0 := { s1 with ctx := ctx };
   let m := qMkMv s0 ty;
   let r := qSynthMv m.es (qMvId m.ee);
   if r.sr == 1 then some (qeIM r.ss m.ee) else none)

def qiSizeOf (t i x : QE) : QE := qeMkApp (qiC "SizeOf.sizeOf" [qiL1]) [t, i, x]

-- 參數 p 對應的 [SizeOf p]
def qiInsts (pds : List QD) (base : Nat) : List QD :=
  (qiIdx (pds.map (fun d => d.dn)) 0).map (fun p => (match p with
    | (i, _) => QD.mk (base + i) "inst" 3 (qeMkApp (qiC "SizeOf" [qiL1]) [QE.fv (1000 + i)])))

partial def qiInstFor (pds : List QD) (ins : List QD) (i : Nat) : Option QD :=
  match pds with
  | [] => none
  | d :: r => (match ins with
    | [] => none
    | x :: s => if d.did == i then some x else qiInstFor r s i)

-- 非遞迴欄位的 sizeOf（高階欄位略過）
def qiSzField (env : QEnv) (pds : List QD) (ins : List QD) (d : QD) : Option QE :=
  if qiIsPi d.dty then none
  else (match d.dty with
    | QE.fv i => (match qiInstFor pds ins i with
      | some x => some (qiSizeOf d.dty (qiFv x) (qiFv d))
      | none => none)
    | _ => (match qiSynth env ins (qeMkApp (qiC "SizeOf" [qiL1]) [d.dty]) with
      | some inst => some (qiSizeOf d.dty inst (qiFv d))
      | none => none))

-- 1 + 各欄位（遞迴欄位用 rf）
partial def qiSzSum (env : QEnv) (ii : QII) (ins : List QD) (fs : List QD) (rf : QD → QE) (acc : QE) : QE :=
  match fs with
  | [] => acc
  | d :: r =>
    if qiIsRecF ii.qin d then qiSzSum env ii ins r rf (qiAdd acc (rf d))
    else (match qiSzField env ii.qpds ins d with
      | some e => qiSzSum env ii ins r rf (qiAdd acc e)
      | none => qiSzSum env ii ins r rf acc)

partial def qiIhs (fs : List QD) (base : Nat) (k : Nat) : List QD :=
  match fs with
  | [] => []
  | d :: r => QD.mk (base + k) (d.dn ++ "_ih") 0 qiNat :: qiIhs r base (k + 1)

partial def qiIhOf (rfs : List QD) (ihs : List QD) (d : QD) : QE :=
  match rfs with
  | [] => qiOne
  | x :: r => (match ihs with
    | [] => qiOne
    | y :: s => if x.did == d.did then qiFv y else qiIhOf r s d)

def qiSizeOf1 (env : QEnv) (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let ins := qiInsts ii.qpds 5500;
   let t := QD.mk 5600 "t" 0 (qiTy ii ps);
   let mins := (qiIdx ii.qcs 0).map (fun p => (match p with
     | (i, c) =>
       (let fs := qiFields env c ps (qiFB i);
        let rfs := fs.filter (fun d => qiIsRecF ii.qin d);
        let ihs := qiIhs rfs (qiFB i + 500) 0;
        qiMinor (fs ++ ihs) (qiSzSum env ii ins fs (fun d => qiIhOf rfs ihs d) qiOne))));
   let bs := qiImpl ii.qpds ++ ins ++ [t];
   qiAbbrev (ii.qin ++ "._sizeOf_1") [] (qPiFv bs qiNat)
     (qLamFv bs (qeMkApp (qiC (ii.qin ++ ".rec") [qiL1]) (ps ++ [QE.lam "t" 0 (qiTy ii ps) qiNat] ++ mins ++ [qiFv t]))))

def qiSzInstApp (ii : QII) (ps : List QE) (ins : List QD) : QE := qeMkApp (qiC (ii.qin ++ "._sizeOf_inst") []) (ps ++ qiFvs ins)

def qiSizeOfInst (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let ins := qiInsts ii.qpds 5500;
   let m := QD.mk 5601 "m" 0 (qiTy ii ps);
   let bs := qiExpl ii.qpds ++ ins;
   qiAbbrev (ii.qin ++ "._sizeOf_inst") [] (qPiFv bs (qeMkApp (qiC "SizeOf" [qiL1]) [qiTy ii ps]))
     (qLamFv bs (qeMkApp (qiC "SizeOf.mk" [qiL1]) [qiTy ii ps, qLamFv [m] (qeMkApp (qiC (ii.qin ++ "._sizeOf_1") []) (ps ++ qiFvs ins ++ [qiFv m]))])))

def qiSizeOfSpec (env : QEnv) (ii : QII) (i : Nat) (c : String) : QLD :=
  (let ps := qiFvs ii.qpds;
   let ins := qiInsts ii.qpds 5500;
   let fs := qiFields env c ps (qiFB i);
   let si := qiSzInstApp ii ps ins;
   let rhs := qiSzSum env ii ins fs (fun d => qiSizeOf (qiTy ii ps) si (qiFv d)) qiOne;
   let bs := qiImpl ii.qpds ++ ins ++ fs;
   qiThm (c ++ ".sizeOf_spec") (qPiFv bs (qiEq qiL1 qiNat (qiSizeOf (qiTy ii ps) si (qiCtorApp c ps fs)) rhs))
     (qLamFv bs (qeMkApp (qiC "Eq.refl" [qiL1]) [qiNat, rhs])))

-- ---- C.inj、C.injEq ----
def qiEqPlain (a b : QD) : QE := qiEq qiL1 a.dty (qiFv a) (qiFv b)

partial def qiAnd (es : List QE) : QE :=
  match es with
  | [] => qiC "True" []
  | [e] => e
  | e :: r => qeMkApp (qiC "And" []) [e, qiAnd r]

partial def qiAndIntro (es : List QE) (ps : List QE) : QE :=
  match es with
  | [] => qiC "True.intro" []
  | [_] => (match ps with
    | p :: _ => p
    | [] => qiC "True.intro" [])
  | e :: r => (match ps with
    | p :: s => qeMkApp (qiC "And.intro" []) [e, qiAnd r, p, qiAndIntro r s]
    | [] => qiC "True.intro" [])

def qiInj (env : QEnv) (ii : QII) (i : Nat) (c : String) : QLD :=
  (let ps := qiFvs ii.qpds;
   let fs := qiImpl (qiFields env c ps (qiFB i));
   let fs2 := qiRen (qiImpl (qiFields env c ps (qiFB2 i))) "_1";
   let prs := qiZip fs fs2;
   let eqs := prs.map (fun p => (match p with | (a, b) => qiEqPlain a b));
   let goal := qiAnd eqs;
   let lhs := qiCtorApp c ps fs;
   let rhs := qiCtorApp c ps fs2;
   let x := QD.mk 5700 "x" 0 (qiEq qiL1 (qiTy ii ps) lhs rhs);
   let hs := (qiIdx (prs.map (fun p => (match p with | (a, _) => a.dn))) 0).map (fun q => (match q with
     | (k, n) => (match prs.drop k with
       | (a, b) :: _ => QD.mk (5710 + k) (n ++ "_eq") 0 (qiEqOf a b)
       | [] => QD.mk (5710 + k) n 0 qiNat)));
   let pfs := (qiZip hs (prs.map (fun p => (match p with | (a, _) => a)))).map (fun q => (match q with
     | (h, a) => if qiDep a then (match qeArgs h.dty with
         | [ty, x1, _, x2] => qeMkApp (qiC "eq_of_heq" [qiL1]) [ty, x1, x2, qiFv h]
         | _ => qiFv h)
       else qiFv h));
   let bs := qiImpl ii.qpds ++ fs ++ fs2 ++ [x];
   qiThm (c ++ ".inj") (qPiFv bs goal)
     (qLamFv bs (qeMkApp (qiC (c ++ ".noConfusion") [QL.zero]) (ps ++ [goal] ++ qiFvs fs ++ qiFvs fs2 ++ [qiFv x, qLamFv hs (qiAndIntro eqs pfs)]))))

def qiGoalWith (ii : QII) (c : String) (ps : List QE) (fs fs2 : List QD) (k : Nat) (e : QE) : QE :=
  qiEq qiL1 (qiTy ii ps) (qiCtorApp c ps fs) (qeMkApp (qiC c []) (ps ++ qiFvs (fs.take k) ++ [e] ++ qiFvs (fs2.drop (k + 1))))

-- injEq 的證明：逐一用 Eq.ndrec 把右邊的欄位換成左邊的
partial def qiInjPf (ii : QII) (c : String) (ps : List QE) (fs : List QD) (fs2 : List QD) (k : Nat) (nx : Nat) : QE :=
  (let n := fs.length;
   let rest := (qiZip (fs.drop (k + 1)) (fs2.drop (k + 1))).map (fun p => (match p with | (a, b) => qiEqPlain a b));
   match fs.drop k with
   | [] => qiC "True.intro" []
   | a :: _ => (match fs2.drop k with
     | [] => qiC "True.intro" []
     | b :: _ =>
       (let y := QD.mk nx b.dn 0 a.dty;
        if k + 1 == n then
          qeMkApp (qiC "Eq.ndrec" [QL.zero, qiL1]) [a.dty, qiFv a, qLamFv [y] (qiGoalWith ii c ps fs fs2 k (qiFv y)), qeMkApp (qiC "Eq.refl" [qiL1]) [qiTy ii ps, qiCtorApp c ps fs], qiFv b]
        else
          (let inner := qiInjPf ii c ps fs fs2 (k + 1) (nx + 1);
           let m := if k + 2 == n then inner
             else (match fs.drop (k + 1) with
               | a2 :: _ => (match fs2.drop (k + 1) with
                 | b2 :: _ => qeMkApp (qiC "Lean.injEq_helper" []) [qiEqPlain a2 b2, qiAnd (rest.drop 1), qiGoalWith ii c ps fs fs2 (k + 1) (qiFv b2), inner]
                 | [] => inner)
               | [] => inner);
           qeMkApp (qiC "Eq.ndrec" [QL.zero, qiL1]) [a.dty, qiFv a, qLamFv [y] (qiArr (qiAnd rest) (qiGoalWith ii c ps fs fs2 k (qiFv y))), m, qiFv b]))))

def qiInjEq (env : QEnv) (ii : QII) (i : Nat) (c : String) : QLD :=
  (let ps := qiFvs ii.qpds;
   let fs := qiFields env c ps (qiFB i);
   let fs2 := qiRen (qiFields env c ps (qiFB2 i)) "_1";
   let eqs := (qiZip fs fs2).map (fun p => (match p with | (a, b) => qiEqPlain a b));
   let lhsEq := qiEq qiL1 (qiTy ii ps) (qiCtorApp c ps fs) (qiCtorApp c ps fs2);
   let goal := qiAnd eqs;
   let inj := qeMkApp (qiC (c ++ ".inj") []) (ps ++ qiFvs fs ++ qiFvs fs2);
   let pf := if fs.length == 1 then qiInjPf ii c ps fs fs2 0 5800
     else (match fs with
       | a :: _ => (match fs2 with
         | b :: _ => qeMkApp (qiC "Lean.injEq_helper" []) [qiEqPlain a b, qiAnd (eqs.drop 1), lhsEq, qiInjPf ii c ps fs fs2 0 5800]
         | [] => qiC "True.intro" [])
       | [] => qiC "True.intro" []);
   let bs := qiImpl ii.qpds ++ fs ++ fs2;
   qiThm (c ++ ".injEq") (qPiFv bs (qiEq qiL1 (QE.sort QL.zero) lhsEq goal))
     (qLamFv bs (qeMkApp (qiC "Eq.propIntro" []) [lhsEq, goal, inj, pf])))

-- ---- brecOn.eq（遞迴型別）----
def qiBrecEq (env : QEnv) (ii : QII) : QLD :=
  (let ps := qiFvs ii.qpds;
   let mo := qiMotiveD ii ps;
   let t := QD.mk 5900 "t" 0 (qiTy ii ps);
   let t2 := QD.mk 5901 "t" 0 (qiTy ii ps);
   let fF := QD.mk 5902 "F_1" 0 (qPiFv [t2] (qiArr (qeMkApp (qiC (ii.qin ++ ".below") [qiU]) (ps ++ [qiFv mo, qiFv t2])) (QE.app (qiFv mo) (qiFv t2))));
   let stmt := (fun x => qiEq qiU (QE.app (qiFv mo) x) (qeMkApp (qiC (ii.qin ++ ".brecOn") [qiU]) (ps ++ [qiFv mo, x, qiFv fF]))
     (qeMkApp (qiFv fF) [x, QE.proj "PProd" 1 (qeMkApp (qiC (ii.qin ++ ".brecOn.go") [qiU]) (ps ++ [qiFv mo, x, qiFv fF]))]));
   let x := QD.mk 5903 "x" 0 (qiTy ii ps);
   let mins := (qiIdx ii.qcs 0).map (fun p => (match p with
     | (i, c) =>
       (let fs := qiFields env c ps (qiFB i);
        let ca := qiCtorApp c ps fs;
        qiMinor fs (qeMkApp (qiC "Eq.refl" [qiU]) [QE.app (qiFv mo) ca, qeMkApp (qiC (ii.qin ++ ".brecOn") [qiU]) (ps ++ [qiFv mo, ca, qiFv fF])]))));
   let bs := qiImpl ii.qpds ++ [mo, t, fF];
   QLD.mk (ii.qin ++ ".brecOn.eq") 2 ["u"] (qPiFv bs (stmt (qiFv t)))
     (qLamFv bs (qeMkApp (qiC (ii.qin ++ ".casesOn") [QL.zero]) (ps ++ [qLamFv [x] (stmt (qiFv x)), qiFv t] ++ mins))))

-- 一個 inductive 的全部輔助常數（依真 Lean 的條件）
def qiAuxOf (env : QEnv) (n : String) : List QLD :=
  (let ii := qiInfo env n;
   let en := qiIsEnum env ii;
   let multi := ii.qcs.length > 1;
   let cis := qiIdx ii.qcs 0;
   let cl := kIn env.lcls n;
   let withF := cis.filter (fun p => (match p with | (i, c) => !((qiFields env c (qiFvs ii.qpds) (qiFB i)).isEmpty)));
   [qiRecOn env ii, qiCtorIdx env ii] ++ (if multi then [qiCtorIdxImpl ii] else []) ++
   [qiNCT env ii, qiNC env ii] ++
   (if en then [] else withF.map (fun p => (match p with | (i, c) => qiCtorNC env ii i c))) ++
   (if multi then [qiCET env ii, qiCE env ii] ++ cis.map (fun p => (match p with | (i, c) => qiCElim env ii i c)) else []) ++
   (if cl then [] else [qiSizeOf1 env ii, qiSizeOfInst ii] ++ cis.map (fun p => (match p with | (i, c) => qiSizeOfSpec env ii i c))) ++
   (if en || cl then [] else withF.map (fun p => (match p with | (i, c) => qiInj env ii i c)) ++ withF.map (fun p => (match p with | (i, c) => qiInjEq env ii i c))) ++
   (if qiIsRec env ii then [qiBrecEq env ii] else []))

-- 加進環境：區域常數與 @[reducible]
def qiAddRed (env : QEnv) (n : String) : QEnv :=
  (let h := (olName n).nh.toNat; { env with reds := env.reds.set! (h % 4096) (h :: qRedGet0 env.reds (h % 4096)) })

def qiAddLds (env : QEnv) (ds : List QLD) : QEnv :=
  ds.foldl (fun e d => (let e1 := { e with locs := d :: e.locs };
    if d.ldk == 1 && !(endsWithS d.ldn ".ctorIdx") && !(endsWithS d.ldn "._impl") then qiAddRed e1 d.ldn else e1)) env

-- I._sizeOf_inst 也是 instance（之後的型別的 sizeOf 要用到）
def qiSzReg (env : QEnv) (n : String) : QEnv :=
  if kIn env.lcls n then env
  else
    (let np := (qiInfo env n).qnp;
     { env with insts := ("SizeOf", (n ++ "._sizeOf_inst", (1000, (List.range np).map (fun i => np + i)))) :: env.insts })

def qiAux (env : QEnv) (ns : List String) : QEnv :=
  ns.foldl (fun e n => if qCKind (qFind e n) == 5 then qiSzReg (qiAddLds e (qiAuxOf e n)) n else e) env

-- ---- v3.16：依值 inductive（Elab VI）：inductive／structure／class 走依值 elaborator ----
-- 剖析出來的建構子或欄位：名稱、綁定子、型別（沒寫是 hole）、binder（欄位）
structure QIP where
  ipn : String
  ipbs : List QBd
  ipty : QX
  ipbi : Nat
  deriving Inhabited

-- elaborate 好的 inductive：名稱、universe 參數、參數個數、型別（∀ 參數 index, Sort l）、建構子（全名, 封閉型別）
structure QIT where
  itn : String
  itlps : List String
  itnp : Nat
  itty : QE
  itcs : List (String × QE)
  itst : Bool
  itcl : Bool
  itlarge : Bool
  deriving Inhabited

-- 記號串與位置
partial def qiToks (ts : TL) (acc : List (Tok × Nat)) : List (Tok × Nat) :=
  match ts with
  | TL.nil => acc.reverse
  | TL.cons t p r => (match t with
    | Tok.eof => acc.reverse
    | _ => qiToks r ((t, p) :: acc))

partial def qiOfToks (xs : List (Tok × Nat)) : TL :=
  match xs with
  | [] => TL.nil
  | (t, p) :: r => TL.cons t p (qiOfToks r)

def qiTokIs (x : Tok × Nat) (w : String) : Bool :=
  match x with
  | (t, _) => isKw t w || isSym t w

def qiOpenB (x : Tok × Nat) : Bool := qiTokIs x "(" || qiTokIs x "{" || qiTokIs x "[" || qiTokIs x "⦃" || qiTokIs x "⟨" || qiTokIs x "@["
def qiCloseB (x : Tok × Nat) : Bool := qiTokIs x ")" || qiTokIs x "}" || qiTokIs x "]" || qiTokIs x "⦄" || qiTokIs x "⟩"

-- 在括號深度 0 處切開：第一個 w 之前、之後
partial def qiCutAt (xs : List (Tok × Nat)) (ws : List String) (d : Nat) (acc : List (Tok × Nat)) : (List (Tok × Nat) × List (Tok × Nat)) :=
  match xs with
  | [] => (acc.reverse, [])
  | x :: r =>
    if d == 0 && ws.any (fun w => qiTokIs x w) then (acc.reverse, xs)
    else qiCutAt r ws (if qiOpenB x then d + 1 else if qiCloseB x && d > 0 then d - 1 else d) (x :: acc)

-- 位置 p 所在的欄（往回找換行）
partial def qiColOf (c : String) (p : Nat) (k : Nat) : Nat :=
  if k == 0 then p else if strByte c (k - 1) == 10 then p - k else qiColOf c p (k - 1)

partial def qiNlBetween (c : String) (a : Nat) (b : Nat) : Bool :=
  if a >= b then false else if strByte c a == 10 then true else qiNlBetween c (a + 1) b

-- structure 的欄位：每一行開頭（欄 col0）是一個新的欄位
partial def qiGroups (c : String) (xs : List (Tok × Nat)) (col0 : Nat) (prev : Nat) (cur : List (Tok × Nat)) (acc : List (List (Tok × Nat))) : List (List (Tok × Nat)) :=
  match xs with
  | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
  | (t, p) :: r =>
    (let first := p % 2 == 1;
     let col := (p % 1048576) / 2;
     if first && (col < col0 || isKw t "deriving") then (if cur.isEmpty then acc else cur.reverse :: acc).reverse
     else if first && col == col0 && !cur.isEmpty then qiGroups c r col0 p [(t, p)] (cur.reverse :: acc)
     else qiGroups c r col0 p ((t, p) :: cur) acc)

-- 欄位修飾（@[…]、protected、private）
partial def qiSkipMods (xs : List (Tok × Nat)) : List (Tok × Nat) :=
  match xs with
  | [] => []
  | x :: r =>
    if qiTokIs x "@[" then (match qiCutAt r ["]"] 0 [] with
      | (_, rest) => qiSkipMods (rest.drop 1))
    else if qiTokIs x "protected" || qiTokIs x "private" then qiSkipMods r
    else xs

-- 一個欄位群：`x y : T`、`x (a : A) : T`、`(x : T)`、`{x : T}`、`[x : T]`；`x := v`（改預設值）略過
def qiField (g0 : List (Tok × Nat)) : List QIP :=
  (let g := qiSkipMods g0;
   match g with
   | [] => []
   | x :: _ =>
     if qiTokIs x "(" || qiTokIs x "{" || qiTokIs x "[" || qiTokIs x "⦃" then
       (let b := qpBinders (qiOfToks g) [];
        b.pbs.map (fun d => QIP.mk d.bn [] d.bt d.bb))
     else
       (match qiCutAt g [":", ":=", "(", "{", "[", "⦃"] 0 [] with
        | (nms, rest) =>
          (let names := nms.map (fun p => (match p with | (t, _) => idText t));
           match rest with
           | [] => []
           | r0 :: _ =>
             if qiTokIs r0 ":=" then []
             else
               (let b := qpBinders (qiOfToks rest) [];
                if qTok b.pbr ":" then
                  (let t := qpTerm (restOf b.pbr);
                   names.map (fun n => QIP.mk n b.pbs (qMkPi b.pbs t.px) 0))
                else []))))

-- inductive 的建構子：`| c 綁定子 : T`（以深度 0 的 | 分開）
partial def qiCtors (xs : List (Tok × Nat)) (acc : List QIP) : List QIP :=
  match xs with
  | [] => acc.reverse
  | x :: r =>
    if qiTokIs x "|" then
      (match qiCutAt r ["|", "deriving"] 0 [] with
       | (seg0, rest) =>
         (let seg := qiSkipMods seg0;
          match seg with
          | [] => qiCtors rest acc
          | (t, _) :: sr =>
            (let b := qpBinders (qiOfToks sr) [];
             let ty := if qTok b.pbr ":" then (qpTerm (restOf b.pbr)).px else QX.hole;
             qiCtors rest (QIP.mk (idText t) b.pbs ty 0 :: acc))))
    else if qiTokIs x "deriving" then acc.reverse
    else qiCtors r acc

def qiNth (xs : List QD) (i : Nat) : QD :=
  match xs.drop i with
  | x :: _ => x
  | [] => QD.mk 0 "" 0 (QE.sort QL.zero)

partial def qiFlat (xss : List (List QL)) : List QL :=
  match xss with
  | [] => []
  | xs :: r => xs ++ qiFlat r

partial def qiFlatP (xss : List (List QIP)) : List QIP :=
  match xss with
  | [] => []
  | xs :: r => xs ++ qiFlatP r


-- 新的 universe 名稱（不與 ps 衝突）：u、u_1、u_2…
partial def qiFreshU (ps : List String) (i : Nat) : String :=
  (let n := if i == 0 then "u" else "u_" ++ toString i;
   if qMem ps n then qiFreshU ps (i + 1) else n)

def qiShort (n : String) : String :=
  match (n.splitOn ".").reverse with
  | x :: _ => x
  | [] => n

def qiBiImpl (bi : Nat) : Nat := if bi == 0 then 1 else bi

partial def qiTake (xs : List QE) (n : Nat) : List QE := if n == 0 then [] else (match xs with
  | [] => []
  | x :: r => x :: qiTake r (n - 1))

partial def qiDropE (xs : List QE) (n : Nat) : List QE := if n == 0 then xs else (match xs with
  | [] => []
  | _ :: r => qiDropE r (n - 1))

-- ---- kernel 常數 ----
-- 打開的參數與 index
structure QIK where
  kps : List QD
  kidx : List QD
  klv : QL
  deriving Inhabited

def qiKOpen (it : QIT) : QIK :=
  (let o := qiOpen it.itty 31000 0 it.itnp [];
   let o2 := qiOpen o.obody 31100 0 1000 [];
   QIK.mk o.ods o2.ods (match o2.obody with
     | QE.sort l => l
     | _ => QL.zero))

def qiTLs (it : QIT) : List QL := it.itlps.map (fun p => QL.param p)
def qiTC (it : QIT) : QE := QE.cn it.itn (qlsOf (qiTLs it))
def qiElimProp (it : QIT) (k : QIK) : Bool := !it.itlarge && (match qlNorm k.klv with
  | QL.zero => true
  | _ => false)
def qiMName (it : QIT) : String := qiFreshU it.itlps 0
def qiMLv (it : QIT) (k : QIK) : QL := if qiElimProp it k then QL.zero else QL.param (qiMName it)
def qiRecLps (it : QIT) (k : QIK) : List String := if qiElimProp it k then it.itlps else qiMName it :: it.itlps
def qiRecC (it : QIT) (k : QIK) : QE := QE.cn (it.itn ++ ".rec") (qlsOf ((qiRecLps it k).map (fun p => QL.param p)))

def qiMotive (it : QIT) (k : QIK) : QD :=
  QD.mk 31200 "motive" 1 (qPiFv (k.kidx.map (fun d => QD.mk d.did d.dn 0 d.dty))
    (QE.pi "t" 0 (qeMkApp (qiTC it) (qiFvs k.kps ++ qiFvs k.kidx)) (QE.sort (qiMLv it k))))

-- 建構子打開：欄位、結果的 index 引數
structure QICo where
  cfs : List QD
  cidx : List QE
  deriving Inhabited

def qiCOpen (it : QIT) (k : QIK) (cty : QE) (i : Nat) : QICo :=
  (let o := qiOpen (qiInstPs cty (qiFvs k.kps)) (32000 + 1000 * i) 0 1000 [];
   QICo.mk o.ods (qiDropE (qeArgs o.obody) it.itnp))

-- 遞迴欄位：(ys, index 引數)
def qiRecF (it : QIT) (f : QD) (base : Nat) : Option (List QD × List QE) :=
  (let o := qiOpen f.dty base 0 1000 [];
   match qeHead o.obody with
   | QE.cn n _ => if strEq n it.itn then some (o.ods, qiDropE (qeArgs o.obody) it.itnp) else none
   | _ => none)

def qiMApp (mo : QD) (js : List QE) (x : QE) : QE := qeMkApp (QE.fv mo.did) (js ++ [x])

-- 欄位的 ih（綁定子）與 ih 的值（rec 規則用）
partial def qjIhs (it : QIT) (k : QIK) (mo : QD) (mins : List QE) (fs : List QD) (i : Nat) (j : Nat) : List (QD × QE) :=
  match fs with
  | [] => []
  | f :: r =>
    (match qiRecF it f (40000 + 1000 * i + 50 * j) with
     | some (ys, js) =>
       (let fy := qeMkApp (QE.fv f.did) (qiFvs ys);
        (QD.mk (33000 + 1000 * i + j) (f.dn ++ "_ih") 0 (qPiFv ys (qiMApp mo js fy)),
         qLamFv ys (qeMkApp (qiRecC it k) (qiFvs k.kps ++ [QE.fv mo.did] ++ mins ++ js ++ [fy]))) :: qjIhs it k mo mins r i (j + 1))
     | none => qjIhs it k mo mins r i (j + 1))

def qiCtorE (it : QIT) (k : QIK) (cn : String) (fs : List QD) : QE := qeMkApp (QE.cn cn (qlsOf (qiTLs it))) (qiFvs k.kps ++ qiFvs fs)

partial def qiIdxs (cs : List (String × QE)) (i : Nat) : List (Nat × (String × QE)) :=
  match cs with
  | [] => []
  | c :: r => (i, c) :: qiIdxs r (i + 1)

def qiMinors (it : QIT) (k : QIK) (mo : QD) : List QD :=
  (qiIdxs it.itcs 0).map (fun p => (match p with
    | (i, (cn, cty)) =>
      (let co := qiCOpen it k cty i;
       let ihs := (qjIhs it k mo [] co.cfs i 0).map (fun q => (match q with | (d, _) => d));
       QD.mk (31300 + i) (qiShort cn) 0 (qPiFv (co.cfs ++ ihs) (qiMApp mo co.cidx (qiCtorE it k cn co.cfs))))))

def qiMajor (it : QIT) (k : QIK) : QD := QD.mk 31250 "t" 0 (qeMkApp (qiTC it) (qiFvs k.kps ++ qiFvs k.kidx))

def qiRecTy (it : QIT) (k : QIK) : QE :=
  (let mo := qiMotive it k;
   let t := qiMajor it k;
   qPiFv (qiImpl k.kps ++ [mo] ++ qiMinors it k mo ++ qiImpl k.kidx ++ [t]) (qiMApp mo (qiFvs k.kidx) (QE.fv t.did)))

def qiRules (md : String) (it : QIT) (k : QIK) : List OV :=
  (let mo := qiMotive it k;
   let mins := qiMinors it k mo;
   (qiIdxs it.itcs 0).map (fun p => (match p with
     | (i, (cn, cty)) =>
       (let co := qiCOpen it k cty i;
        let ihv := (qjIhs it k mo (qiFvs mins) co.cfs i 0).map (fun q => (match q with | (_, v) => v));
        let mi := qiNth mins i;
        let rhs := qLamFv (qiImpl k.kps ++ [mo] ++ mins ++ co.cfs) (qeMkApp (QE.fv mi.did) (qiFvs co.cfs ++ ihv));
        OV.ctor 0 (olList [(olName cn).nv, OV.sc co.cfs.length, (kOfE md rhs).kv]) ByteArray.empty))))

def qiIsRecT (it : QIT) (k : QIK) : Bool :=
  (qiIdxs it.itcs 0).any (fun p => (match p with
    | (i, (_, cty)) => !((qjIhs it k (qiMotive it k) [] (qiCOpen it k cty i).cfs i 0).isEmpty)))

def qiIsReflT (it : QIT) (k : QIK) : Bool :=
  (qiIdxs it.itcs 0).any (fun p => (match p with
    | (i, (_, cty)) => (qiCOpen it k cty i).cfs.any (fun f => (match qiRecF it f 49000 with
      | some (ys, _) => !ys.isEmpty
      | none => false))))

def qiKFlag (it : QIT) (k : QIK) : Bool :=
  (match qlNorm k.klv with
   | QL.zero => true
   | _ => false) && (match it.itcs with
   | [(_, cty)] => (qiCOpen it k cty 0).cfs.isEmpty
   | _ => false)

-- 型別、建構子、遞迴子的 ConstantInfo
def qiKConsts (md : String) (it : QIT) : List (String × OV) :=
  (let k := qiKOpen it;
   let ind := OV.ctor 5 (olList [OV.ctor 0 (olList [kCVal it.itn it.itlps (kOfE md it.itty), OV.sc it.itnp, OV.sc k.kidx.length,
       kNames [it.itn], kNames (it.itcs.map (fun c => (match c with | (n, _) => n))), OV.sc 0])
       (olBytes [if qiIsRecT it k then 1 else 0, 0, if qiIsReflT it k then 1 else 0])]) ByteArray.empty;
   let ctors := (qiIdxs it.itcs 0).map (fun p => (match p with
     | (i, (cn, cty)) => (cn, OV.ctor 6 (olList [OV.ctor 0 (olList [kCVal cn it.itlps (kOfE md cty), (olName it.itn).nv, OV.sc i, OV.sc it.itnp,
         OV.sc (qiCOpen it k cty i).cfs.length]) (olBytes [0])]) ByteArray.empty)));
   let recv := OV.ctor 7 (olList [OV.ctor 0 (olList [kCVal (it.itn ++ ".rec") (qiRecLps it k) (kOfE md (qiRecTy it k)), kNames [it.itn],
       OV.sc it.itnp, OV.sc k.kidx.length, OV.sc 1, OV.sc it.itcs.length, kListOV (qiRules md it k)])
       (olBytes [if qiKFlag it k then 1 else 0, 0])]) ByteArray.empty;
   (it.itn, ind) :: ctors ++ [(it.itn ++ ".rec", recv)])

-- casesOn：∀ {參數} {motive} {index} (t) (分支：沒有 ih), motive index t := T.rec 參數 motive (fun 欄位 ih => 分支 欄位) index t
def qiCasesOn (it : QIT) : QLD :=
  (let k := qiKOpen it;
   let mo := qiMotive it k;
   let t := qiMajor it k;
   let alts := (qiIdxs it.itcs 0).map (fun p => (match p with
     | (i, (cn, cty)) =>
       (let co := qiCOpen it k cty i;
        let ihs := (qjIhs it k mo [] co.cfs i 0).map (fun q => (match q with | (d, _) => d));
        let m := QD.mk (31500 + i) (qiShort cn) 0 (qPiFv co.cfs (qiMApp mo co.cidx (qiCtorE it k cn co.cfs)));
        (m, if (co.cfs ++ ihs).isEmpty then QE.fv m.did else qLamFv (co.cfs ++ ihs) (qeMkApp (QE.fv m.did) (qiFvs co.cfs))))));
   let ms := alts.map (fun q => (match q with | (m, _) => m));
   let bs := qiImpl k.kps ++ [mo] ++ qiImpl k.kidx ++ [t] ++ ms;
   QLD.mk (it.itn ++ ".casesOn") 1 (qiRecLps it k) (qPiFv bs (qiMApp mo (qiFvs k.kidx) (QE.fv t.did)))
     (qLamFv bs (qeMkApp (qiRecC it k) (qiFvs k.kps ++ [QE.fv mo.did] ++ alts.map (fun q => (match q with | (_, v) => v)) ++ qiFvs k.kidx ++ [QE.fv t.did]))))

def qiPjApp (it : QIT) (k : QIK) (self : QD) (d : QD) : QE := qeMkApp (QE.cn (it.itn ++ "." ++ d.dn) (qlsOf (qiTLs it))) (qiFvs k.kps ++ [QE.fv self.did])

-- 投影：S.f : ∀ {參數} (self : S 參數), 欄位型別（前面的欄位換成投影） := fun 參數 self => self.i
partial def qiProjs (it : QIT) (k : QIK) (self : QD) (fs : List QD) (prev : List QD) (i : Nat) : List QLD :=
  match fs with
  | [] => []
  | f :: r =>
    (let ty := prev.foldl (fun e d => qReplFv e d.did (qiPjApp it k self d)) f.dty;
     let psT := k.kps.map (fun d => QD.mk d.did d.dn (qiBiImpl d.dbi) d.dty);
     let psV := k.kps.map (fun d => QD.mk d.did d.dn 0 d.dty);
     QLD.mk (it.itn ++ "." ++ f.dn) 1 it.itlps (qPiFv (psT ++ [self]) ty) (qLamFv (psV ++ [QD.mk self.did self.dn 0 self.dty]) (QE.proj it.itn i (QE.fv self.did)))
       :: qiProjs it k self r (prev ++ [f]) (i + 1))

def qiProjLds (it : QIT) : List QLD :=
  if !it.itst then []
  else (match it.itcs with
    | [(_, cty)] =>
      (let k := qiKOpen it;
       let co := qiCOpen it k cty 0;
       let self := QD.mk 31700 "self" (if it.itcl then 3 else 0) (qeMkApp (qiTC it) (qiFvs k.kps));
       qiProjs it k self co.cfs [] 0)
    | _ => [])

def qiFieldNames (it : QIT) : List String :=
  match it.itcs with
  | [(_, cty)] => (qiCOpen it (qiKOpen it) cty 0).cfs.map (fun d => d.dn)
  | _ => []

-- 記憶體模組的擴充項目：structureExt、projectionFnInfoExt
def qiStructEnts (it : QIT) : List OV :=
  if !it.itst then []
  else
    (let fs := qiFieldNames it;
     let cn := (match it.itcs with
       | (c, _) :: _ => c
       | [] => "");
     let si := OV.ctor 0 (olList [(olName it.itn).nv, OV.arr (olList (fs.map (fun f => (olName f).nv))),
       OV.arr (olList ((kSortE (kToEn (fs.map (fun f => (f, kSFieldOV it.itn f))))).map (fun e => e.ev))), OV.arr (olList [])]) ByteArray.empty;
     let pis := (qiIdxs (fs.map (fun f => (f, QE.sort QL.zero))) 0).map (fun p => (match p with
       | (j, (f, _)) => (it.itn ++ "." ++ f, OV.ctor 0 (olList [(olName cn).nv, OV.sc it.itnp, OV.sc j]) (olBytes [if it.itcl then 1 else 0]))));
     [olEntry "_private.Lean.Structure.0.Lean.structureExt" [si], olEntry "Lean.projectionFnInfoExt" (kSortedPairs pis)])

-- ---- elaborate ----
structure QIE where
  ieok : Bool
  ieerr : String
  iet : QIT
  deriving Inhabited

def qiFail (m : String) : QIE := QIE.mk false m (QIT.mk "" [] 0 (QE.sort QL.zero) [] false false false)

-- 建構子型別（參數已在 ctx 裡），不認識的小寫名稱照 Lean 的 autoImplicit 加成 {x : _}
partial def qiElabCtor (s : QS) (bs : List QBd) (ty : QX) (pre : List QBd) (fuel : Nat) : QER :=
  (let r := qElabType s (qMkPi (pre ++ bs) ty);
   let r2 := QER.mk r.ee r.et (qSynthFinal r.es);
   match r2.es.err.splitOn "不認識的名稱 " with
   | [a, x] => if fuel > 0 && strEq a "" && !(strEq x "") && (x.splitOn ".").length == 1 && !(pre.any (fun d => strEq d.bn x))
       then qiElabCtor s bs ty (pre ++ [QBd.mk x 1 QX.hole]) (fuel - 1)
       else r2
   | _ => r2)

-- 欄位的 sort level（結果 universe 的推斷）；用到暫時的 ‹r› 的略過
partial def qiFieldLvls (s : QS) (t : QE) (acc : List QL) : List QL :=
  match t with
  | QE.pi n bi d b =>
    (let l := (match qWhnf s (qInfer s d) with
       | QE.sort lv => [qlIM s lv]
       | _ => []);
     let s2 := qSrAddFv s n bi d;
     qiFieldLvls s2 (qeInst b 0 (QE.fv s.nx)) (acc ++ (l.filter (fun x => !(qMem (qLParams x []) "‹r›")))))
  | _ => acc

partial def qiLvMax (ls : List QL) : QL :=
  match ls with
  | [] => QL.succ QL.zero
  | l :: r => QL.max l (qiLvMax r)

-- 唯一建構子的每個欄位都是 Prop 或出現在結果的 index 裡 → Prop 也可以大消去
partial def qiLargeOk (s : QS) (t : QE) (ds : List QD) : Bool :=
  match t with
  | QE.pi n bi d b =>
    (let isP := (match qWhnf s (qInfer s d) with
       | QE.sort lv => (match qlNorm (qlIM s lv) with
         | QL.zero => true
         | _ => false)
       | _ => false);
     let s2 := qSrAddFv s n bi d;
     let fd := QD.mk s.nx n bi d;
     if isP then qiLargeOk s2 (qeInst b 0 (QE.fv s.nx)) ds else qiLargeOk s2 (qeInst b 0 (QE.fv s.nx)) (fd :: ds))
  | _ => ds.all (fun d => (qeArgs t).any (fun a => (match a with
    | QE.fv i => i == d.did
    | _ => false)))

partial def qiElabCtors (s : QS) (nm : String) (np : Nat) (ps : List QD) (cps : List QIP) (acc : List (String × QE)) : (String × List (String × QE)) :=
  match cps with
  | [] => ("", acc.reverse)
  | c :: r =>
    (let ty := (match c.ipty with
       | QX.hole => ps.foldl (fun a d => QX.app a (QX.id d.dn false)) (QX.id nm false)
       | t => t);
     let er := qiElabCtor s c.ipbs ty [] 16;
     if !(strEq er.es.err "") then (qiShort c.ipn ++ ": " ++ er.es.err, [])
     else
       (let t := qeIM er.es er.ee;
        if qeAnyMv t then (qiShort c.ipn ++ ": 無法推導出建構子的型別", [])
        else qiElabCtors s nm np ps r ((c.ipn, qPiFv (ps.map (fun d => QD.mk d.did d.dn (qiBiImpl d.dbi) d.dty)) t) :: acc)))

def qiFixR (auto : Bool) (lv : QL) (e : QE) : QE := if auto then qeInstL e ["‹r›"] [lv] else e

def qiElab (s0 : QS) (nm : String) (bs0 : List QBd) (ty : QX) (cps : List QIP) (vs : List QBd) (isSt : Bool) (isCl : Bool) : QIE :=
  (let nmc := nm.splitOn ".";
   let pre := String.intercalate "." (nmc.take (nmc.length - 1));
   let sx := if strEq pre "" || strEq pre s0.env.cns then s0 else { s0 with env := { s0.env with cns := pre } };
   let auto := (match ty with
     | QX.hole => true
     | _ => false);
   let tyX := if auto then QX.sort false (QL.param "‹r›") else ty;
   let ids := cps.foldl (fun a c => qxIds c.ipty (c.ipbs.foldl (fun a2 d => qxIds d.bt a2) a)) (qxIds tyX (bs0.foldl (fun a d => qxIds d.bt a) []));
   let ha := qHdrAuto sx nm 1 bs0 tyX (qPickVars vs ids) 16;
   let s1 := qSynthFinal ha.htr.es;
   if !(strEq s1.err "") then qiFail s1.err
   else
     (let t0 := qeIM s1 ha.htr.ee;
      if qeAnyMv t0 then qiFail "無法推導出型別"
      else
        (let np := ha.hbs.length;
         let s1r := { s1 with env := { s1.env with locs := QLD.mk nm 0 [] t0 (QE.sort QL.zero) :: s1.env.locs } };
         let o := qSrOpenPiN s1r t0 np [];
         match qiElabCtors o.ost nm np o.ods cps [] with
         | (err, cs0) =>
           if !(strEq err "") then qiFail err
           else
             (let lv := qlNorm (qiLvMax (qiFlat (cs0.map (fun c => (match c with
                 | (_, ct) => qiFieldLvls o.ost (qiInstPs ct (qiFvs o.ods)) [])))));
              let t1 := qiFixR auto lv t0;
              let cs1 := cs0.map (fun c => (match c with | (n, ct) => (n, qiFixR auto lv ct)));
              let lps := qOrderLps s0.env.univs (cs1.foldl (fun a c => (match c with | (_, ct) => qEParams ct a)) (qEParams t1 []));
              let ls := qlsOf (lps.map (fun p => QL.param p));
              let cs2 := cs1.map (fun c => (match c with | (n, ct) => (n, qeRenCn ct nm nm ls)));
              let large := (match cs2 with
                | [] => true
                | [(_, ct)] => qiLargeOk o.ost (qiInstPs ct (qiFvs o.ods)) []
                | _ => false);
              QIE.mk true "" (QIT.mk nm lps np t1 cs2 isSt isCl large)))))

-- 加進環境：kernel 常數做成記憶體模組，casesOn、投影、輔助常數加進區域常數
def qiAddInd (s : QS) (it : QIT) : QS :=
  (let ks := qiKConsts s.env.mdn it;
   let bs := olFile "_lean0_ind" (olModuleDataK (ks.map (fun p => (match p with | (n, _) => (olName n).nv))) (ks.map (fun p => (match p with | (_, v) => v))) [] (qiStructEnts it));
   let e0 := s.env;
   let e1 := qAddMod { e0 with qkc := e0.qkc ++ ks, qkent := e0.qkent ++ [it.itn], knm := e0.knm ++ ks.map (fun p => (match p with | (n, _) => n)), lcls := if it.itcl then it.itn :: e0.lcls else e0.lcls } [ofMk bs];
   let e2 := qiAddLds e1 ([qiCasesOn it] ++ qiProjLds it);
   qSetEnv s (qiAux e2 [it.itn]))

-- structure／class：欄位成為唯一建構子（預設 mk，或 `名稱 ::`）的綁定子
def qiCmdSt (s : QS) (c : String) (nm : String) (hdr : List (Tok × Nat)) (body0 : List (Tok × Nat)) (vs : List QBd) (kw : String) : (QS × String) :=
  (let b := qpBinders (qiOfToks hdr) [];
   let ty := if qTok b.pbr ":" then qpTerm (restOf b.pbr) else QP.mk QX.hole b.pbr;
   if !(isEof (tokOf ty.pr)) then (s, nm ++ ": 錯誤: 無法剖析 " ++ qTokStr (tokOf ty.pr) ++ "\n")
   else
     (let body1 := (match body0 with
        | x :: r => if qiTokIs x "where" then r else body0
        | [] => []);
      let cm := (match body1 with
        | (t, _) :: y :: r => if qiTokIs y "::" then (idText t, r) else ("mk", body1)
        | _ => ("mk", body1));
      match cm with
      | (cn, body) =>
        (let col0 := (match body with
           | (_, p) :: _ => (p % 1048576) / 2
           | [] => 0);
         let gs := qiGroups c body col0 0 [] [];
         let fs := qiFlatP (gs.map qiField);
         let ctor := QIP.mk (nm ++ "." ++ cn) (fs.map (fun f => QBd.mk f.ipn f.ipbi f.ipty)) QX.hole 0;
         let r := qiElab s nm b.pbs ty.px [ctor] vs true (strEq kw "class");
         if !r.ieok then (s, nm ++ ": 錯誤: " ++ r.ieerr ++ "\n") else (qiAddInd s r.iet, ""))))


-- 命令：inductive／structure／class（kw）；ts 從關鍵字開始，c 是命令文字（記號位置的基準）
def qiCmd (s : QS) (c : String) (ts : TL) (vs : List QBd) (kw : String) : (QS × String) :=
  (let xs := qiToks (restOf ts) [];
   match xs with
   | [] => (s, "錯誤: 需要名稱\n")
   | (nt, _) :: rest =>
     (let nm := qFullName s.env (idText nt);
      if strEq kw "inductive" then
        (match qiCutAt rest ["where", "|", "deriving"] 0 [] with
         | (hdr, body) =>
           (let b := qpBinders (qiOfToks hdr) [];
            let ty := if qTok b.pbr ":" then qpTerm (restOf b.pbr) else QP.mk QX.hole b.pbr;
            if !(isEof (tokOf ty.pr)) then (s, nm ++ ": 錯誤: 無法剖析 " ++ qTokStr (tokOf ty.pr) ++ "\n")
            else
              (let cps := (qiCtors body []).map (fun p => QIP.mk (nm ++ "." ++ p.ipn) p.ipbs p.ipty p.ipbi);
               let r := qiElab s nm b.pbs ty.px cps vs false false;
               if !r.ieok then (s, nm ++ ": 錯誤: " ++ r.ieerr ++ "\n") else (qiAddInd s r.iet, ""))))
      else
        (match qiCutAt rest ["where", "extends", "deriving"] 0 [] with
         | (hdr, body0) =>
           (match body0 with
            | x :: _ => if qiTokIs x "extends" then (s, nm ++ ": 錯誤: 還不支援 extends\n") else qiCmdSt s c nm hdr body0 vs kw
            | [] => qiCmdSt s c nm hdr body0 vs kw))))

-- ---- v3.11：instance 宣告 ----
-- 名稱（照 Lean.Elab.DeclNameGen）：型別先「篩選」（只留顯式引數與型別引數、依賴的綁定子型別換成 _），再依序串起常數名稱
def qnTypeFormer (env : QEnv) (a : QE) : Bool :=
  match a with
  | QE.sort _ => false
  | QE.pi _ _ _ _ => true
  | _ => (match qeHead a with
    | QE.cn c _ => qCKind (qFind env c) == 5
    | _ => false)

mutual
partial def qnWin (env : QEnv) (e : QE) : QE :=
  match e with
  | QE.app _ _ =>
    (let h := qeHead e;
     let args := qeArgs e;
     let fty := (match h with
       | QE.cn c _ => qCType (qFind env c)
       | _ => QE.bv 0);
     qnWinArgs env (qnWin env h) fty args)
  | QE.pi n bi t b => QE.pi n bi (if qeHasBv b 0 then QE.bv 0 else qnWin env t) (qnWin env b)
  | QE.lam _ _ _ b => qnWin env b
  | QE.lete _ _ _ b => qnWin env b
  | QE.sort l => (match l with
    | QL.zero => QE.sort QL.zero
    | QL.succ _ => QE.sort (QL.succ QL.zero)
    | _ => QE.sort (QL.param "u"))
  | QE.cn n _ => QE.cn n (qlsOf [])
  | _ => QE.bv 0

partial def qnWinArgs (env : QEnv) (f : QE) (fty : QE) (args : List QE) : QE :=
  match args with
  | [] => f
  | a :: r => (match fty with
    | QE.pi _ bi _ b => qnWinArgs env (if bi == 0 || qnTypeFormer env a then QE.app f (qnWin env a) else f) b r
    | _ => qnWinArgs env (QE.app f (qnWin env a)) fty r)
end

structure QNS where
  nstr : String
  nseen : List QE
  ncs : List String
  deriving Inhabited

partial def qnSeen (xs : List QE) (e : QE) : Bool :=
  match xs with
  | [] => false
  | x :: r => qeEqS x e || qnSeen r e

def qnLast (n : String) : String :=
  match (n.splitOn ".").reverse with
  | x :: _ => x
  | [] => n

mutual
partial def qnCore (e : QE) (om : Bool) (st : QNS) : QNS :=
  if qnSeen st.nseen e then { st with nstr := "" }
  else
    (let r := qnCore1 e om st;
     { r with nseen := e :: r.nseen })

partial def qnCore1 (e : QE) (om : Bool) (st : QNS) : QNS :=
  match e with
  | QE.cn n _ => QNS.mk (String.capitalize (qnLast n)) st.nseen (n :: st.ncs)
  | QE.app f x =>
    (let a := qnCore f false st;
     let b := qnCore x false a;
     { b with nstr := a.nstr ++ b.nstr })
  | QE.pi _ _ t b =>
    (let a := qnCore t false st;
     if om && strEq a.nstr "" then qnCore b true a
     else (let c := qnCore b false a; { c with nstr := "Forall" ++ a.nstr ++ c.nstr }))
  | QE.sort l => (match l with
    | QL.zero => { st with nstr := "Prop" }
    | QL.succ _ => { st with nstr := "Type" }
    | _ => { st with nstr := "Sort" })
  | _ => { st with nstr := "" }
end

-- 頂層的 ∀：本體先，綁定子型別有名字就加 "Of…"
partial def qnAux (e : QE) (st : QNS) : (List String × (String × QNS)) :=
  match e with
  | QE.pi _ _ t b =>
    (match qnAux b st with
     | (fs, (sb, st1)) =>
       (let st2 := qnCore t true st1;
        if strEq st2.nstr "" then (fs, (sb, st2)) else (("Of" ++ st2.nstr) :: fs, (sb, st2))))
  | _ => (let r := qnCore e false st; ([], (r.nstr, r)))

partial def qnUnused (env : QEnv) (n : String) (i : Nat) : String :=
  (let m := if i == 0 then n else n ++ "_" ++ toString i;
   if (qFind env (qFullName env m)).qok then qnUnused env n (i + 1) else m)

def qnDecap (s : String) : String := if strLen s == 0 then s else String.toLower (strSub s 0 1) ++ strSub s 1 (strLen s)

def qInstName (env : QEnv) (t : QE) : String :=
  (let w := qnWin env t;
   match qnAux w (QNS.mk "" [] []) with
   | (fs, (sb, st)) =>
     (let nm := "inst" ++ sb ++ String.join fs;
      let isLoc := st.ncs.any (fun c => kIn env.knm c || env.locs.any (fun d => strEq d.ldn c));
      let root := (match env.mdn.splitOn "." with
        | r :: _ => r
        | [] => "");
      qnUnused env (if isLoc || strEq root "" then nm else nm ++ "_" ++ qnDecap root) 0))

-- where 之後的欄位：每個欄位從與第一個欄位相同的縮排開始
partial def qnIndent (l : String) (i : Nat) : Nat :=
  if i < strLen l && strEq (strSub l i (i + 1)) " " then qnIndent l (i + 1) else i

def qnWs (b : Nat) : Bool := b == 32 || b == 9 || b == 13 || b == 10

partial def qnBlankAt (l : String) (i : Nat) : Bool :=
  if i < strLen l then (if qnWs (strByte l i) then qnBlankAt l (i + 1) else false) else true

def qnBlank (l : String) : Bool := qnBlankAt l 0

partial def qnREnd (l : String) (j : Nat) : Nat :=
  if 0 < j && qnWs (strByte l (j - 1)) then qnREnd l (j - 1) else j

def qnRTrim (l : String) : String := strSub l 0 (qnREnd l (strLen l))

partial def qnChunks (ls : List String) (ind : Nat) (cur : String) (acc : List String) : List String :=
  match ls with
  | [] => (if strEq cur "" then acc else cur :: acc).reverse
  | l :: r =>
    if qnBlank l then qnChunks r ind cur acc
    else if qnIndent l 0 <= ind then qnChunks r ind l (if strEq cur "" then acc else cur :: acc)
    else qnChunks r ind (cur ++ "\n" ++ l) acc

partial def qnAfterWhere (ls : List String) : List String :=
  match ls with
  | [] => []
  | l :: r => if endsWithS (qnRTrim l) "where" then r else qnAfterWhere r

-- 一個欄位 f bs := v，回傳 (f, fun bs => v)
def qnField (ts : TL) : Option (String × QX) :=
  match tokOf ts with
  | Tok.id f =>
    (let b := qpBinders (restOf ts) [];
     if !(qTok b.pbr ":=") then none
     else (let v := qpTerm (restOf b.pbr); some (f, qMkFn b.pbs v.px)))
  | _ => none

-- { f := v, … }
partial def qnBraces (ts : TL) (acc : List (String × QX)) : Option (List (String × QX)) :=
  if qTok ts "}" then some acc.reverse
  else
    (match tokOf ts with
     | Tok.id f =>
       (let b := qpBinders (restOf ts) [];
        if !(qTok b.pbr ":=") then none
        else
          (let v := qpTerm (restOf b.pbr);
           let acc2 := (f, qMkFn b.pbs v.px) :: acc;
           if qTok v.pr "," then qnBraces (restOf v.pr) acc2
           else if qTok v.pr "}" then some acc2.reverse
           else none))
     | _ => none)

-- ⟨a, b, …⟩
partial def qnAngles (ts : TL) (acc : List QX) : Option (List QX) :=
  if qTok ts "⟩" then some acc.reverse
  else
    (let v := qpTerm ts;
     if qTok v.pr "," then qnAngles (restOf v.pr) (v.px :: acc)
     else if qTok v.pr "⟩" then some (v.px :: acc).reverse
     else none)

partial def qnXHead (x : QX) : String :=
  match x with
  | QX.app f _ => qnXHead f
  | QX.id n _ => n
  | _ => ""

partial def qnFieldVals (fs : List (String × String)) (vs : List (String × QX)) : Option (List QX) :=
  match fs with
  | [] => some []
  | (f, _) :: r => (match vs.filter (fun p => (match p with | (g, _) => strEq g f)) with
    | (_, v) :: _ => (match qnFieldVals r vs with
      | some xs => some (v :: xs)
      | none => none)
    | [] => none)

partial def qnTopPis (e : QE) (i : Nat) (acc : List Nat) : (List Nat × QE) :=
  match e with
  | QE.pi _ bi _ b => qnTopPis b (i + 1) (if bi == 3 then acc ++ [i] else acc)
  | _ => (acc, e)

def qnPrio (ts0 : TL) : (Nat × TL) :=
  if qTok ts0 "(" && qTokW (restOf ts0) "priority" then
    (match tokOf (restOf (restOf (restOf ts0))) with
     | Tok.num n => (n, restOf (restOf (restOf (restOf (restOf ts0)))))
     | _ => (1000, ts0))
  else (1000, ts0)

def qnNameTok (ts1 : TL) : (String × TL) :=
  match tokOf ts1 with
  | Tok.id x => if qIsKwd x then ("", ts1) else (x, restOf ts1)
  | _ => ("", ts1)

def qnMkApp (mk : QX) (xs : List QX) : QX := xs.foldl (fun f a => QX.app f a) mk

partial def qnSomes (os : List (Option (String × QX))) (acc : List (String × QX)) : Option (List (String × QX)) :=
  match os with
  | [] => some acc.reverse
  | o :: r => (match o with
    | some x => qnSomes r (x :: acc)
    | none => none)

def qnWhereVal (c : String) (flds : List (String × String)) (mk : QX) : Option QX :=
  (let ls := qnAfterWhere (c.splitOn "\n");
   let ind := (match ls.filter (fun l => !(qnBlank l)) with
     | l :: _ => qnIndent l 0
     | [] => 0);
   match qnSomes ((qnChunks ls ind "" []).map (fun t => qnField (lexFrom t 0))) [] with
   | some ps => (match qnFieldVals flds ps with
     | some xs => some (qnMkApp mk xs)
     | none => none)
   | none => none)

def qnAssignVal (r : TL) (flds : List (String × String)) (mk : QX) : Option QX :=
  if qTok r "⟨" then
    (match qnAngles (restOf r) [] with
     | some xs => some (qnMkApp mk xs)
     | none => none)
  else if qTok r "{" then
    (match qnBraces (restOf r) [] with
     | some ps => (match qnFieldVals flds ps with
       | some xs => some (qnMkApp mk xs)
       | none => none)
     | none => none)
  else (let v := qpTerm r; if isEof (tokOf v.pr) then some v.px else none)

def qInstDone (o : QCO) (cls : String) (prio : Nat) : QCO :=
  if !(strEq o.ostr "") then o
  else
    (match o.ost.env.locs with
     | d :: _ =>
       (let so := (qnTopPis d.ldt 0 []).fst;
        let e2 := o.ost.env;
        QCO.mk (qSetEnv o.ost { e2 with insts := (cls, (d.ldn, (prio, so))) :: e2.insts, lins := d.ldn :: e2.lins }) "" o.ovars o.ostk)
     | [] => o)

def qInstGenName (s : QS) (b : QPB) (ty : QX) (v : QX) (vs : List QBd) (stk : List QSc) : String :=
  (let o := qDeclElab s 1 false "_lean0_inst" b.pbs ty v vs stk;
   if !(strEq o.ostr "") then ""
   else (match o.ost.env.locs with
     | d :: _ => qInstName s.env d.ldt
     | [] => ""))

-- instance 型別的 cleanupOfNat：`OfNat T 0` 的 0 用原始字面值（名稱照未清理前產生）
partial def qnCleanOfNat (env : QEnv) (x : QX) : QX :=
  match x with
  | QX.app f a =>
    (match (f, a) with
     | (QX.app (QX.id h _) _, QX.num n) =>
       if strEq (qResolve env h) "OfNat" then QX.app (qnCleanOfNat env f) (QX.pre (QE.lit n) (QE.cn "Nat" QLs.nil))
       else QX.app (qnCleanOfNat env f) (qnCleanOfNat env a)
     | _ => QX.app (qnCleanOfNat env f) (qnCleanOfNat env a))
  | QX.pi n bi t b => QX.pi n bi (qnCleanOfNat env t) (qnCleanOfNat env b)
  | _ => x

def qInstCmd (s : QS) (c : String) (ts0 : TL) (vs : List QBd) (stk : List QSc) : QCO :=
  (let env := s.env;
   let pr := qnPrio ts0;
   let nmP := qnNameTok pr.snd;
   let b := qpBinders nmP.snd [];
   if !(qTok b.pbr ":") then QCO.mk s "錯誤: instance 需要型別\n" vs stk
   else
     (let tyP := qpTerm (restOf b.pbr);
      let cls := qResolve env (qnXHead tyP.px);
      let flds := (match qStLook env.sts cls with
        | some l => l
        | none => []);
      let mk := QX.id (cls ++ ".mk") false;
      let vO := if qTok tyP.pr "where" then qnWhereVal c flds mk else if qTok tyP.pr ":=" then qnAssignVal (restOf tyP.pr) flds mk else none;
      match vO with
      | none => QCO.mk s "錯誤: 無法剖析 instance 的值（或缺少欄位）\n" vs stk
      | some v =>
        (let nm := if strEq nmP.fst "" then qInstGenName s b tyP.px v vs stk else nmP.fst;
         if strEq nm "" then QCO.mk s "錯誤: instance 的值無法 elaborate\n" vs stk
         else qInstDone (qDeclElab s 1 false nm b.pbs (qnCleanOfNat env tyP.px) v vs stk) cls pr.fst)))

-- class 交給 structure 的產生器（投影的 self 改成 [self]、不產生 sizeOf／inj）
def qClassSrc (c : String) : String :=
  match c.splitOn "class " with
  | a :: r => a ++ "structure " ++ String.intercalate "class " r
  | [] => c

-- abbrev 另外記下（inlineAttrs 有 inline 項目）
def qAbbrevDone (o : QCO) : QCO :=
  if !(strEq o.ostr "") then o
  else
    (match o.ost.env.locs with
     | d :: _ => (let e2 := o.ost.env; QCO.mk (qSetEnv o.ost { e2 with abbs := d.ldn :: e2.abbs }) "" o.ovars o.ostk)
     | [] => o)

-- 修飾裡有沒有 @[… w …]
partial def qModsHas (ts : TL) (w : String) (inA : Bool) : Bool :=
  if isEof (tokOf ts) then false
  else if qTokW ts "@[" then qModsHas (restOf ts) w true
  else if qTokW ts "@" && qTokW (restOf ts) "[" then qModsHas (restOf (restOf ts)) w true
  else if qTokW ts "]" then qModsHas (restOf ts) w false
  else if inA && qTokW ts w then true
  else if !inA && (qTokW ts "def" || qTokW ts "theorem") then false
  else qModsHas (restOf ts) w inA

-- 最後兩個記號是 := rfl
partial def qEndsRfl (ts : TL) (a : Bool) : Bool :=
  if isEof (tokOf ts) then false
  else if qTokW ts ":=" then
    (let r := restOf ts;
     if qTok r "rfl" && isEof (tokOf (restOf r)) then true else qEndsRfl r false)
  else qEndsRfl (restOf ts) a

-- 宣告之後：`:= rfl` 的定理照 Lean 標記 @[defeq]（defeqAttr 與 backwardDefeqAttr）；@[simp] 加進本檔的 simp 定理
def qAttrDone (ts0 : TL) (o : QCO) : QCO :=
  if !(strEq o.ostr "") then o
  else
    (match o.ost.env.locs with
     | d :: _ =>
       (let e1 := o.ost.env;
        let e2 := if qEndsRfl ts0 false then { e1 with dfqs := d.ldn :: e1.dfqs } else e1;
        let s2 := qSetEnv o.ost e2;
        if qModsHas ts0 "simp" false then
          (match qsConstLem s2 d.ldn with
           | some l => QCO.mk (qSetEnv s2 { e2 with usim := l :: e2.usim }) "" o.ovars o.ostk
           | none => QCO.mk s2 "" o.ovars o.ostk)
        else QCO.mk s2 "" o.ovars o.ostk)
     | [] => o)

-- namespace A.B 登記 A 與 A.B（namespacesExt）
partial def qNsAll (ps : List String) (acc : String) : List String :=
  match ps with
  | [] => []
  | p :: r => (let a := if strEq acc "" then p else acc ++ "." ++ p; a :: qNsAll r a)

def qCmd (s : QS) (vs : List QBd) (stk : List QSc) (c : String) : QCO :=
  if startsWith c "#check " || startsWith c "#check\n" then QCO.mk s (qCheckOne s (strSub c 7 (strLen c)) ++ "\n") vs stk
  else
    (let ts0 := lexFrom (qCheckPre c) 0;
     let m := qSkipMods ts0 false;
     let env := s.env;
     match m with
     | (ts, red) =>
       if qTokW ts "def" then qAttrDone ts0 (qDeclCmd s 1 red (restOf ts) vs stk)
       else if qTokW ts "abbrev" then qAbbrevDone (qDeclCmd s 1 true (restOf ts) vs stk)
       else if qTokW ts "theorem" then qAttrDone ts0 (qDeclCmd s 2 red (restOf ts) vs stk)
       else if qTokW ts "example" then qDeclCmd s 9 red (restOf ts) vs stk
       else if qTokW ts "namespace" then
         (let n := idText (tokOf (restOf ts));
          QCO.mk (qSetEnv s { env with cns := qFullName env n, nsr := qNsAll ((qFullName env n).splitOn ".") "" ++ env.nsr }) "" vs (QSc.mk true n env.cns env.opens env.univs vs :: stk))
       else if qTokW ts "section" then
         QCO.mk (qSetEnv s { env with nsr := env.cns :: env.nsr }) "" vs (QSc.mk false (idText (tokOf (restOf ts))) env.cns env.opens env.univs vs :: stk)
       else if qTokW ts "end" then qEnd s vs stk
       else if qTokW ts "open" then
         QCO.mk (qSetEnv s { env with opens := (qIdList (restOf ts) []).map (fun a => qOpenNs env a) ++ env.opens }) "" vs stk
       else if qTokW ts "universe" then QCO.mk (qSetEnv s { env with univs := env.univs ++ qIdList (restOf ts) [] }) "" vs stk
       else if qTokW ts "variable" then
         (let b := qpBinders (restOf ts) [];
          QCO.mk s "" (vs ++ b.pbs) stk)
       else if qTokW ts "instance" then qInstCmd s c (restOf ts) vs stk
       else if qTokW ts "class" then
         (let cn := idText (tokOf (restOf ts));
          match qiCmd s (qCheckPre c) ts vs "class" with
          | (s2, err2) => if strEq err2 "" then QCO.mk s2 "" vs stk
            else (match qIndAdd { env with lcls := cn :: qFullName env cn :: env.lcls } (qNsWrap env cn (qClassSrc c)) with
              | (e2, err) => QCO.mk (qSetEnv s (qiAux e2 (e2.knm.drop env.knm.length))) (if strEq err "" then "" else err2) vs stk))
       else if qTokW ts "inductive" || qTokW ts "structure" then
         (match qiCmd s (qCheckPre c) ts vs (if qTokW ts "inductive" then "inductive" else "structure") with
          | (s2, err2) => if strEq err2 "" then QCO.mk s2 "" vs stk
            else (match qIndAdd env (qNsWrap env (idText (tokOf (restOf ts))) c) with
              | (e2, err) => QCO.mk (qSetEnv s (qiAux e2 (e2.knm.drop env.knm.length))) (if strEq err "" then "" else err2) vs stk))
       else QCO.mk s "" vs stk)

-- ---- v3.12：deriving（照 Lean 的 deriving handler：產生 Lean 命令的文字，再照一般命令 elaborate）----
-- Inhabited、BEq、Repr、Hashable；DecidableEq、Ord 等需要 tactic，之後再做
partial def qDvClsGo (ts : TL) (acc : List String) : List String :=
  match tokOf ts with
  | Tok.id x => qDvClsGo (restOf ts) (x :: acc)
  | Tok.sym x => if strEq x "," then qDvClsGo (restOf ts) acc else acc.reverse
  | _ => acc.reverse

partial def qDvCls (ts : TL) : List String :=
  if isEofTL ts then []
  else if isKw (tokOf ts) "deriving" then qDvClsGo (restOf ts) []
  else qDvCls (restOf ts)

-- 欄位：明確與否、遞迴、是型別
structure QDvF where
  fexp : Bool
  frec : Bool
  fty : Bool
  deriving Inhabited

structure QDvC where
  dcn : String
  dcfs : List QDvF
  deriving Inhabited

partial def qDvIsTy (d : QE) : Bool :=
  match d with
  | QE.sort _ => true
  | QE.pi _ _ _ b => qDvIsTy b
  | _ => false

def qDvIsRec (ind : String) (d : QE) : Bool :=
  match qeHead d with
  | QE.cn n _ => strEq n ind
  | _ => false

partial def qDvFields (ind : String) (t : QE) (skip : Nat) (acc : List QDvF) : List QDvF :=
  match t with
  | QE.pi _ bi d b => if skip > 0 then qDvFields ind b (skip - 1) acc else qDvFields ind b 0 (QDvF.mk (bi == 0) (qDvIsRec ind d) (qDvIsTy d) :: acc)
  | _ => acc.reverse

structure QDvI where
  dvw : String
  dvfull : String
  dvpre : String
  dvshort : String
  dvps : List String
  dvpts : List String
  dvpty : List Bool
  dvcs : List QDvC
  dvstr : Bool
  dvfns : List String
  dvdfl : List (String × String)
  deriving Inhabited

partial def qDvParams (s : QS) (t : QE) (k : Nat) (acc : List (String × (String × Bool))) : List (String × (String × Bool)) :=
  match t with
  | QE.pi n _ d b => if k == 0 then acc.reverse
    else qDvParams s b (k - 1) ((qBaseName n, (qfPretty (qPPTop s d) 1000, (match d with
      | QE.sort l => !(qlEqS l QL.zero)
      | _ => false))) :: acc)
  | _ => acc.reverse

def qDvLast (n : String) : String :=
  match (n.splitOn ".").reverse with
  | x :: _ => x
  | [] => n

def qDvPre (n : String) : String :=
  (let cs := n.splitOn ".";
   String.intercalate "." (cs.take (cs.length - 1)))

partial def qTrimL (s : String) (i : Nat) : Nat := if i < strLen s && (strByte s i == 32 || strByte s i == 9) then qTrimL s (i + 1) else i

partial def qTrimR (s : String) (j : Nat) (lo : Nat) : Nat := if lo < j && (strByte s (j - 1) == 32 || strByte s (j - 1) == 9) then qTrimR s (j - 1) lo else j

def qTrimS (s : String) : String := (let i := qTrimL s 0; strSub s i (qTrimR s (strLen s) i))

-- 結構欄位的預設值（一行 `x : T := e`）
partial def qDvDefaults (ls : List String) (acc : List (String × String)) : List (String × String) :=
  match ls with
  | [] => acc.reverse
  | l :: r =>
    (match l.splitOn ":=" with
     | a :: b :: _ => (match a.splitOn ":" with
       | n :: _ :: _ => qDvDefaults r ((qTrimS n, qTrimS b) :: acc)
       | _ => qDvDefaults r acc)
     | _ => qDvDefaults r acc)

def qDvInfo (s : QS) (w : String) (str : Bool) (c : String) : QDvI :=
  (let full := qFullName s.env w;
   let ic := qFind s.env full;
   let np := qIndNParams ic;
   let ps := qDvParams s (qCType ic) np [];
   let cs := (qIndCtors ic).map (fun cn => QDvC.mk cn (qDvFields full (qCType (qFind s.env cn)) np []));
   let fns := (match cs with
     | k :: _ => qPiNamesFrom (qCType (qFind s.env k.dcn)) np
     | [] => []);
   QDvI.mk w full (qDvPre w) (qDvLast w) (ps.map (fun p => (match p with | (a, _) => a))) (ps.map (fun p => (match p with | (_, (b, _)) => b)))
     (ps.map (fun p => (match p with | (_, (_, b)) => b))) cs str fns (if str then qDvDefaults ((c.splitOn "\n").drop 1) [] else []))

def qDvInst (d : QDvI) (cls : String) : String := (if strEq d.dvpre "" then "" else d.dvpre ++ ".") ++ "inst" ++ cls ++ d.dvshort

def qDvTy (d : QDvI) : String := "@" ++ d.dvw ++ String.join (d.dvps.map (fun p => " " ++ p))

def qDvImpl (d : QDvI) : String := String.join (d.dvps.map (fun p => " {" ++ p ++ "}"))

def qDvInstB (d : QDvI) (cls : String) : String :=
  String.join (List.map (fun p => (match p with
    | (a, b) => if b then " [" ++ cls ++ " " ++ a ++ "]" else "")) (d.dvps.zip d.dvpty))

partial def qxNatsL (a : Nat) (b : Nat) : List Nat := if a >= b then [] else a :: qxNatsL (a + 1) b

def qDvPat (d : QDvI) (c : QDvC) (v : String) : String :=
  "@" ++ c.dcn ++ String.join (d.dvps.map (fun _ => " _")) ++ String.join ((qxNatsL 1 (c.dcfs.length + 1)).map (fun i => " " ++ v ++ toString i))

def qDvInstCmd (d : QDvI) (cls : String) (fn : String) (anon : Bool) : String :=
  "instance " ++ qDvInst d cls ++ qDvImpl d ++ qDvInstB d cls ++ " : " ++ cls ++ " (" ++ qDvTy d ++ ") := " ++
  (if anon then "⟨" ++ fn ++ "⟩" else fn)

def qDvIsEnum (d : QDvI) : Bool := d.dvps.isEmpty && !d.dvcs.isEmpty && d.dvcs.all (fun c => c.dcfs.isEmpty)

-- BEq：rhs 由最後一個欄位往前組
partial def qDvBeqRhs (fn : String) (fs : List (Nat × QDvF)) (rhs : String) (emp : Bool) : String :=
  match fs with
  | [] => rhs
  | (i, f) :: r =>
    (let a := "a" ++ toString i;
     let b := "b" ++ toString i;
     let t := if f.frec then fn ++ " " ++ a ++ " " ++ b else a ++ " == " ++ b;
     qDvBeqRhs fn r (if emp then t else t ++ " && (" ++ rhs ++ ")") false)

def qDvNum (fs : List QDvF) : List (Nat × QDvF) := (qxNatsL 1 (fs.length + 1)).zip fs

def qDvBEq (d : QDvI) : List String :=
  (let inst := qDvInst d "BEq";
   let fn := inst ++ ".beq";
   if qDvIsEnum d then
     ["def " ++ fn ++ " (x y : " ++ qDvTy d ++ ") : Bool := x.ctorIdx == y.ctorIdx", qDvInstCmd d "BEq" fn true]
   else
     ["def " ++ fn ++ qDvImpl d ++ qDvInstB d "BEq" ++ " (x y : " ++ qDvTy d ++ ") : Bool :=\n  match x, y with\n" ++
      String.join (d.dvcs.map (fun c => "  | " ++ qDvPat d c "a" ++ ", " ++ qDvPat d c "b" ++ " => " ++ qDvBeqRhs fn (qDvNum c.dcfs).reverse "true" true ++ "\n")) ++
      "  | _, _ => false", qDvInstCmd d "BEq" fn true])

-- Hashable
partial def qDvHashRhs (fn : String) (fs : List (Nat × QDvF)) (rhs : String) : String :=
  match fs with
  | [] => rhs
  | (i, f) :: r => qDvHashRhs fn r ("mixHash (" ++ rhs ++ ") (" ++ (if f.frec then fn else "Hashable.hash") ++ " a" ++ toString i ++ ")")

def qDvHashable (d : QDvI) : List String :=
  (let inst := qDvInst d "Hashable";
   let fn := inst ++ ".hash";
   ["def " ++ fn ++ qDvImpl d ++ qDvInstB d "Hashable" ++ " (x : " ++ qDvTy d ++ ") : UInt64 :=\n  match x with\n" ++
    String.join (List.map (fun p => (match p with
      | (k, c) => "  | " ++ qDvPat d c "a" ++ " => " ++ qDvHashRhs fn (qDvNum c.dcfs) (toString k) ++ "\n")) ((qxNatsL 0 d.dvcs.length).zip d.dvcs)),
    qDvInstCmd d "Hashable" fn true])

-- Repr
def qDvReprAlt (d : QDvI) (fn : String) (c : QDvC) : String :=
  (let parts := String.join (List.map (fun p => (match p with
     | (i, f) => if !f.fexp then "" else if f.frec then " ++ Std.Format.line ++ " ++ fn ++ " a" ++ toString i ++ " 1024"
       else if f.fty then " ++ Std.Format.line ++ \"_\"" else " ++ Std.Format.line ++ reprArg a" ++ toString i)) (qDvNum c.dcfs));
   "  | " ++ qDvPat d c "a" ++ " => Repr.addAppParen (Std.Format.group (Std.Format.nest (if prec >= 1024 then 1 else 2) (Std.Format.text \"" ++ c.dcn ++ "\"" ++ parts ++ "))) prec\n")

def qDvReprStr (d : QDvI) (c : QDvC) : String :=
  (let fs := (qxNatsL 0 d.dvfns.length).zip (d.dvfns.zip c.dcfs);
   let body := String.join (List.map (fun p => (match p with
     | (i, (n, f)) => (if i == 0 then "" else " ++ \",\" ++ Std.Format.line") ++ " ++ \"" ++ n ++ "\" ++ \" := \" ++ " ++
       (if f.fty then "\"_\"" else "(Std.Format.group (Std.Format.nest " ++ toString (strLen n + 4) ++ " (_root_.repr (x." ++ n ++ "))))"))) fs);
   "Std.Format.bracket \"{ \" (Std.Format.nil" ++ body ++ ") \" }\"")

def qDvRepr (d : QDvI) : List String :=
  (let inst := qDvInst d "Repr";
   let fn := inst ++ ".repr";
   let hd := "def " ++ fn ++ qDvImpl d ++ qDvInstB d "Repr" ++ " (x : " ++ qDvTy d ++ ") (prec : Nat) : Std.Format :=\n";
   [if d.dvstr then (match d.dvcs with
      | c :: _ => hd ++ "  " ++ qDvReprStr d c
      | [] => hd ++ "  Std.Format.nil")
    else hd ++ "  match x with\n" ++ String.join (d.dvcs.map (fun c => qDvReprAlt d fn c)),
    qDvInstCmd d "Repr" fn true])

-- Inhabited：依序試每個建構子（先不加、再加 [Inhabited α] 假設）；結構用欄位預設值
partial def qDvLook (xs : List (String × String)) (n : String) : String :=
  match xs with
  | [] => ""
  | (a, b) :: r => if strEq a n then b else qDvLook r n

def qDvInhCand (d : QDvI) (c : QDvC) (hyp : Bool) : List String :=
  (let inst := qDvInst d "Inhabited";
   let fn := inst ++ ".default";
   let pb := String.join ((d.dvps.zip d.dvpts).map (fun p => (match p with | (a, t) => " {" ++ a ++ " : " ++ t ++ "}")));
   let ib := if hyp then qDvInstB d "Inhabited" else "";
   let names := if d.dvstr then d.dvfns else c.dcfs.map (fun _ => "");
   let args := String.join (names.map (fun n => (let v := qDvLook d.dvdfl n; if strEq v "" then " Inhabited.default" else " (" ++ v ++ ")")));
   ["def " ++ fn ++ pb ++ ib ++ " : " ++ qDvTy d ++ " := @" ++ c.dcn ++ String.join (d.dvps.map (fun p => " " ++ p)) ++ args,
    "instance " ++ inst ++ qDvImpl d ++ ib ++ " : Inhabited (" ++ qDvTy d ++ ") := ⟨" ++ fn ++ "⟩"])

def qDvInhabited (d : QDvI) : List (List String) :=
  d.dvcs.map (fun c => qDvInhCand d c false) ++ (if d.dvpty.any (fun b => b) then d.dvcs.map (fun c => qDvInhCand d c true) else [])

-- 跑一串命令，輸出接起來
partial def qCmdList (o : QCO) (cs : List String) : QCO :=
  match cs with
  | [] => o
  | c :: r => (let o2 := qCmd o.ost o.ovars o.ostk c; qCmdList (QCO.mk o2.ost (o.ostr ++ o2.ostr) o2.ovars o2.ostk) r)

partial def qDvTryInh (o : QCO) (cands : List (List String)) : QCO :=
  match cands with
  | [] => QCO.mk o.ost (o.ostr ++ "錯誤: 無法產生 Inhabited instance\n") o.ovars o.ostk
  | cs :: r => (match cs with
    | d :: rest => (let o2 := qCmd o.ost o.ovars o.ostk d;
        if strEq o2.ostr "" then qCmdList (QCO.mk o2.ost o.ostr o2.ovars o2.ostk) rest else qDvTryInh o r)
    | [] => o)

-- 非列舉的 BEq：真 Lean 的 mutual／set_option 會登記匿名 namespace
def qDvAnonNs (o : QCO) (b : Bool) : QCO :=
  if b then QCO.mk (qSetEnv o.ost { o.ost.env with nsr := "" :: o.ost.env.nsr }) o.ostr o.ovars o.ostk else o

def qDvRun (o : QCO) (d : QDvI) (cls : String) : QCO :=
  if strEq cls "Inhabited" then qDvTryInh o (qDvInhabited d)
  else if strEq cls "BEq" then qDvAnonNs (qCmdList o (qDvBEq d)) (!(qDvIsEnum d))
  else if strEq cls "Repr" then qCmdList o (qDvRepr d)
  else if strEq cls "Hashable" then qCmdList o (qDvHashable d)
  else o

partial def qDvFor (ts : TL) : String :=
  if isEofTL ts then "" else if isKw (tokOf ts) "for" then idText (tokOf (restOf ts)) else qDvFor (restOf ts)

-- ---- v3.12：結構欄位的預設值 S.f._default（參數隱式、只帶用到的欄位；值是 id T e；abbrev 提示、沒有 reducibility 項目）----
partial def qSdTys (s : QS) (t : QE) (acc : List (String × String)) : List (String × String) :=
  match t with
  | QE.pi n bi d b =>
    (let x := s.nx;
     let s2 := qAddLocal s (qBaseName n) bi d;
     qSdTys s2 (qeInst b 0 (QE.fv x)) ((qBaseName n, qfPretty (qPPTop s d) 1000) :: acc))
  | _ => acc.reverse

partial def qSdIdsGo (cs : List Char) (prev : Char) (acc : List String) : List String :=
  match cs with
  | [] => acc
  | c :: r =>
    if qNsIdS c then
      (let w := qCharsS (cs.takeWhile qNsIdC);
       let rest := cs.dropWhile qNsIdC;
       qSdIdsGo rest 'x' (if prev == '.' then acc else (match w.splitOn "." with
         | h :: _ => h :: acc
         | [] => acc)))
    else qSdIdsGo r c acc

def qSdLook (xs : List (String × String)) (n : String) : String :=
  match xs.filter (fun p => (match p with | (a, _) => strEq a n)) with
  | (_, t) :: _ => t
  | [] => "_"

def qSdCmd (s : QS) (d : QDvI) (f : String) (e : String) : String :=
  (let tys := (match d.dvcs with
     | c :: _ => qSdTys s (qCType (qFind s.env c.dcn)) []
     | [] => []);
   let np := d.dvps.length;
   let ps := tys.take np;
   let fs := tys.drop np;
   let ids := qSdIdsGo e.toList ' ' [];
   let deps := fs.filter (fun p => (match p with | (n, _) => kIn ids n && !(strEq n f)));
   "def " ++ d.dvw ++ "." ++ f ++ "._default" ++
   String.join (ps.map (fun p => (match p with | (n, t) => " {" ++ n ++ " : " ++ t ++ "}"))) ++
   String.join (deps.map (fun p => (match p with | (n, t) => " (" ++ n ++ " : " ++ t ++ ")"))) ++
   " : " ++ qSdLook fs f ++ " := id (" ++ e ++ ")")

partial def qSdRun (o : QCO) (d : QDvI) (xs : List (String × String)) : QCO :=
  match xs with
  | [] => o
  | (f, e) :: r =>
    (let o2 := qCmd o.ost o.ovars o.ostk (qSdCmd o.ost d f e);
     let e2 := qiAddRed o2.ost.env (d.dvfull ++ "." ++ f ++ "._default");
     qSdRun (QCO.mk (qSetEnv o2.ost e2) (o.ostr ++ o2.ostr) o2.ovars o2.ostk) d r)

-- 命令加上 deriving：inductive／structure 的 deriving 子句與 `deriving instance C for T`
def qCmdD0 (s : QS) (vs : List QBd) (stk : List QSc) (c : String) : QCO :=
  (let o := qCmd s vs stk c;
   let ts := (match qSkipMods (lexFrom (qCheckPre c) 0) false with
     | (t, _) => t);
   if (qTokW ts "inductive" || qTokW ts "structure") && strEq o.ostr "" then
     (let cls := qDvCls ts;
      let d := qDvInfo o.ost (idText (tokOf (restOf ts))) (qTokW ts "structure") c;
      let o1 := qSdRun o d d.dvdfl;
      if cls.isEmpty then o1
      else cls.foldl (fun acc k => qDvRun acc d k) o1)
   else if qTokW ts "deriving" && qTokW (restOf ts) "instance" then
     (let w := qDvFor ts;
      let full := qFullName s.env w;
      let d := qDvInfo s w (s.env.sts.any (fun p => (match p with | (n, _) => strEq n full))) "";
      (qDvClsGo (restOf (restOf ts)) []).foldl (fun acc k => qDvRun acc d k) o)
   else o)

-- ---- v3.13：使用者記法（infixl／infixr／infix／prefix／postfix／notation）----
-- 宣告時：記下符號 → 佔位記號（qUserPre 在詞法分析前替換），記下右手邊；並照 Lean 產生 ParserDescr 常數
def qNtIsIdC (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || (c.toNat >= 913 && c.toNat <= 969 && c.toNat != 955) || (c.toNat >= 8320 && c.toNat <= 8329)

def qNtIsOpC (c : Char) : Bool := "!#$%&*+-/<=>?@^|~:.".toList.contains c

def qNtPfx (p : List Char) (cs : List Char) : Bool :=
  match p, cs with
  | [], _ => true
  | a :: r, b :: t => a == b && qNtPfx r t
  | _, _ => false

def qNtEdgeOk (a : Char) (b : Char) : Bool :=
  !((qNtIsIdC a && qNtIsIdC b) || (qNtIsOpC a && qNtIsOpC b))

def qNtLast (cs : List Char) : Char :=
  match cs.reverse with
  | c :: _ => c
  | [] => ' '

def qNtHead (cs : List Char) : Char :=
  match cs with
  | c :: _ => c
  | [] => ' '

def qNtMatch (syms : List (List Char × String)) (cs : List Char) (prev : Char) : Option (Nat × String) :=
  match syms.find? (fun p => (match p with
      | (sy, _) => qNtPfx sy cs && qNtEdgeOk prev (qNtHead sy) && qNtEdgeOk (qNtLast sy) (qNtHead (cs.drop sy.length)))) with
  | some (sy, ph) => some (sy.length, ph)
  | none => none

partial def qUpCopy (cs : List Char) (acc : String) (stop : List Char) : (List Char × String) :=
  match cs with
  | [] => ([], acc)
  | c :: r =>
    if qNtPfx stop cs then (cs.drop stop.length, stop.foldl (fun a d => a.push d) acc)
    else if c == '\\' && !(stop == ['\n']) then
      (match r with
       | d :: t => qUpCopy t ((acc.push c).push d) stop
       | [] => ([], acc.push c))
    else qUpCopy r (acc.push c) stop

partial def qUpGo (syms : List (List Char × String)) (cs : List Char) (prev : Char) (acc : String) : String :=
  match cs with
  | [] => acc
  | c :: r =>
    if c == '"' then (match qUpCopy r (acc.push c) ['"'] with | (r2, a2) => qUpGo syms r2 '"' a2)
    else if qNtPfx ['-', '-'] cs then (match qUpCopy cs acc ['\n'] with | (r2, a2) => qUpGo syms r2 ' ' a2)
    else if qNtPfx ['/', '-'] cs then (match qUpCopy (r.drop 1) ((acc.push '/').push '-') ['-', '/'] with | (r2, a2) => qUpGo syms r2 ' ' a2)
    else
      (match qNtMatch syms cs prev with
       | some (k, ph) => qUpGo syms (cs.drop k) ' ' (acc ++ " " ++ ph ++ " ")
       | none => qUpGo syms r c (acc.push c))

def qUserPre (env : QEnv) (c : String) : String :=
  if env.uops.isEmpty then c
  else qUpGo (env.uops.map (fun p => (match p with | (a, b) => (a.toList, b)))) c.toList ' ' ""

-- 依符號長度由長到短插入
def qUpIns (k : String) (v : String) (us : List (String × String)) : List (String × String) :=
  (us.filter (fun p => (match p with | (a, _) => strLen a >= strLen k))) ++ [(k, v)] ++ (us.filter (fun p => (match p with | (a, _) => strLen a < strLen k)))

structure QNtI where
  nsym : String
  nnm : String
  npr : Nat
  deriving Inhabited

def qNtPrecW (ts : TL) : Nat :=
  match tokOf ts with
  | Tok.num n => n
  | Tok.id w => if strEq w "max" then 1024 else if strEq w "arg" then 1023 else if strEq w "lead" then 1022
    else if strEq w "min" then 10 else if strEq w "min1" then 11 else 0
  | _ => 0

partial def qNtItems (ts : TL) (acc : List QNtI) : List QNtI :=
  if qTok ts "=>" || isEof (tokOf ts) then acc.reverse
  else
    (match tokOf ts with
     | Tok.str x => qNtItems (restOf ts) (QNtI.mk x "" 0 :: acc)
     | Tok.id a =>
       if qTok (restOf ts) ":" then qNtItems (restOf (restOf (restOf ts))) (QNtI.mk "" a (qNtPrecW (restOf (restOf ts))) :: acc)
       else qNtItems (restOf ts) (QNtI.mk "" a 0 :: acc)
     | _ => qNtItems (restOf ts) acc)

def qNtFirstStr (ts : TL) : String :=
  match tokOf ts with
  | Tok.str x => x
  | _ => ""

partial def qNtSkipP (ts : TL) : TL :=
  if qTok ts "(" then qNtSkipP (qSkipTo ts ")")
  else if qTokW ts "local" || qTokW ts "scoped" then qNtSkipP (restOf ts)
  else ts

def qNtTrim (x : String) : String := qCharsS ((x.toList.dropWhile (fun c => c == ' ')).reverse.dropWhile (fun c => c == ' ')).reverse

def qNtWord (ts : TL) : String :=
  (let w := idText (tokOf ts);
   if strEq w "infixl" || strEq w "infixr" || strEq w "infix" || strEq w "prefix" || strEq w "postfix" || strEq w "notation"
     || strEq w "syntax" || strEq w "macro" || strEq w "macro_rules" then w else "")

def qNtIsCmd (c : String) : Bool :=
  (match qSkipMods (lexFrom c 0) false with
   | (ts, _) => !(strEq (qNtWord (qNtSkipP ts)) ""))

def qPad4 (n : Nat) : String :=
  (if n < 10 then "000" else if n < 100 then "00" else if n < 1000 then "0" else "") ++ natToStr n

def qNtDescI (i : QNtI) : String :=
  if strEq i.nnm "" then "(Lean.ParserDescr.symbol \"" ++ i.nsym ++ "\")"
  else "(Lean.ParserDescr.cat (Lean.Name.mkStr1 \"term\") " ++ natToStr i.npr ++ ")"

def qNtDesc (is : List QNtI) : String :=
  match is with
  | [] => "(Lean.ParserDescr.const (Lean.Name.mkStr1 \"skip\"))"
  | i :: r => r.foldl (fun a j => "(Lean.ParserDescr.binary (Lean.Name.mkStr1 \"andthen\") " ++ a ++ " " ++ qNtDescI j ++ ")") (qNtDescI i)

def qNtNameE (cs : List String) : String :=
  "(Lean.Name.mkStr" ++ natToStr cs.length ++ " " ++ String.intercalate " " (cs.map (fun x => "\"" ++ x ++ "\"")) ++ ")"

def qNtPos (xs : List String) (v : String) (i : Nat) : Nat :=
  match xs with
  | [] => i
  | x :: r => if strEq x v then i else qNtPos r v (i + 1)

-- 記法的形狀：其餘項目（引數 a＋優先序、符號 s＋編號），同時登記非關鍵符號
def qNtShapeGo (is : List QNtI) (us : List (String × String)) (acc : String) : (List (String × String) × String) :=
  match is with
  | [] => (us, acc)
  | i :: r =>
    if strEq i.nnm "" && qNtPlain.any (fun q => strEq q (qNtTrim i.nsym)) then
      qNtShapeGo r us (acc ++ "p" ++ qPad4 (qNtPos qNtPlain (qNtTrim i.nsym) 0))
    else if strEq i.nnm "" then
      (let k := qNtTrim i.nsym;
       let old := us.find? (fun p => (match p with | (a, b) => strEq a k && startsWith b "⁅us"));
       match old with
       | some (_, ph) => qNtShapeGo r us (acc ++ "s" ++ strSub ph (strLen "⁅us") (strLen "⁅us" + 4))
       | none =>
         (let id := qPad4 (us.length + 1);
          qNtShapeGo r (qUpIns k ("⁅us" ++ id ++ "⁆") us) (acc ++ "s" ++ id)))
    else qNtShapeGo r us (acc ++ "a" ++ qPad4 i.npr)

def qNtIsIdX (p : QP) : Bool :=
  match p.px with
  | QX.id _ _ => true
  | _ => false

-- 種類名稱：照 Lean 的 mkNameFromParserSyntax：符號去掉頭尾空白、首字大寫，引數是 _
def qNtCap (x : String) : String :=
  match x.toList with
  | c :: r => qCharsS (c.toUpper :: r)
  | [] => ""

def qNtKind (is : List QNtI) : String :=
  "term" ++ String.join (is.map (fun i => if strEq i.nnm "" then qNtCap (String.map (fun c => if c == ' ' then '_' else c) (qNtTrim i.nsym)) else "_"))

-- 簽名：符號（去空白）與引數 _ 串起來，macro_rules 的樣式用它找到對應的 syntax
def qNtSig (is : List QNtI) : String :=
  String.join (is.map (fun i => if strEq i.nnm "" then qCharsS ((i.nsym.toList.filter (fun c => c != ' '))) else "_"))

-- 登記一個記法／syntax：佔位記號、展開（rhs 為空表示只有 syntax，等 macro_rules）、unexpander，並產生 ParserDescr 常數
def qNtReg (s : QS) (vs : List QBd) (stk : List QSc) (is : List QNtI) (p : Nat) (rhs : String) (mkUnx : Bool) : QCO :=
  (let env := s.env;
   let trl := (match is with | i :: _ => !(strEq i.nnm "") | [] => false);
   let key := if trl then is.drop 1 else is;
   let ksym := (match key with | i :: _ => i.nsym | [] => "");
   let rest := key.drop 1;
   let lhsP := (match is with | i :: _ => i.npr | [] => 0);
   let kind := qNtKind is;
   if strEq ksym "" || is.isEmpty then QCO.mk s "錯誤: 不支援的記法形式\n" vs stk
   else
     (let idx := natToStr env.unts.length;
      let sh := qNtShapeGo rest env.uops "";
      match sh with
      | (us1, shape) =>
        (let ph := (if trl then "⁅uT" else "⁅uL") ++ qPad4 p ++ idx ++ "x" ++ shape ++ "⁆";
         let us2 := qUpIns (qNtTrim ksym) ph us1;
         let ps := (is.filter (fun i => !(strEq i.nnm ""))).map (fun i => i.nnm);
         let rhsT := if strEq rhs "" then "" else qCheckPre (qUserPre env rhs);
         let rhsP := qpTerm (lexFrom rhsT 0);
         let hd := (match (qAppSpine rhsP.px []).px with | QX.id f _ => f | _ => "");
         let aps := (qAppArgs rhsP.px []).map (fun a => (match a with | QX.id v _ => v | _ => ""));
         let okU := mkUnx && !(strEq hd "") && aps.length == ps.length && ps.all (fun v => (aps.filter (fun a => strEq a v)).length == 1);
         let nums := [ps.length, p] ++ (is.filter (fun i => !(strEq i.nnm ""))).foldl (fun acc i => acc ++ [qNtPos aps i.nnm 0, i.npr]) [];
         let syms := is.map (fun i => i.nsym);
         let unx := if okU then [(qResolve env hd, (syms, nums))] else [];
         let env2 := { env with uops := us2, unts := env.unts ++ [(idx, (ps, rhsT))], unxs := unx ++ env.unxs, usyn := (qNtSig is, idx) :: env.usyn };
         let nm := qNtNameE ((if strEq env.cns "" then [] else env.cns.splitOn ".") ++ [kind]);
         let dsc := qNtDesc (if trl then is.drop 1 else is);
         let src := if trl then "def «" ++ kind ++ "» : Lean.TrailingParserDescr := Lean.ParserDescr.trailingNode " ++ nm ++ " " ++ natToStr p ++ " " ++ natToStr lhsP ++ " " ++ dsc
           else "def «" ++ kind ++ "» : Lean.ParserDescr := Lean.ParserDescr.node " ++ nm ++ " " ++ natToStr p ++ " " ++ dsc;
         qCmd (qSetEnv s env2) vs stk src)))

def qNtIsPrecTok (ts : TL) : Bool :=
  match tokOf ts with
  | Tok.num _ => true
  | Tok.id w => strEq w "max" || strEq w "arg" || strEq w "lead" || strEq w "min" || strEq w "min1"
  | _ => false

-- syntax／macro 的項目："sym"、term[:p]、x:term[:p]；遇到「: term」（結果的類別）結束
partial def qSynItems (ts : TL) (acc : List QNtI) : List QNtI :=
  if qTok ts ":" || qTok ts "=>" || isEof (tokOf ts) then acc.reverse
  else
    (match tokOf ts with
     | Tok.str x => qSynItems (restOf ts) (QNtI.mk x "" 0 :: acc)
     | Tok.id a =>
       (let named := !(strEq a "term") && qTok (restOf ts) ":" && strEq (idText (tokOf (restOf (restOf ts)))) "term";
        let t2 := if named then restOf (restOf (restOf ts)) else restOf ts;
        let nm := if named then a else "lean0S" ++ natToStr acc.length;
        if qTok t2 ":" && qNtIsPrecTok (restOf t2) then qSynItems (restOf (restOf t2)) (QNtI.mk "" nm (qNtPrecW (restOf t2)) :: acc)
        else qSynItems t2 (QNtI.mk "" nm 0 :: acc))
     | _ => qSynItems (restOf ts) acc)

-- 引號 `( … ) 的內容：第一個 `( 之後到最後一個 )
def qQuotBody (x : String) : String :=
  (let r := String.intercalate "`(" ((x.splitOn "`(").drop 1);
   let cs := r.toList.reverse.dropWhile (fun c => c != ')');
   qCharsS (cs.drop 1).reverse)

-- 樣式／右手邊裡的 $x 改成 lean0Q_x
def qAntiq (x : String) : String := x.replace "$" "lean0Q_"

-- 樣式的簽名與變數：$x 是引數，其他非空白字元是符號
partial def qPatSigGo (cs : List Char) (sig : String) (vs : List String) : (String × List String) :=
  match cs with
  | [] => (sig, vs.reverse)
  | c :: r =>
    if c == '$' then
      (let nm := qCharsS (r.takeWhile qNtIsIdC);
       qPatSigGo (r.dropWhile qNtIsIdC) (sig ++ "_") (("lean0Q_" ++ nm) :: vs))
    else if c == ' ' || c == '\n' || c == '\t' then qPatSigGo r sig vs
    else qPatSigGo r (sig.push c) vs

def qMacroAlt (s : QS) (alt : String) : QS :=
  (let parts := alt.splitOn "=>";
   let pat := qQuotBody (match parts with | x :: _ => x | [] => "");
   let rhs := qQuotBody (String.intercalate "=>" (parts.drop 1));
   match qPatSigGo pat.toList "" [] with
   | (sig, pvs) =>
     (match s.env.usyn.find? (fun q => (match q with | (k, _) => strEq k sig)) with
      | some (_, idx) =>
        qSetEnv s { s.env with unts := (idx, (pvs, qCheckPre (qUserPre s.env (qAntiq rhs)))) :: s.env.unts }
      | none => { s with err := "找不到 macro_rules 樣式對應的 syntax：" ++ pat }))

def qNtCmd (s : QS) (vs : List QBd) (stk : List QSc) (c : String) : QCO :=
  (let ts0 := (match qSkipMods (lexFrom c 0) false with | (t, _) => t);
   let ts := qNtSkipP ts0;
   let w := qNtWord ts;
   let ts1 := restOf ts;
   let hasP := qTok ts1 ":";
   let p0 := if hasP then qNtPrecW (restOf ts1) else 1022;
   let ts2 := qNtSkipP (if hasP then restOf (restOf ts1) else ts1);
   let rhs0 := String.intercalate "=>" ((c.splitOn "=>").drop 1);
   if strEq w "macro_rules" then
     (let alts := (c.splitOn "| `(").drop 1;
      let s2 := alts.foldl (fun acc a => qMacroAlt acc ("`(" ++ a)) s;
      QCO.mk { s2 with err := "" } (if strEq s2.err "" then "" else "錯誤: " ++ s2.err ++ "\n") vs stk)
   else if strEq w "syntax" then
     (let is := qSynItems ts2 [];
      qNtReg s vs stk is p0 "" false)
   else if strEq w "macro" then
     (let is := qSynItems ts2 [];
      let is2 := is.map (fun i => if strEq i.nnm "" then i else QNtI.mk "" ("lean0Q_" ++ i.nnm) i.npr);
      qNtReg s vs stk is2 p0 (qAntiq (qQuotBody rhs0)) false)
   else
     (let sy := qNtFirstStr ts2;
      let p := if hasP then p0 else 1024;
      let fw := if qNtIsIdX (qpTerm (lexFrom (qCheckPre rhs0) 0)) then qNtTrim rhs0 else "(" ++ rhs0 ++ ")";
      let is := if strEq w "notation" then qNtItems ts2 []
        else if strEq w "infixl" then [QNtI.mk "" "lean0NtA" p, QNtI.mk sy "" 0, QNtI.mk "" "lean0NtB" (p + 1)]
        else if strEq w "infixr" then [QNtI.mk "" "lean0NtA" (p + 1), QNtI.mk sy "" 0, QNtI.mk "" "lean0NtB" p]
        else if strEq w "infix" then [QNtI.mk "" "lean0NtA" (p + 1), QNtI.mk sy "" 0, QNtI.mk "" "lean0NtB" (p + 1)]
        else if strEq w "prefix" then [QNtI.mk sy "" 0, QNtI.mk "" "lean0NtA" p]
        else [QNtI.mk "" "lean0NtA" p, QNtI.mk sy "" 0];
      let lastAtom := (match is.reverse with | i :: _ => strEq i.nnm "" | [] => false);
      let pn := if hasP then p0 else if lastAtom then 1024 else 1022;
      let rhs := if strEq w "notation" then rhs0
        else if strEq w "prefix" || strEq w "postfix" then fw ++ " lean0NtA" else fw ++ " lean0NtA lean0NtB";
      qNtReg s vs stk is (if strEq w "notation" then pn else p) rhs true))

def qCmdD (s : QS) (vs : List QBd) (stk : List QSc) (c : String) : QCO :=
  if qNtIsCmd c then qNtCmd s vs stk c else qCmdD0 s vs stk (qUserPre s.env c)

partial def qCmds (s : QS) (vs : List QBd) (stk : List QSc) (cs : List String) : String :=
  match cs with
  | [] => ""
  | c :: r => (let o := qCmdD s vs stk c; o.ostr ++ qCmds o.ost o.ovars o.ostk r)

-- ---- v3.10：elaborate 出來的常數寫成 .olean（ConstantInfo：defnInfo／thmInfo），交給 leanchecker ----
-- 定義的高度（ReducibilityHints.regular）：值裡用到的 regular 定義的最大高度 + 1
def qInitHeight (c : QC) : Nat :=
  if !c.qok || qCKind c != 1 then 0
  else
    (let h := ofFld c.qfs (ofFld c.qfs c.qa 0) 2;
     if h % 2 == 1 then 0
     else if ofTag c.qfs h != 2 then 0
     else ofScB c.qfs h 0 + 256 * ofScB c.qfs h 1 + 65536 * ofScB c.qfs h 2 + 16777216 * ofScB c.qfs h 3)

partial def qLookH (hs : List (String × Nat)) (n : String) : Option Nat :=
  match hs with
  | [] => none
  | (k, v) :: r => if strEq k n then some v else qLookH r n

def qHeightOf (env : QEnv) (hs : List (String × Nat)) (e : QE) : Nat :=
  (qConsts e []).foldl (fun m n => (let h := (match qLookH hs n with
      | some x => x
      | none => (match qFindLoc env.locs n with
        | _ :: _ => 0
        | [] => qInitHeight (qFind env n)));
    if h > m then h else m)) 0 + 1

def qSrIsUR (env : QEnv) (n : String) : Bool := env.srecs.any (fun r => strEq (r.qn ++ "._unsafe_rec") n)

def qSrIsF (env : QEnv) (n : String) : Bool := env.srecs.any (fun r => strEq (r.qn ++ "._f") n)

def kCInfo (md : String) (env : QEnv) (hs : List (String × Nat)) (d : QLD) : OV :=
  (let cv := kCVal d.ldn d.ldps (kOfE md d.ldt);
   let all := kNames [d.ldn];
   if d.ldk == 2 then OV.ctor 2 (olList [OV.ctor 0 (olList [cv, (kOfE md d.ldv).kv, all]) ByteArray.empty]) ByteArray.empty
   else
     (let ur := qSrIsUR env d.ldn;
      let hint := if endsWithS d.ldn "._impl" || ur then OV.sc 0 else if qIsRed env d.ldn then OV.sc 1
        else OV.ctor 2 OVL.nil (olPushU32 ByteArray.empty (qHeightOf env hs d.ldv).toUInt32);
      OV.ctor 1 (olList [OV.ctor 0 (olList [cv, (kOfE md d.ldv).kv, hint, all]) (olBytes [if endsWithS d.ldn "._impl" then 0 else if ur then 2 else 1])]) ByteArray.empty))

partial def kCInfos (md : String) (env : QEnv) (hs : List (String × Nat)) (ds : List QLD) : List OV :=
  match ds with
  | [] => []
  | d :: r => kCInfo md env hs d :: kCInfos md env ((d.ldn, (if qSrIsF env d.ldn then qHeightOf env hs d.ldv - 1 else if d.ldk == 1 && !(qIsRed env d.ldn) then qHeightOf env hs d.ldv else 0)) :: hs) r

partial def qxCatS (xss : List (List String)) : List String :=
  match xss with
  | [] => []
  | xs :: r => xs ++ qxCatS r

partial def qxCatO (xss : List (List OV)) : List OV :=
  match xss with
  | [] => []
  | xs :: r => xs ++ qxCatO r

-- ---- v3.11：elab 輸出的環境擴充項目（讓真 Lean import 後 simp、cases、protected 名稱都照常） ----
def qxStar : OV := OV.sc 0

def qxKey (n : String) (a : Nat) : OV := OV.ctor 4 (olList [(olName n).nv, OV.sc a]) ByteArray.empty

partial def qxStars (n : Nat) : List OV := if n == 0 then [] else qxStar :: qxStars (n - 1)

partial def qxNats (a : Nat) (b : Nat) : List OV := if a >= b then [] else OV.sc a :: qxNats (a + 1) b

def qxSome (v : OV) : OV := OV.ctor 1 (olList [v]) ByteArray.empty

def qxGlobal (v : OV) : OV := OV.ctor 0 (olList [v]) ByteArray.empty

def qxCnst (md : String) (n : String) : OV := (kOfE md (qiC n [])).kv

-- instanceExtension：I._sizeOf_inst（keys = SizeOf/1, I/np, * …；synthOrder 是 inst 參數的位置）
def qxSizeInst (md : String) (ii : QII) : OV :=
  (let n := ii.qin ++ "._sizeOf_inst";
   qxGlobal (OV.ctor 0 (olList [OV.arr (olList ([qxKey "SizeOf" 1, qxKey ii.qin ii.qnp] ++ qxStars ii.qnp)),
     qxCnst md n, OV.sc 1000, qxSome (olName n).nv, OV.arr (olList (qxNats ii.qnp (2 * ii.qnp)))]) (olBytes [0])))

-- simpExtension：SimpEntry.thm（keys、levelParams、proof、priority、origin；post、perm、rfl、backwardRfl）
def qxSimp (md : String) (n : String) (ks : List OV) : OV :=
  qxGlobal (OV.ctor 0 (olList [OV.ctor 0 (olList [OV.arr (olList ks), OV.arr OVL.nil, qxCnst md n, OV.sc 1000,
    OV.ctor 0 (olList [(olName n).nv]) (olBytes [1, 0])]) (olBytes [1, 0, 0, 0])]) ByteArray.empty)

-- DiscrTree.Key 的文字形式 → olean 物件
def qxKeyOf (k : String) : OV :=
  if strEq k "*" then OV.sc 0
  else if strEq k "o" then OV.sc 1
  else if strEq k ">" then OV.sc 2
  else if startsWith k "#" then OV.ctor 2 (olList [OV.ctor 0 (olList [OV.sc (strSub k 1 (strLen k)).toNat!]) ByteArray.empty]) ByteArray.empty
  else if startsWith k "s" then OV.ctor 2 (olList [OV.ctor 1 (olList [OV.str (strSub k 1 (strLen k))]) ByteArray.empty]) ByteArray.empty
  else
    (let ps := (strSub k 1 (strLen k)).splitOn "/";
     let n := ps.length;
     if startsWith k "p" then
       OV.ctor 6 (olList [(olName (String.intercalate "/" (ps.take (n - 2)))).nv, OV.sc (qNtPlainAt ps (n - 2)).toNat!, OV.sc (qNtPlainAt ps (n - 1)).toNat!]) ByteArray.empty
     else qxKey (String.intercalate "/" (ps.take (n - 1))) (qNtPlainAt ps (n - 1)).toNat!)

-- 使用者 @[simp] 定理的 SimpEntry.thm（proof 是不帶 level 的常數、levelParams 空）
def qxUSimp (md : String) (l : QSL) : OV :=
  qxGlobal (OV.ctor 0 (olList [OV.ctor 0 (olList [OV.arr (olList (l.sk.map qxKeyOf)), OV.arr OVL.nil, qxCnst md l.sn, OV.sc l.sp,
    OV.ctor 0 (olList [(olName l.sn).nv]) (olBytes [1, 0])]) (olBytes [if l.spost then 1 else 0, if l.sperm then 1 else 0, if l.srfl then 1 else 0, if l.srfl then 1 else 0])]) ByteArray.empty)

def qxCtorKeys (ii : QII) (c : String) (nf : Nat) : List OV := qxKey c (ii.qnp + nf) :: qxStars (ii.qnp + nf)

def qxTyKeys (ii : QII) : List OV := qxKey ii.qin ii.qnp :: qxStars ii.qnp

partial def qxPis (e : QE) : List QE :=
  match e with
  | QE.pi _ _ t b => t :: qxPis b
  | _ => []

partial def qxBody (e : QE) : QE :=
  match e with
  | QE.pi _ _ _ b => qxBody b
  | _ => e

partial def qxIdx (xs : List String) (n : String) (i : Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: r => if strEq x n then some i else qxIdx r n (i + 1)

partial def qxFindLd (ds : List QLD) (n : String) : Option QLD :=
  match ds with
  | [] => none
  | d :: r => if strEq d.ldn n then some d else qxFindLd r n

def qxArity (ds : List QLD) (n : String) : Nat :=
  match qxFindLd ds n with
  | some d => (qxPis d.ldt).length
  | none => 0

-- 名稱的所有真前綴（任何一段以 _ 開頭的名稱不算）
partial def qxPrefixes (ps : List String) (acc : String) : List String :=
  match ps with
  | [] => []
  | [_] => []
  | p :: r => (let a := if strEq acc "" then p else acc ++ "." ++ p; a :: qxPrefixes r a)

partial def qxDedup (xs : List String) (seen : List String) : List String :=
  match xs with
  | [] => seen.reverse
  | x :: r => if kIn seen x then qxDedup r seen else qxDedup r (x :: seen)

def qxNamespaces (ns : List String) : List String :=
  qxDedup (qxCatS ((ns.filter (fun n => !((n.splitOn ".").any (fun p => startsWith p "_")))).map (fun n => qxPrefixes (n.splitOn ".") ""))) []

-- Match.Extension 的項目：{name, {numParams, numDiscrs, altInfos, uElimPos?, discrInfos, overlaps}}
def qxAltInfo (t : QE) : OV :=
  (let bs := qxPis t;
   let thunk := (match bs with
     | [QE.cn u _] => strEq u "Unit"
     | _ => false);
   OV.ctor 0 (olList [OV.sc (if thunk then 0 else bs.length), OV.sc 0]) (olBytes [if thunk then 1 else 0]))

def qxMatch (d : QLD) (np : Nat) (nd : Nat) : OV :=
  (let bs := qxPis d.ldt;
   let ue := (match bs.drop np with
     | mt :: _ => (match qxBody mt with
       | QE.sort (QL.param p) => (match qxIdx d.ldps p 0 with
         | some i => qxSome (OV.sc i)
         | none => OV.sc 0)
       | _ => OV.sc 0)
     | [] => OV.sc 0);
   let alts := bs.drop (np + 1 + nd);
   OV.ctor 0 (olList [(olName d.ldn).nv, OV.ctor 0 (olList [OV.sc np, OV.sc nd, OV.arr (olList (alts.map qxAltInfo)), ue,
     OV.arr (olList (qxStars nd)), OV.ctor 0 (olList [OV.sc 0, OV.arr (olList (qxStars 16))]) ByteArray.empty]) ByteArray.empty]) ByteArray.empty)

-- 使用者 instance 的 DiscrTree 鍵（結論：綁定子變數是 *，inst-implicit 與非型別的隱式引數是 *）
mutual
partial def qxKeysOf (env : QEnv) (e : QE) : List OV :=
  match qeHead e with
  | QE.cn c _ =>
    (let args := qeArgs e;
     if strEq c "OfNat.ofNat" && args.length == 3 then
       (match args with
        | [_, QE.lit n, _] => [OV.ctor 2 (olList [OV.ctor 0 (olList [OV.sc n]) ByteArray.empty]) ByteArray.empty]
        | _ => qxKey c 3 :: qxKeysArgs env (qCType (qFind env c)) args)
     else qxKey c args.length :: qxKeysArgs env (qCType (qFind env c)) args)
  | QE.lit n => [OV.ctor 2 (olList [OV.ctor 0 (olList [OV.sc n]) ByteArray.empty]) ByteArray.empty]
  | QE.sort _ => [OV.sc 1]
  | QE.pi _ _ _ _ => [OV.sc 1]
  | _ => [qxStar]

partial def qxKeysArgs (env : QEnv) (fty : QE) (args : List QE) : List OV :=
  match args with
  | [] => []
  | a :: r => (match fty with
    | QE.pi _ bi _ b =>
      (if bi == 3 || ((bi == 1 || bi == 2) && !(qnTypeFormer env a)) then [qxStar] else qxKeysOf env a) ++ qxKeysArgs env b r
    | _ => qxKeysOf env a ++ qxKeysArgs env fty r)
end

def qxInstPrio (env : QEnv) (n : String) : Nat :=
  match env.insts.filter (fun p => (match p with | (_, (m, _)) => strEq m n)) with
  | (_, (_, (pr, _))) :: _ => pr
  | [] => 1000

def qxUserInst (md : String) (env : QEnv) (d : QLD) : OV :=
  (match qnTopPis d.ldt 0 [] with
   | (so, concl) =>
     qxGlobal (OV.ctor 0 (olList [OV.arr (olList (qxKeysOf env concl)), (kOfE md (QE.cn d.ldn (qlsOf (d.ldps.map (fun p => QL.param p))))).kv,
       OV.sc (qxInstPrio env d.ldn), qxSome (olName d.ldn).nv, OV.arr (olList (so.map (fun i => OV.sc i)))]) (olBytes [0])))


-- 一個 inductive 的輔助常數名稱（和 qiAuxOf 同一套規則）
def qxFstS (p : String × Nat) : String :=
  match p with
  | (c, _) => c

structure QXI where
  xii : QII
  xen : Bool
  xmulti : Bool
  xrec : Bool
  xwf : List (String × Nat)
  xfs : List String
  xcl : Bool
  deriving Inhabited

def qxInfo (env : QEnv) (allN : List String) (n : String) : QXI :=
  (let ii := qiInfo env n;
   let cs := (qiIdx ii.qcs 0).map (fun p => (match p with | (i, c) => (c, (qiFields env c (qiFvs ii.qpds) (qiFB i)).length)));
   let fs := (match qStLook env.sts n with
     | some l => l.map (fun q => (match q with | (f, _) => n ++ "." ++ f))
     | none => []);
   QXI.mk ii (qiIsEnum env ii) (ii.qcs.length > 1) (kIn allN (n ++ ".brecOn")) (cs.filter (fun p => (match p with | (_, k) => k > 0))) fs (kIn env.lcls n))

def qxAuxNames (x : QXI) : List String :=
  (let I := x.xii.qin;
   let cs := x.xii.qcs;
   [I ++ ".recOn", I ++ ".ctorIdx"] ++ (if x.xmulti then [I ++ ".ctorIdx._impl"] else []) ++
   [I ++ ".noConfusionType", I ++ ".noConfusion"] ++
   (if x.xen then [] else x.xwf.map (fun p => qxFstS p ++ ".noConfusion")) ++
   (if x.xmulti then [I ++ ".ctorElimType", I ++ ".ctorElim"] ++ cs.map (fun c => c ++ ".elim") else []) ++
   (if x.xcl then [] else [I ++ "._sizeOf_1", I ++ "._sizeOf_inst"] ++ cs.map (fun c => c ++ ".sizeOf_spec")) ++
   (if x.xen || x.xcl then [] else x.xwf.map (fun p => (match p with | (c, _) => c ++ ".inj")) ++ x.xwf.map (fun p => (match p with | (c, _) => c ++ ".injEq"))) ++
   (if x.xrec then [I ++ ".brecOn.eq"] else []))

def qxReds (x : QXI) : List (String × OV) :=
  (let I := x.xii.qin;
   let r := (([I ++ ".casesOn", I ++ ".recOn", I ++ ".noConfusionType", I ++ ".noConfusion"] ++
     (if x.xen then [] else x.xwf.map (fun p => qxFstS p ++ ".noConfusion")) ++
     (if x.xmulti then [I ++ ".ctorElimType", I ++ ".ctorElim"] ++ x.xii.qcs.map (fun c => c ++ ".elim") else []) ++
     (if x.xrec then [I ++ ".below", I ++ ".brecOn", I ++ ".brecOn.go"] else []) ++ (if x.xcl then [] else x.xfs)).map (fun n => (n, OV.sc 0)));
   if x.xcl then r else r ++ [(I ++ "._sizeOf_inst", OV.sc 4)])

def qxProt (x : QXI) : List String :=
  (let I := x.xii.qin;
   [I ++ ".recOn", I ++ ".ctorIdx"] ++
   (if x.xmulti then [I ++ ".ctorIdx._impl", I ++ ".ctorElimType", I ++ ".ctorElim"] ++ x.xii.qcs.map (fun c => c ++ ".elim") else []) ++
   (if x.xen then [] else [I ++ ".noConfusionType", I ++ ".noConfusion"]) ++
   (if x.xrec then [I ++ ".below", I ++ ".brecOn", I ++ ".brecOn.go", I ++ ".brecOn.eq"] else []))

def qxBlk (x : QXI) : List String :=
  (let I := x.xii.qin;
   [I ++ ".ctorIdx"] ++ (if x.xmulti then [I ++ ".ctorIdx._impl", I ++ ".ctorElimType", I ++ ".ctorElim"] ++ x.xii.qcs.map (fun c => c ++ ".elim") else []) ++
   (if x.xen then [] else [I ++ ".noConfusionType"]))

def qxAuxRec (x : QXI) : List String :=
  (let I := x.xii.qin;
   [I ++ ".casesOn", I ++ ".recOn"] ++ (if x.xmulti then [I ++ ".ctorElim"] ++ x.xii.qcs.map (fun c => c ++ ".elim") else []) ++
   (if x.xrec then [I ++ ".below", I ++ ".brecOn"] else []))

def qxNoConf (ds : List QLD) (x : QXI) : List (String × OV) :=
  (let I := x.xii.qin;
   let np := x.xii.qnp;
   (I ++ ".noConfusion", OV.ctor 0 (olList [OV.sc (qxArity ds (I ++ ".noConfusion")), OV.sc (np + 1), OV.sc (2 * np + 2)]) ByteArray.empty) ::
   (if x.xen then [] else x.xwf.map (fun p => (match p with
     | (c, k) => (c ++ ".noConfusion", OV.ctor 1 (olList [OV.sc (qxArity ds (c ++ ".noConfusion") - 1), OV.sc k]) ByteArray.empty)))))

def qxSimps (md : String) (x : QXI) : List OV :=
  if x.xcl then [] else
  (let ii := x.xii;
   let cs := (qiIdx ii.qcs 0).map (fun p => (match p with | (_, c) => (c, (match x.xwf.filter (fun q => (match q with | (c2, _) => strEq c2 c)) with
     | (_, k) :: _ => k
     | [] => 0))));
   qxCatO (cs.map (fun p => (match p with
     | (c, k) => qxSimp md (c ++ ".sizeOf_spec") ([qxKey "SizeOf.sizeOf" 3] ++ qxTyKeys ii ++ [qxStar] ++ qxCtorKeys ii c k) ::
       (if x.xen || k == 0 then [] else [qxSimp md (c ++ ".injEq") ([qxKey "Eq" 3] ++ qxTyKeys ii ++ qxCtorKeys ii c k ++ qxCtorKeys ii c k)])))))

-- theorem 裡產生的 matcher 不登記 namespace（真 Lean 在 theorem 的非同步環境裡加入它）
def qxThmAux (env : QEnv) (mats : List (String × (List Nat × List String))) (n : String) : Bool :=
  kIn (mats.map (fun m => (match m with | (a, _) => a))) n &&
  (let cs := n.splitOn ".";
   let pre := String.intercalate "." (cs.take (cs.length - 1));
   qCKind (qFind env pre) == 2)

-- EqnInfo {declName, levelParams, type, value, recArgPos, declNames, fixedParamPerms {numFixed, perms, revDeps}}
def qxEqnInfo (md : String) (r : QSRI) : OV :=
  OV.ctor 0 (olList [(olName r.qn).nv, kNames r.qlps, (kOfE md r.qty).kv, (kOfE md r.qval).kv, OV.sc r.qrp, OV.arr (olList [(olName r.qn).nv]),
    OV.ctor 0 (olList [OV.sc r.qnf, OV.arr (olList [OV.arr (olList (r.qperm.map (fun k => if k == 0 then OV.sc 0 else qxSome (OV.sc (k - 1)))))]),
      OV.arr (olList [OV.arr (olList (r.qdeps.map (fun ds => OV.arr (olList (ds.map (fun j => OV.sc j))))))])]) ByteArray.empty]) ByteArray.empty

def qxExtEntries (md : String) (env : QEnv) (kns : List String) (ds : List QLD) : List OV :=
  (let dns := ds.map (fun d => d.ldn);
   let allN := kns ++ dns;
   let xs := (kns.filter (fun n => qCKind (qFind env n) == 5)).map (fun n => qxInfo env allN n);
   let aux := qxCatS (xs.map qxAuxNames);
   let mats := env.mats.reverse.filter (fun m => (match m with | (n, _) => kIn dns n));
   let user := ds.filter (fun d => !(kIn aux d.ldn) && !(kIn (mats.map (fun m => (match m with | (n, _) => n))) d.ldn));
   let reds := kConcatP (xs.map qxReds) ++ mats.map (fun m => (match m with | (n, _) => (n, OV.sc 4))) ++
     (user.filter (fun d => qIsRed env d.ldn && !(endsWithS d.ldn "._default"))).map (fun d => (d.ldn, OV.sc 0)) ++
     (ds.filter (fun d => kIn env.lins d.ldn)).map (fun d => (d.ldn, OV.sc 4));
   let multi := xs.filter (fun x => x.xmulti);
   [olEntry "reducibilityCore" (kSortedPairs reds),
    olEntry "Lean.protectedExt" (kSortedNames (qxCatS (xs.map qxProt))),
    olEntry "Lean.auxRecExt" (kSortedNames (qxCatS (xs.map qxAuxRec))),
    olEntry "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt" (kSortedNames (qxCatS (multi.map (fun x => x.xii.qcs.map (fun c => c ++ ".elim"))) ++ (dns.filter (fun n => (n.splitOn "._sparseCasesOn_").length > 1)))),
    olEntry "Lean.Compiler.implementedByAttr" (kSortedPairs (multi.map (fun x => (x.xii.qin ++ ".ctorIdx", (olName (x.xii.qin ++ ".ctorIdx._impl")).nv)))),
    olEntry "Lean.noConfusionExt" (kSortedPairs (kConcatP (xs.map (fun x => qxNoConf ds x)))),
    olEntry "_private.Lean.Namespace.0.Lean.namespacesExt" (kSortedNames (qxDedup (qxNamespaces (allN.filter (fun n => !(qxThmAux env mats n) && !(endsWithS n "._default") && !(kIn env.bdfqs n))) ++ env.nsr) [])),
    olEntry "Lean.Meta.instanceExtension" ((xs.filter (fun x => !x.xcl)).map (fun x => qxSizeInst md x.xii) ++
      (ds.filter (fun d => kIn env.lins d.ldn)).map (fun d => qxUserInst md env d)),
    olEntry "Lean.classExtension" ((xs.filter (fun x => x.xcl)).map (fun x => OV.ctor 0 (olList [(olName x.xii.qin).nv,
      OV.arr (olList ((qOutPos (qCType (qFind env x.xii.qin)) 0).map (fun i => OV.sc i))), OV.arr OVL.nil]) ByteArray.empty)),
    olEntry "Lean.Compiler.inlineAttrs" (kSortedPairs (xs.map (fun x => (if x.xmulti then (x.xii.qin ++ ".ctorIdx._impl", OV.sc 4) else (x.xii.qin ++ ".ctorIdx", OV.sc 2))) ++
      mats.map (fun m => (match m with | (n, _) => (n, OV.sc 0))) ++ (ds.filter (fun d => kIn env.abbs d.ldn)).map (fun d => (d.ldn, OV.sc 0)))),
    olEntry "Lean.Meta.completionBlackListExt" (kSortedNames (qxCatS (xs.map qxBlk))),
    olEntry "Lean.Meta.simpExtension" (qxCatO (xs.map (fun x => qxSimps md x)) ++ env.usim.reverse.map (fun l => qxUSimp md l)),
    olEntry "Lean.defeqAttr" (kSortedNames env.dfqs),
    olEntry "Lean.backwardDefeqAttr" (kSortedNames (env.dfqs ++ env.bdfqs)),
    olEntry "recExt" (kSortedNames (env.srecs.map (fun r => r.qn))),
    olEntry "Lean.Elab.Structural.eqnInfoExt" (kSortedPairs (env.srecs.map (fun r => (r.qn, qxEqnInfo md r)))),
    olEntry "Lean.Meta.Match.Extension.extension" (qxCatO (mats.map (fun m => (match m with
      | (n, (ks, _)) => (match qxFindLd ds n with
        | some d => (match ks with
          | np :: nd :: _ => [qxMatch d np nd]
          | _ => [])
        | none => [])))))])

-- v3.16：檔頭（`module`、`prelude`、`[public] [meta] import [all] M`）：回傳 (有沒有 prelude, import 的模組)
partial def qHdrGo (ls : List String) (inC : Bool) (pre : Bool) (ims : List String) : (Bool × List String) :=
  match ls with
  | [] => (pre, ims.reverse)
  | l :: r =>
    (let t := qTrimS l;
     if inC then qHdrGo r (!((t.splitOn "-/").length > 1)) pre ims
     else if strEq t "" || startsWith t "--" then qHdrGo r false pre ims
     else if startsWith t "/-" then qHdrGo r (!((t.splitOn "-/").length > 1)) pre ims
     else if strEq t "module" then qHdrGo r false pre ims
     else if strEq t "prelude" then qHdrGo r false true ims
     else
       (let ws := (t.splitOn " ").filter (fun w => !(strEq w ""));
        let ws2 := ws.filter (fun w => !(strEq w "public") && !(strEq w "meta") && !(strEq w "all"));
        match ws2 with
        | i :: ms => if strEq i "import" then qHdrGo r false pre (ms.reverse ++ ims) else (pre, ims.reverse)
        | [] => (pre, ims.reverse)))

def qHdrRoots (src : String) : List String :=
  match qHdrGo (src.splitOn "\n") false false [] with
  | (pre, ims) => if pre then ims else "Init" :: ims

-- 照檔頭載入 import 閉包（沒有 prelude 時隱含 `import Init`）
def qEnvLoadSrc (lib : String) (src : String) : QEnv :=
  (let roots := qHdrRoots src;
   let ms := if (match roots with | [r0] => strEq r0 "Init" | _ => false) then ofModules lib "Init"
     else List.reverse (ofClosureL lib roots (OCl.mk (Array.replicate 4096 []) [])).cout;
   qLoad lib ms 0 Array.empty (Array.replicate 65536 []) [] [] [] [] [] [] [] (Array.replicate 4096 []) (Array.replicate 4097 []))

-- 跑完整個檔案的命令，回傳最後的狀態
partial def qCmdsS (s : QS) (vs : List QBd) (stk : List QSc) (cs : List String) : QS :=
  match cs with
  | [] => s
  | c :: r => (let o := qCmdD s vs stk c; qCmdsS o.ost o.ovars o.ostk r)

def qElabOlean (lib : String) (modName : String) (src : String) : ByteArray :=
  (let s := qCmdsS (qFreshS { (qEnvLoadSrc lib src) with mdn := modName }) [] [] (qCmdSplit (src.splitOn "\n") "" false []);
   let ds := s.env.locs.reverse;
   let ks := (qIndRes s.env.isrc s.env.lcls).out;
   let ks2 := ks ++ s.env.qkc;
   olFile modName (olModuleDataK (ks2.map (fun p => (match p with | (n, _) => (olName n).nv)) ++ ds.map (fun d => (olName d.ldn).nv))
     (ks2.map (fun p => (match p with | (_, v) => v)) ++ kCInfos modName s.env [] ds) []
     ((if strEq s.env.isrc "" then [] else (qIndEntries s.env.isrc s.env.lcls).drop 1) ++ qxExtEntries modName s.env (ks.map (fun p => (match p with | (n, _) => n))) ds)))

-- LEAN0_OPTS=--insts=LIB：列出檔案裡每一行（類別名稱）的 instance，依嘗試的順序
def qInstsInfo (lib : String) (src : String) : String :=
  (let env := qEnvLoad lib;
   "instances: " ++ toString env.insts.length ++ ", default instances: " ++ toString env.dfls.length ++ "\n" ++
   String.join (((src.splitOn "\n").filter (fun l => !(strEq l ""))).map (fun c =>
     c ++ ":" ++ String.join ((qInstsOf env c).map (fun p => (match p with
       | (n, (pr, so)) => " " ++ n ++ "@" ++ toString pr ++ (if so.isEmpty then "" else "[" ++ String.intercalate "," (so.map (fun i => toString i)) ++ "]")))) ++ "\n")))

-- LEAN0_OPTS=--check=LIB：檔案裡每一行 `#check 項` 印出一行結果
def qCheckSrc (lib : String) (src : String) : String :=
  qCmds (qFreshS (qEnvLoadSrc lib src)) [] [] (qCmdSplit (src.splitOn "\n") "" false [])

-- LEAN0_OPTS 可有多個以空白分隔的選項：取出 key 開頭那一個的值
def optVal (opts : String) (key : String) : String :=
  match (opts.splitOn " ").filter (fun w => startsWith w key) with
  | w :: _ => strSub w (strLen key) (strLen w)
  | [] => ""

def compile (src deps opts : String) : String :=
  if strEq opts "--tokens" then tokDump src
  else if strEq opts "--ffi-glue" then ffiGlue src
  else if startsWith opts "--olean-info=" then ofInfo (strSub opts 13 (strLen opts))
  else if startsWith opts "--init-sigs=" then ofInitSigs (strSub opts 12 (strLen opts))
  else if startsWith opts "--init-repl=" then icReport (strSub opts 12 (strLen opts)) src
  else if startsWith opts "--check=" && !(strEq (optVal opts "--elab-olean=") "") then String.fromUTF8! (qElabOlean (optVal opts "--check=") (optVal opts "--elab-olean=") src)
  else if startsWith opts "--check=" then qCheckSrc (optVal opts "--check=") src
  else if startsWith opts "--insts=" then qInstsInfo (strSub opts 8 (strLen opts)) src
  else if startsWith opts "--init-diff=" then icDiff (strSub opts 12 (strLen opts)) src
  else if strEq opts "--init-cands" then String.join ((icCands (parseSrc (lexFrom (preludeSrc ++ src) 0))).map (fun c => c.icn ++ "\n"))
  else if startsWith opts "--olean=" then String.fromUTF8! (oleanOf (strSub opts 8 (strLen opts)) src)
  else if startsWith opts "--olean-ir=" then String.fromUTF8! (compileIR (optVal opts "--init=") (optVal opts "--olean-ir=") (parseSrc (lexFrom (preludeSrc ++ src) 0)))
  else if strEq opts "--prelude" || strEq opts "--module" || strEq opts "--interface" then compileDLM src deps opts
  else compileDL (parseSrc (lexFrom (preludeSrc ++ src) 0))

-- v3.2：給 IR 版驅動（ruolean 上的 lean0）用：olean 模式直接回傳位元組，不經過 String（Lean 字串必須是合法 UTF-8）
def compileBin (src deps opts : String) : ByteArray :=
  if startsWith opts "--check=" && !(strEq (optVal opts "--elab-olean=") "") then qElabOlean (optVal opts "--check=") (optVal opts "--elab-olean=") src else
  if startsWith opts "--olean=" then oleanOf (strSub opts 8 (strLen opts)) src
  else if startsWith opts "--olean-ir=" then compileIR (optVal opts "--init=") (optVal opts "--olean-ir=") (parseSrc (lexFrom (preludeSrc ++ src) 0))
  else (compile src deps opts).toUTF8

-- ============ 10. 宿主驱动（Lean 专用，子集编译器不处理） ============

partial def dumpTL (ts : TL) : String :=
  match ts with
  | TL.nil => ""
  | TL.cons t _ r =>
    (match t with
    | Tok.eof => "<eof>\n"
    | Tok.id s => "id " ++ s ++ "\n" ++ dumpTL r
    | Tok.num n => "num " ++ toString n ++ "\n" ++ dumpTL r
    | Tok.str s => "str " ++ s ++ "\n" ++ dumpTL r
    | Tok.sym s => "sym " ++ s ++ "\n" ++ dumpTL r)

def declLine (d : Decl) : String :=
  match d with
  | Decl.inductiveD n _ _ => "inductive " ++ n
  | Decl.structD n _ _ _ => "structure " ++ n
  | Decl.funcD n _ _ _ _ => "def " ++ n
  | Decl.classD n _ _ _ => "class " ++ n
  | Decl.instD c _ _ => "instance " ++ c
  | Decl.localD n => "local " ++ n
  | Decl.lamD n _ _ _ => "lambda " ++ n
  | Decl.skipD => "skip"
  | Decl.stopD => "stop"
  | Decl.errD => "ERROR"
  | Decl.idxD _ => "index"

partial def dumpDL (ds : DL) : String :=
  match ds with
  | DL.nil => ""
  | DL.cons d r => declLine d ++ "\n" ++ dumpDL r

partial def countTL (ts : TL) : Nat :=
  match ts with
  | TL.nil => 0
  | TL.cons _ _ r => 1 + countTL r

def usageMsg : String :=
"lean0 -- Lean 4 subset self-hosting compiler (compiles to C)\n" ++
"usage: lean --run lean0.lean [flags] <file.lean>\n" ++
"  (default)   print generated C to stdout\n" ++
"  -o <file>   write generated C to file\n" ++
"  --tokens    dump token stream\n" ++
"  --parse     dump parsed declarations\n" ++
"  --ds        dump desugared declarations\n" ++
"  --stats     print token/decl counts to stderr\n" ++
"  LEAN0_OPTS=--olean=<Mod> with -o <file>: write an empty-module .olean (v3.0)\n" ++
"  LEAN0_OPTS=--olean-ir=<Mod> with -o <file>: write a .olean with Lean IR, runnable by ruolean (v3.1)\n" ++
"  LEAN0_OPTS=--ffi-glue: print C glue so real Lean (--load-dynlib) finds @[extern] functions of an IR .olean (v3.5)\n" ++
"  LEAN0_OPTS=\"--olean-ir=<Mod> --init=<lean/lib/lean>\": call real Init's IR for prelude functions whose type matches Init (v3.6)\n" ++
"  LEAN0_OPTS=--init-repl=<lib> | --init-diff=<lib>:<name> | --init-sigs=<lib> | --olean-info=<file>: inspect real .olean files (v3.6)\n" ++
"  LEAN0_OPTS=--check=<lean/lib/lean>: elaborate each `#check e` line against real Init and print it like Lean (v3.7)\n" ++
"  --version   print version\n" ++
"  --help      show this help"

def main (args : List String) : IO UInt32 := do
  if args.contains "--version" then
    IO.println "lean0 v3.15"
    return 0
  if args.contains "--help" then
    IO.println usageMsg
    return 0
  match args.getLast? with
  | none =>
    IO.println usageMsg
    return 1
  | some path =>
    let src ← IO.FS.readFile path
    let depArg := args.length > 1 && !(args[(args.length - 2)]!.startsWith "-") && !(args.length > 2 && args[(args.length - 3)]! == "-o")
    let deps ← (if depArg then IO.FS.readFile (args[(args.length - 2)]!) else pure "")
    let optso ← IO.getEnv "LEAN0_OPTS"
    let opts := match optso with | some v => v | none => ""
    let toks := lexFrom (preludeSrc ++ src) 0
    if startsWith opts "--olean-ir=" then
      (match (List.zip args (args.drop 1)).filterMap (fun p => match p with | ("-o", v) => some v | _ => none) |>.head? with
       | some f => IO.FS.writeBinFile f (compileIR (optVal opts "--init=") (optVal opts "--olean-ir=") (parseSrc toks))
       | none => IO.eprintln "--olean-ir 需要 -o <檔案>")
      return 0
    if startsWith opts "--olean=" then
      (match (List.zip args (args.drop 1)).filterMap (fun p => match p with | ("-o", v) => some v | _ => none) |>.head? with
       | some f => IO.FS.writeBinFile f (oleanOf (strSub opts 8 (strLen opts)) src)
       | none => IO.eprintln "--olean 需要 -o <檔案>")
      return 0
    if args.contains "--stats" then
      IO.eprintln s!"tokens: {countTL toks}"
      IO.eprintln s!"decls: {countDL (parseProgram toks)}"
    if args.contains "--tokens" then
      IO.print (dumpTL (lexFrom src 0))
      return 0
    else if args.contains "--parse" then
      IO.print (dumpDL (parseSrc (lexFrom src 0)))
      return 0
    else if args.contains "--ds" then
      IO.print (dumpDL (desugarProg (expandAll (parseProgram toks))))
      return 0
    else
      let c := compile src deps opts
      let outPath := (List.zip args (args.drop 1)).filterMap
        (fun p => match p with | ("-o", v) => some v | _ => none) |>.head?
      match outPath with
      | some f => IO.FS.writeFile f c
      | none => IO.print c
      return 0
