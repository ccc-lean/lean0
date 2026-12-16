# lean0 語言參考（子集）

lean0 接受 Lean 4 語法的一個子集，編譯為 C。本文件描述該子集的完整語法
與語義。所有函式庫函式由 prelude 提供（編譯時自動前置，無需 import）。

## 1. 詞法

- 註解：`-- 行註解`、可巢狀的 `/- 塊註解 -/`。
- 識別字：ASCII 與 UTF-8 Unicode（如 `αβ`）、`«...»` 轉義識別字（可含空白）。
  限定名稱以 `.` 連接（如 `List.length`、`Nat.min`）。生成 C 時非
  `[A-Za-z0-9_]` 的位元組編碼為 `_xHH`。
- 數字：十進位、`0x`/`0b`/`0o` 進位、`_` 分隔（如 `1_000_000`）。Nat 為
  任意精度（word boxing：int63 快路徑 + heap bignum，v1.4 起）。
- 字元：`'a'`、`'\n'`（僅 ASCII），表示為 Nat 碼點。
- 字串：`"..."`，轉義 `\n \t \r \0 \" \\ \xHH \uHHHH`（`\x`/`\u` 依 Unicode
  碼點編成 UTF-8）。raw string：`r"..."`、`r#"..."#`（可多個 `#`，內容不
  處理轉義）。插值：`s!"...{expr}..."`（`{expr}` 經 `toString`，依型別派送；`\{` 表示字面 `{`）。
- Unicode 運算子映射：`≤ ≥ ≠ ∧ ∨ ¬ λ ⇒` → `<= >= != && || ! fun =>`。

## 2. 宣告

- 歸納型別：`inductive T where | C1 | C2 (x : A) (y : B) ...`（可帶型別參數
  `(α : Type)`；`deriving Inhabited`）；建構子也可寫箭頭簽名
  `| node : Tree α → α → Tree α → Tree α`（v2.6）。
- 結構：`structure S where f : A ...`、帶型別參數 `structure Pair (α β : Type) where ...`
  （v2.6；欄位存取 `x.f`；建構 `S.mk a b`；自動產生投影函式 `S.f`）。
- 函式：`def f (a b : A) (c : B) : R := e`、`partial def`、`mutual ... end`；
  隱式參數 `{α : Type}` 會被略過（型別變數自動繫結）；型別變數可用小寫英文或希臘字母。
- 方程式風格：`def f : A → B → C | p1, q1 => e1 | p2, q2 => e2`（v2.6），
  等同補上參數後 `match x, y with`。
- `where` 子句：主定義後的局部定義展開為頂層定義。
- 型別類：`class C (a : Type) where ...`、`instance ...`（字典傳遞）。
- 命名空間：`namespace Foo ... end Foo` 有名稱解析語義（宣告前綴、
  unqualified 引用優先本命名空間與 `open` 集合）；`section`/`end` 跳過。
- 跳過（parse-only）：`import`、
  `theorem`、`lemma`、`example`、`axiom`、`variable`、`universe`、
  `set_option`、`attribute`、`@[...]`（`@[extern]` 除外）、`#eval` 等、`private`/`protected`、
  `noncomputable`、`unsafe`。
- FFI（v2.7）：`@[extern "c_name"] opaque f : A → B`（或 `opaque f (x : A) : B`）、
  `@[extern "c_name"] def f … := …`：呼叫 C 函式 `c_name`，lean0 ABI（每個參數與回傳值
  都是 `lean0_obj`），輔助函式與型別對應見 `runtime/lean0_ffi.h`；IO 動作直接執行副作用。
- 入口：`def main : Nat`（印出值）或 `def main : IO Unit`（執行效果）；
  或 `compile : String → String`（讀檔、編譯、印結果，供自舉使用）。

## 3. 運算式

- 字面量：Nat、字串、字元（`'a'`、`'\n'`、`'é'`，型別 `Char`，v2.5）、`true`/`false`（視為 1/0）；小數 `1.5`、`2.5e-3`（Float）。
  數字字面值的型別由上下文決定（Nat、Int、UInt8/16/32/64、Float），未定型時為 Nat（v2.4）；
  `-5` 未定型時為 Int（v2.5）。
- 型別標註 `(e : T)`、`let x : T := e`（v2.5 起會檢查）；`(n : Int)` 與 `let i : Int := n` 會把 Nat 轉成 Int（v2.5）。
- structure 字面值 `{ x := 1, y := 2 }`、`{ p with x := 3 }`（v2.4）；匿名建構子 `⟨a, b⟩`
  （依期望型別換成 structure 的 `T.mk` 或唯一建構子；樣式 `| ⟨a, b⟩ =>`、`let ⟨a, b⟩ := e`，v2.5）。
- 前置點 `.c args`（v2.6）：依期望型別 `T` 換成 `T.c`（建構子或回傳 `T` 的函式），
  運算式與樣式皆可；期望型別未知時報錯（與真 Lean 相同）。
- 序對（v2.6）：`(a, b)`、`(a, b, c)`（右巢狀）、型別 `α × β`、`p.1`/`p.2`/`p.fst`/`p.snd`、
  樣式 `(a, b)`、`let (a, b) := e`（do 內也可 `let (a, b) ← e`）。
- 運算子（優先級低→高）：`||`、`&&`、`== != < > <= >=`、`|||`、`^^^`、`&&&`、`++ + -`、`* / %`、`<<< >>>`、`^`（右結合；Nat、`Int.pow`、Float，v2.8）；
  前綴 `!` 與 `-`（Float、Int）；Nat 的 `-` 與 `/` 飽和（`0 - 1 = 0`、`1 / 0 = 0`），`n % 0 = n`。
  運算依運算元型別派送（v2.4）：UInt 取模、Float IEEE 754、Int 任意精度（`/`、`%` 為 Euclid 除法，與 Lean 相同，v2.5）、
  Char 可比較、`++` 可串接 List/Array、
  `==` 與 `toString` 支援 List/Array/Option，String 可比大小。`==`/`!=` 對字串用
  位元組比較。
- 控制流：`if c then a else b`、`if h : c then ...`（具名）、
  `if let pat := e then a else b`、`match e with | pat => ... | _ => ...`、
  具名 `match h : e with ...`、多 scrutinee `match a, b with | p, q => ...`、
  Nat 常量模式 `| 0 => ...`、字元模式 `| 'a' => ...`（v2.5）、`| n+1 => ...`（v2.6，x ≥ k 時 n := x - k）。
- 模式（可巢狀）：`_`、變數、Nat／字元字面量、構造子（`some x`、`T.C (D x) y`）、
  匿名建構子 `⟨a, b⟩`、串列（`[]`、`[a, b]`、`x :: y :: rest`）。
- 繫結：`let x := v`、`let x : T := v`、`let rec f … := …`（v2.10，可用外層參數）；`have x : T := v`、
  匿名 `have : T := v`（綁定 `this`）；`show T from e`；`@f` 顯式應用。
- lambda：`fun x y => e`、`fun (x : T) (y : U) => e`（v2.6 起標註參與型別推斷）、
  樣式參數 `fun (a, b) => e`、`fun acc ⟨x, y⟩ => e`；`(· + 1)`、`(· * ·)`、`(·.length)`
  簡寫（括號內同層的 `·` 依序成為參數，v2.6）；閉包捕獲所有可見局部
  變數。全域函式可以當值傳遞（`xs.map inc`）與部分套用（`xs.map (add 10)`），
  在提升階段做 η 展開（v2.5）；全域函式多給參數會對回傳閉包續呼叫。
- do：`do s1; s2 ...`；`let x ← e`（bind）、`let x := e`、
  `let mut x : T := v`（可變）、`x := e`、`for i in [a:b] do ...`（範圍）、
  `for x in xs do ...`（List 或 Array；`for _ in` 亦可）、`while c do ...`、`return e`、
  `Id.run do ...`（純 do）；區塊式 `if c then ... else if ... else ...`（可省略 else、
  分支內可賦值 `mut` 變數或 `return`），迴圈內可提前 `return`（v2.3）。
  v2.9 起語句層級的 `match`、`if let p := e then …`、元組重新賦值 `(a, b) := (b, a + b)`；
  回傳型別是 `Option`／`Except` 的 do 中，`←` 失敗時提前回傳 `none`／`.error`，
  `pure`／`return` 依期望型別包成 `some`／`.ok`，`throw e` 即 `Except.error e`。
- 陣列（v2.3）：`#[a, b]`、`a[i]!`（越界印 PANIC 並回傳預設值）、`a[i]`、`a[i]?`；
  v2.7 起 `b[i]!` 也可用在 `ByteArray`（回傳 `UInt8`）。
- 點記法（v2.3）：`x.f args` 依 `x` 的型別派送到 `T.f`，接收者放在第一個型別頭為
  `T` 的參數；structure 欄位投影亦同；`(e).f` 可用。v2.5 起支援鏈 `b.p.x`、
  `c.toNat.toUInt64`、字串與字元字面值 `"abc".length`、`'a'.toNat`，以及全域常數 `origin.x`。
  v2.7 起大寫鏈 `ByteArray.empty.isEmpty`（最長的全域前綴當值）。
- 管線（v2.7）：`x |> f`（= `f x`）、`f <| x`（= `f x`）、`xs |>.map f`（= `xs.map f`）。
- 限制：函式呼叫參數須為原子運算式（複雜運算式加括號）；跨行參數建議
  加括號（無完整 offside layout）。插值 `{…}` 裡可以有字串字面值（v2.5）。

## 4. prelude 函式庫

- 內建（C runtime）：`natEq strEq strLen strByte strSub natToStr byteStr
  utf8Str strConcat toString`。`strLen` 為位元組數；`toString` 依型別派送
  （Nat／String／Bool／使用者的 `T.toString`，v2.3）；`strConcat : List String → String`（v1.7，O(總長) 拼接）。
- List：`length append map foldl foldr filter take drop all any isEmpty
  getD headD sum reverse range rangeR`（`all`/`any` 為 list 在前）。
- Option：`map isSome isNone getD`。
- Except（v2.9）：`.ok`／`.error`、`toOption isOk map mapError bind`、`throw`。
- UInt8/16/32/64（v2.4）：`ofNat toNat toFloat toUIntN land lor xor shiftLeft shiftRight`、`Nat.toUIntN`。
- Float（v2.4）：`ofNat toString neg abs sqrt floor ceil round exp log sin cos pow toUInt64 toUInt32 toUInt8 max min`、`Nat.toFloat`。
- Array（v2.3，持久向量）：`empty mkEmpty push size getD set! modify pop back! back?
  isEmpty toList foldl foldr map mapIdx filter any all reverse append range
  replicate findIdx? find? extract take drop`、`List.toArray`。
- String：`length`（字元數）、`drop`/`take`（字元級）、`push`、
  `startsWith`；v1.6 起增加 `isEmpty endsWith isPrefixOf toList foldl map
  splitOn join intercalate toUpper toLower capitalize`（大小寫轉換僅
  ASCII）；v2.5 起 `toList`/`map`/`foldl` 使用 `Char`，並增加 `any all contains get! front back
  singleton data`、`String.ofList`/`String.mk`/`List.asString`。
- Nat：`min max pow gcd`。
- Int（v2.5）：`ofNat negSucc neg toNat natAbs toString ediv emod tdiv tmod sign toFloat max min`、`Float.ofInt`；
  小整數與 Nat 同表示，超過 62 位元自動轉為大整數。
- Char（v2.5，獨立型別，表示同 Nat）：`toNat ofNat toString isDigit isUpper isLower isAlpha isAlphanum
  isWhitespace toUpper toLower`；`toString 'a'` 為 `"a"`。
- `decide b`（v2.5）：lean0 的比較本來就是 Bool，`decide` 為恆等。
- ByteArray（v2.7）：`empty mkEmpty push size isEmpty get! set! append extract toList data foldl mk`、
  `b[i]!`、`++`、`==`、`toString`、`List.toByteArray`、`String.toUTF8`、`String.fromUTF8!`。
- IO：`IO.println IO.print IO.eprint IO.eprintln`（v2.7 起接受任意可 `toString` 的值）、
  `IO.FS.readFile writeFile readBinFile writeBinFile`。

## 5. 差異與子集限制（相對完整 Lean 4）

- 多模組經分檔編譯（v2.0，見 §7）：每模組獨立成 C，靠 extern 原型鏈結；
  跨模組重名不支援（`lake0` 建置期檢查後拒絕）。
- 型別為簡單單態推斷：無依值型別、無宇宙、無證明。
- 通用泛型以型別變數（`a`/`b`）與單參數型別類（`#C` 字典）支援。
- `String.length` 與真 Lean 一致為字元數；`strLen` 為位元組數。
- Nat 與 Int 混合運算（`i + n`、`n < i`）自動把 Nat 那邊包成 `Int.ofNat`（v2.6），
  但只在兩邊型別於推斷當下都已知時；未標注的 lambda 參數須寫 `fun (x : Int) => …`。
- `(fun x => e) a`（直接套用括號內的 lambda）可用（v2.10 起）。
- 頂層名稱不可重複（v2.11 起報 `重複定義的名稱`，與真 Lean 一致）。
- 不同 structure 可以有同名欄位（v3.0 起依接收者型別找欄位位置）。
- 單子只支援 `Option`、`Except`（與 `IO`、`Id.run`）；`StateM`、`try … catch` 不支援。

## 6. 語法覆蓋矩陣（v2.11 盤點）

| 特性 | 狀態 | 備註 |
|---|---|---|
| `inductive`／`structure`／`class` + `instance` | 支援 | 字典傳遞；`deriving Inhabited`、`deriving BEq`（v2.9）；`instance : C T := ⟨f, g⟩`、`C.m` 方法名稱（v2.9） |
| `Except`、`throw`、Option/Except 的 do `←` | 支援 | v2.9；迴圈內的 `←`／`return`／`throw`（v2.11）；其他單子（`StateM` 等）、`try … catch` 不支援 |
| `def`／`partial def`／`mutual`／`where` | 支援 | |
| `namespace` 名稱解析／`open` | 支援 | 前綴、unqualified 解析（v1.1） |
| `let`／`have`／`show`／`@f`／`fun`／`let rec` | 支援 | `let rec` v2.10 |
| `do`（`let mut`、`for`、`while`、`return`、`Id.run`、`break`、`continue`） | 支援 | `let mut` 僅限 do 內；區塊 if 與迴圈內 return（v2.3）；`break`／`continue`（v2.10）；`for (a, b) in …` 解構（v2.11）；無法解析的語句報語法錯誤（v2.11） |
| `Array`、`#[..]`、`a[i]!`/`a[i]?` | 支援 | v2.3 |
| 點記法 `x.f`、鏈 `a.f.g` | 支援 | v2.3；鏈與字面值接收者 v2.5 |
| `UInt*`／`Float`／structure 字面值 `{ x := .. }`／型別標註 | 支援 | v2.4；structure 欄位預設值 `f : T := e`（v2.11） |
| `Int`／`Char` 型別／匿名建構子 `⟨..⟩` | 支援 | v2.5 |
| 前置點建構子 `.c`、建構子箭頭簽名、方程式風格定義、`n+k` 樣式 | 支援 | v2.6 |
| 帶參數 structure、`Prod`／`(a, b)`／`α × β`／`p.1` | 支援 | v2.6 |
| `(· + 1)`、`fun (x : T)`、`fun (a, b)`、Nat→Int 自動轉型 | 支援 | v2.6；`(·.f)` 欄位／方法（v2.11） |
| `match`（巢狀、多 scrutinee、串列、Nat／字串字面量、具名、`n+k`、`(a, b)`、`.c`、`_x`） | 支援 | 巢狀 match 的分支依欄位歸屬（v2.11，同真 Lean） |
| `s!"..."` 插值、raw string、`\xHH`/`\uHHHH` 轉義 | 支援 | 插值依型別呼叫 `toString` |
| Nat 任意精度 | 支援 | word boxing + bignum（v1.4） |
| 泛型 | 部分 | 型別變數 + 單參數型別類（`#C` 字典） |
| IO | 部分 | `println/print/eprint/eprintln`、`FS.readFile/writeFile/readBinFile/writeBinFile`、`getEnv`、`monoMsNow`（v2.10）；`main (args : List String)`（v2.10） |
| 多模組 | 支援 | 分檔編譯（v2.0，§7）；跨模組重名/型別類別不支援 |
| 部分應用、全域函式當值 | 支援 | v2.5（η 展開）；帶型別類別字典的函式當值，例如 `max`（v2.11） |
| 證明／依值型別／宇宙／`syntax` 巨集 | 不支援 | |
| `abbrev` | 支援 | v2.10：型別別名代換；其他當 `def` |
| `theorem` `lemma` `example` `axiom` `variable` `universe` `set_option` `attribute` `@[...]` `#eval` `private`/`protected` `noncomputable` `unsafe` | 跳過 | parse-only |
| `trimAscii`/`dropEnd`/`takeEnd`/`splitToList`（Lean 4.36 名稱） | 支援 | v2.10；`String.Slice` 當成 `String`；舊名 `trim`/`dropRight`/`takeRight` 也可用 |
| 排序 `mergeSort`/`qsort`、`max?`/`min?` | 支援 | v2.10；省略比較函式時限 Nat/Int/Float/Char/String |

## 7. 分檔編譯與介面檔（v2.0）

編譯器主體 `compile (src deps opts : String)` 由環境變數 `LEAN0_OPTS`
選擇三種逐模組模式（未設定時為舊單檔行為，輸出完全不變）：

| `LEAN0_OPTS` | 作用 | 輸入 |
|---|---|---|
| `--prelude` | 只輸出 prelude 的 C 定義（`f_List_*` 等），無 `main` | `deps` 忽略 |
| `--interface` | 只輸出本模組的**介面**（`.i0`：`def`/`inductive` 名稱、型別、ctor 參數數、欄位表；body 皆 `:= 0`） | `deps`=依賴 `.i0` 串接、`src`=本模組 |
| `--module` | 輸出本模組的 C（自有 `f_*` 定義 + 對 prelude/依賴以原型引用 + ctor/字典 static） | 同上 |

- 驅動程式（編譯後執行檔）以 `argv[argc-2]` 讀依賴、`argv[argc-1]` 讀原始碼，
  `LEAN0_OPTS` 決定模式；串接整包時只給一個檔名（舊行為）。
- 介面 `.i0` 為**文字**格式，可 diff／手改；`lake0` 逐模組產 `.i0`、`.c`，
  最後一次 `cc` 鏈結。
- 限制：跨模組**不得重名**（`lake0` 以 `check_names` 拒絕）；跨模組
  **型別類別/字典**不支援（呼叫端會因字典標籤不一致而在鏈結期報未定義
  符號，屬 loud failure）；依賴介面不得定義 `main`/`compile`（解析停止點）。
- `lake0 build --concat` 保留舊單檔串接路徑一版，供問題二分。

## 8. 編譯管線與語句式 IR（v2.1）

C 生成分兩段：**純式**（字面值、變數、內建運算、無副作用呼叫）直接內聯為
C 運算式；**非純式**（`match`、`let` 串、含 `do` 區塊的 `if`）降為
**語句序列**，暫存變數 `_t<n>` 由呼叫鏈線性編號（`CodeR`/`CodeA` 記錄
`code`、`nxt` 與參數暫存清單），不再使用 GNU 語句運算式 `({ ... })`。
函式主體若在尾位置自我呼叫（單態、參數數相符）則轉成 `while (1)` ＋
參數重綁定 `continue`（僅限自尾遞迴，互遞迴不轉）；`match` 產生
`switch (((Node*)(s))->tag)`，`| _` arm 對應 `default:`（有 `_` arm 時
不再補空 `default`）。變數語意：`let x := v` 若 `x` 已在作用域（含 `do`
區塊的 `x := v` 語句）則降為賦值；否則以 `{ V v_x = ...; }` 開新作用域。
閉包呼叫依 arity 走 `rt_ap0..3`，≥4 個參數退回 `rt_apply`。

## 9. `.olean` 寫出（v3.0）

- `LEAN0_OPTS=--olean=<模組名> lean0 X.lean > X.olean`（種子：`LEAN0_OPTS=--olean=<模組名> lean --run lean0.lean -o X.olean X.lean`）。
- 格式：Lean 4.36 的 compacted region（檔頭版本 2）。檔頭之後是物件圖：子物件在前（後序），內容相同的物件只寫一份
  （與 Lean 的 `object_compactor` 一樣做結構共用），根物件位址寫在 0x58；基底位址 = 模組名稱 `Name` 雜湊
  `% 0x7f0000000000`，再對齊 64 KiB。`Name` 的雜湊（MurmurHash64A 種子 11 與 `mixHash`）存在建構子的純量區。
- v3.0 寫出的是「空模組」的 `ModuleData`：`import Init`（一般與 meta 各一筆）、沒有常數、兩筆環境擴充
  （`modPkgExt`、`deprecatedModuleExt`）。對空的 Lean 檔，結果與 `lean -o` 逐位元相同；真 Lean 可以 `import` 它，
  `ruolean inspect` 讀得懂。程式裡的定義：IR 見第 10 節（v3.1），常數（kernel `Expr`）在 v3.3。


## 10. Lean IR 輸出（v3.1–v3.9）

- `LEAN0_OPTS=--olean-ir=<模組名> lean0 X.lean > X.olean`，或 `lean0 X.lean -o X.olean` 搭配同一個 `LEAN0_OPTS`。
  產生的 `.olean` 在 `Lean.IR.declMapExt` 裡放 Lean 4.36 的 `IR.Decl`，可用
  `LEAN_LIB=<lean>/lib/lean ruolean run X.olean main [參數…]` 執行。
- 宣告名稱是 `_lean0.<原名>`；入口是 `main`：`def main : IO Unit` 對應 `main (w : void)`，
  `def main (args : List String)` 對應 `main (args : tobj) (w : void)`，純值的 `main` 會印出結果。
- 型別一律是 `tobj`（Nat、Char 等都是 boxed），呼叫 `Init` 外部函式時依呼叫慣例表（`irSig`）
  轉成 `u8`/`u32`/`u64`/`float` 等純量；`IO` 函式傳 `◾` 當 world，取 `EST.Out` 的欄位 0。
- prelude 有一份 IR 專用版本（`irPreludeSrc`，函式名 `ir_<內建名>`），用 `Init` 的 `String`、`Array`、
  `ByteArray`、`Int`、`Float` 外部函式實作 lean0 的內建原語；只會寫出從 `main` 可達的宣告。
- 引用計數（v3.2）：仿 Lean 的 `ExplicitRC`，以活躍度分析在最後一次使用後 `dec`、在消耗前（之後還會用到時）`inc`；
  `proj` 取出的欄位視為借用，之後還要用才 `inc`。參數的借用標記用推斷決定（仿 `inferBorrow`：從全部借用開始，
  被消耗、回傳、跳到 join point，或在尾呼叫中傳給自有參數的改為自有，反覆到不動點）；被當成閉包的函式與 `main` 一律自有。
  外部函式的借用與真 Lean 的宣告一致（`irSig` 的 `b`／`o`）。獨占的 `Array`、`String`、`ByteArray` 因此能就地更新。
- 閉包只捕捉本體用到的變數（v3.2；C 後端也受惠）。
- 宣告依 `Name.quickLt` 排序寫出，與 Lean 匯出 `declMapExt` 的順序相同。
- ruolean 上執行的 lean0 可以用 `-o 檔案` 寫出 `.olean`（ruolean 的 stdout 會把非 UTF-8 位元組換掉，所以二進位輸出要寫檔）。
- 常數（v3.3）：`.olean` 寫出 kernel 常數，真 Lean 可以 `import` 後 `#check`／`#eval`：
  - `main` 寫成 `opaque main : IO Unit`（或 `List String → IO UInt32`），`#eval main` 執行 lean0 產生的 IR。
  - 使用者寫的一階純函式（至少一個參數，參數與回傳型別都是 `Nat`、`String`、`Bool`、`Char`，或它們的
    `List`／`Option`／`Array`）寫成同名的 `opaque` 常數，參數名稱沿用原始碼；IR 端多一個同名別名宣告呼叫 `_lean0.<原名>`。
    回傳 `IO` 的宣告不匯出；多型與函式型別參數見下面 v3.5，用到使用者型別的見 v3.4。
  - `opaque` 的值是型別的一個居民（`0`、`""`、`false`、`[]`、`none`、`#[]`，`IO α` 用 `fun w => EST.Out.ok v w`），
    只給 kernel 檢查用；執行時用的是 IR。
  - kernel `Expr` 的 `data` 欄位（雜湊、深度、旗標、鬆綁 bvar 範圍）照 Lean 4.36 的計算公式產生，錯了真 Lean 的
    `Expr` 比較會失敗，所以用 `leanchecker` 重新檢查。
  - 另外寫出 LCNF 的 impure 簽名（`Lean.Compiler.LCNF.impureSigExt`：參數的 IR 型別與借用旗標），真 Lean 的 `#eval`
    編譯呼叫端時要用；其餘 IR 宣告名稱列在 `extraConstNames`，IR 直譯器才找得到所在模組。
  - 匯出的名稱若與 `Init` 相同（例如 lean0 允許、真 Lean 不允許的 `def flip`），真 Lean `import` 會失敗。
- 使用者型別（v3.4）：哨兵 `__preludeEnd` 之後的 `inductive`／`structure` 也寫成 kernel 常數，真 Lean `import` 後可以
  `match`、寫結構遞迴、用 `{ x := 1, s := "a" }`、`p.x`、`{ p with x := 2 }`，`#eval` 也能編譯用到它們的程式：
  - 依相依關係分成 mutual 區塊（互相可達的型別一組）；nested（欄位是 `List T` 之類含區塊型別的型別）、reflexive
    （函式型別的遞迴欄位）、用到不認識型別的整個區塊跳過。型別的 universe 固定是 `Type`，型別參數都是 `Type`。
  - 每個型別寫出 `inductInfo`、各建構子的 `ctorInfo`、`T.rec`（`recInfo`，含規則）、`T.casesOn`；遞迴的區塊（v3.5 起含
    mutual 區塊，motive 叫 `motive_1`…、函式叫 `F_1`…）另有 `T.below`、`T.brecOn.go`、`T.brecOn`；`structure` 另有投影函式 `S.f`（值是 `Expr.proj`）與 `S.mk._flat_ctor`。
    形狀照 Lean 的產生方式，`tools/olean_cmp.lean` 會與真 Lean 編同一個檔案的結果逐項比對。
  - 編譯器快取：真 Lean 對匯入的型別不重算，要由定義型別的模組寫好。`monoTypeExt`（型別 := `lcErased`，建構子 :=
    `∀ {a : lcErased}, 欄位的 mono 型別 → …`，型別參數變成 `lcAny`、`Char` 變 `UInt32`、`Unit` 變 `PUnit`、trivial 結構換成它的欄位）、
    `trivialStructureInfoExt`／`impureTrivialStructureInfoExt`（非遞迴、單一建構子、恰好一個欄位）、`impureTypeExt`
    （沒有欄位的建構子全部是 → `tagged`／`UInt8`／`UInt16`；都有欄位 → `obj`；混合 → `tobj`）、`ctorLayoutExt`（物件欄位依序編號，
    `USize` 接在後面，純量欄位依 8／4／2／1 位元組排位移），以及 `structureExt`、`projectionFnInfoExt`、`auxRecExt`。
  - 參數或回傳是使用者型別的函式只在 lean0 與真 Lean 的值表示法相同時匯出：型別不是 trivial 結構、IR 型別是
    `obj`／`tobj`／`tagged`，每個欄位都是物件欄位（型別參數、`Nat`、`String`、`List`／`Option`／`Array`、同樣安全的使用者型別）。
    列舉型別（每個建構子都沒有欄位）在簽名裡寫成 `tobj`，真 Lean 呼叫端會 box 成 `box(cidx)`，與 lean0 相同。
    有 `Bool`、`Char`、`UInt*`、`Unit`、函式欄位或列舉欄位的型別，真 Lean 存成純量或拆掉外殼，所以不匯出。
    `opaque` 的值用第一個欄位都有預設值的建構子組出。
- v3.5 補齊：
  - 多型函式：型別變數（依第一次出現的順序）變成隱式參數 `{α : Type}`；IR 的別名宣告前面多出同樣個數的 `◾` 參數，
    與真 Lean 的呼叫慣例相同。真 Lean 把任何 `α` 的值都 box 起來傳，lean0 不檢查型別變數的值，所以 `α := Float`、
    `UInt64` 也正確。有型別類別參數（`[BEq α]`）的不匯出（lean0 用字典傳遞，與真 Lean 不同）。
  - 函式型別的參數（`f : α → β`、`p : Nat → Bool`）：真 Lean 傳進來的閉包經 `lean_apply` 呼叫，引數與結果都是 box 過的，
    與 lean0 的表示相同。回傳函式的宣告不匯出（真 Lean 會把它 eta 展開成更多參數）。
  - `opaque` 的值：型別的預設值，沒有時用同型別的參數（`myId x := x`），再沒有用 `sorryAx`（只給 kernel 檢查）。
  - inductive 建構子的欄位名稱：`| s (o : Od)` 寫成 `o`，簽名裡沒有名稱的箭頭參數與真 Lean 一樣取 `a`、`a_1`…，
    所以 `#check @T.rec` 的顯示與真 Lean 相同。
  - UTF-8：`String.length`、`take`／`drop`、`toList`、`map`、比較、`splitOn` 在 C、IR（ruolean）與真 Lean 匯入三種後端一致
    （`tests/io_utf8.lean`）。Lean 字串必須是合法 UTF-8，lean0 的位元組原語只在字元邊界切開，所以結果相同。
  - `@[extern "c"]` FFI：寫成 IR 的 `Decl.extern`（參數是自有的 `tobj`，`ExternAttrData` 是 `[standard `all "c"]`）。
    C 端用同一份 `runtime/lean0_ffi.h`，以 `-DLEAN0_FFI_LEAN_H` 編譯時改成 lean.h 的 ABI（`lean0_obj` 是 `lean_object*`，
    多出 `lean0_dec`）。ruolean：連進 lean.h 相容層 `leanffi` 後 `ruolean run --native lib.so X.olean main`。
    真 Lean：直譯器用名稱編碼（`l___lean0_f`）找原生實作，`LEAN0_OPTS=--ffi-glue lean0 X.lean > glue.c` 產生轉接函式，
    與 C 檔一起編成 `.so`，`lean --load-dynlib=lib.so` 後 `import` 執行（`tests/ffi/`）。
- v3.6：
  - 匯出函式的 universe 參數：自動繫結的型別變數依出現順序取 `u_1`、`u_2`…；用在 `List`／`Option`／`Array`／`Prod` 等
    型別引數裡的是 `{α : Type u_1}`，用在使用者型別引數裡的固定是 `Type`，其餘是 `{α : Sort u_1}`；明寫的 `{α : Type}` 是
    `Type`，`{α : Type u}` 照真 Lean 也寫成 `u_1`。型別裡的常數帶 level 引數（`List.{u_1}`、`Prod.{u_2, u_1}` 化成 `max`）。
  - 讀真 `Init`：`LEAN0_OPTS="--olean-ir=M --init=LIB"`（`LIB` 是 Lean 4.36 的 `lib/lean`）讀 `Init` 的 `.olean` 與 `.ir`，
    prelude 中名稱與 kernel 型別都與 `Init` 相同的函式（`--init-repl=LIB` 列出）在完整套用時改呼叫 `Init` 的 IR，
    依 IR 簽名補 `◾`、unbox 純量引數、box 純量結果，借用參數不消耗。其他除錯選項：`--olean-info=FILE`、`--init-sigs=LIB`、
    `--init-diff=LIB:名稱`、`--init-cands`。`LEAN0_OPTS` 可用空白分隔多個選項。
  - 讀檔：`baRead` 在真 Lean 下由 `unsafe def baReadImpl`（`@[implemented_by]`）實作；lean0 的剖析器略過 `unsafe` 宣告。
  - 語法修正：`!` 的運算元與 Lean 一樣在優先序 40 解析（含 `==`、`::`、`++`，不含 `&&`、`||`）；list 樣式在不同分支重用
    變數名稱時改為同時代換並避開捕捉。
- v3.7：
  - `#check`：`LEAN0_OPTS=--check=LIB lean0 X.lean` 讀 `Init` 的常數，對每一行 `#check e` elaborate 後印出 `e : T`；
    `e` 是單一常數名稱時印簽名（`名稱.{universe} 綁定子 : 型別`），跟 Lean 一樣。語法：`fun x => e`、`fun (x : A) => e`、
    `∀ x, p`、`(x : A) → B`、`A → B`、`A × B`、`a = b`、`@f`、`_`、`(e : T)`、`[a, b]`、`(a, b)`、`e.f`、`Type n`、`Sort n`、`Prop`、
    數字（`Nat`）與字串字面值。名稱照 `export` 的別名解析（`some` 是 `Option.some`）。
  - 樣式中的 `true`／`false` 是 `Bool` 的建構子（以前誤當成變數）。
  - 測試：`tools/check_test.sh`（有 `Init.olean` 才跑）：`tests/check/basic.lean` 與真 Lean 逐字相同；`tests/check/init_sample.lean`
    （`Init` 抽樣 1810 個常數）相同的條數不能低於 `init_sample.min`。`CHECK_DIFF=檔案` 會寫出不同的條目。
- v3.8：
  - `#check` 的印出照 Lean 的 `Format` 排版（寬度 120），支援 coercion `↑x`、結構實例 `{ x := … }`／`⟨…⟩`、`match`、
    `if then else`、`xs[i]`、`∃`、`{ x // p }`、範圍、`#[…]`、`h ▸ m`、`have`／`let`、位元運算與更多中綴／前綴記法；
    證明印 `⋯`，等於預設值的 optParam 省略，綁定子命名與 Lean 相同。`tests/check/notation.lean` 與真 Lean 逐字相同。
  - 樣式比對修正：字面值群組（如 `(0, true)`）沒有吻合時會落到 `_` 分支（以前會誤吻合）。
- v3.9：
  - `#check` 的型別類別合成（`Init` 的 instance、預設 instance、區域 instance、outParam）、運算子（`binop%`／`binrel%`／`unop%`）、
    coercion（`↑`，型別未知時延後）、數字（`OfNat`／`OfScientific`）、optParam 預設值。
  - 語法：`if c then a else b`、`if h : c then a else b`、`let x := v; b`、`have h : T := v; b`、`show T from e`、`⟨a, b⟩`、`#[a, b]`、
    `xs[i]`（證明取區域假設）、`xs[i]!`、`xs[i]?`、`s!"x{e}"`、`∃ x : T, p`、`1e3`、`<$>`、`>>=`、`<<<`、`>>>`、`&&&`、`|||`、`^^^`。
  - 測試：`tests/check/elab.lean` 與真 Lean 逐字相同。
- v3.10：
  - 宣告（`--check=LIB` 之下）：`def`／`theorem`／`abbrev`／`example`、`@[reducible]`、`noncomputable`／`private`／`protected` 修飾、
    universe 參數（`Sort u`、`Type _`、`max u v`、`u+1`）、`namespace`／`section`／`end`／`open`／`universe`／`variable`。
    `--elab-olean=M` 把結果寫成 `M.olean`（`defnInfo`／`thmInfo`）。
  - `match d1, d2 with | p1, p2 => e | …` 與等式風格 `def f : A → B | p => e | …`：pattern 可以是變數、`_`、建構子（含
    `none`／`some p`、`true`／`false`、`[]`、`x :: xs`、`[x]`、`(a, b)`）、自然數字面值與 `n+k`；編成真 Lean 形狀的 matcher
    （`f.match_N`），分支的期望型別依 pattern 代換。還不支援：結構遞迴（遞迴呼叫）、`instance`／`structure`／`inductive` 宣告、`do`。
  - 測試：`tests/decl/*.lean` 與 `.out`，`tools/decl_test.sh`。
- v3.11：
  - `inductive`／`structure`／`class`／`instance`（`--check=LIB` 之下，`--elab-olean=M` 寫進 `M.olean`）。型別宣告沿用 v3.4 的
    kernel 產生器（`rec`、`casesOn`、`recOn`、`below`、`brecOn`、`noConfusionType`、`noConfusion`、`ctorIdx`、`ctorElim`、
    `sizeOf`、`injEq`…），全部常數與真 Lean 相同。
  - 環境擴充也照真 Lean 寫：`reducibilityCore`、`protectedExt`、`auxRecExt`、`sparseCasesOnExt`、`implementedByAttr`、
    `noConfusionExt`、`namespacesExt`（含 `namespace`／`section` 登記的名稱）、`instanceExtension`（含 DiscrTree 鍵）、
    `classExtension`、`inlineAttrs`（含 `abbrev`）、`completionBlackListExt`、`simpExtension`（`sizeOf_spec`、`injEq`）、
    matcher 的 `Match.Extension`。所以真 Lean `import` 後 `simp`、`cases`、`induction`、`injection`、`decide` 與型別類別合成都與
    匯入真 Lean 編的 `.olean` 一樣。`tools/olean_ents.lean` 印出這些項目，`tools/decl_test.sh` 排序後與真 Lean 比對。
  - `class` 的投影型別是 `{params} → [self : C ps] → T`（欄位型別沒用到的參數是顯式的，如 `Foo.bar : (α : Type) → [self : Foo α] → Nat`），
    不產生 `sizeOf`／`inj`。`instance` 支援 `⟨…⟩`、`{ x := … }`、`where` 三種寫法、`(priority := n)` 與具名 instance；
    沒有名稱時照 Lean 的 `mkInstanceName` 產生（`instToStringPt`、`instSzProd`、`instOfNatPtOfNatNat`，型別沒有本模組常數時加
    `_<模組>` 後綴，重名加 `_1`…），型別裡的 `OfNat T 0` 改用原始字面值。
  - 還不支援：reflexive inductive（建構子有回傳本型別的函式欄位，如 `| n : (Nat → W) → W`）、`deriving`、`extends`、結構遞迴、`do`。
    用 lean0 elaborate 的 `def` 在真 Lean 裡不能 `#eval`（沒有寫 LCNF／IR），要執行用 C 或 IR 後端。
- v3.12：
  - 結構遞迴：遞迴呼叫照 Lean 的 `Structural` 編成 `brecOn`（`f._f`、`_unsafe_rec`、`_sunfold`、`recExt`、`eqnInfoExt`）。
    還不支援：`termination_by`／`decreasing_by`（well-founded 遞迴）、`mutual` 的結構遞迴。
  - `do`：`←`、`let mut`、`x := e`、`if`／`unless`、`for x in xs`、`return`、`break`、`continue`、`(← e)`。
  - `match` 的 sparse casesOn（`X._sparseCasesOn_N`）。
  - `deriving BEq, Hashable, Repr, Inhabited` 與 `deriving instance C, D for T`；還不支援 `DecidableEq`、`Ord`（要 tactic）。
  - 結構欄位預設值（`S.f._default`）與結構實例 `{ x := e, y := e' }`、`{ s with x := e }`、`{ … : T }`、`{ x, y := e }`；
    還不支援 `extends` 與巢狀欄位 `{ a.b := e }`。
- v3.13：
  - 使用者記法：`infixl:p "sym" => f`、`infixr`、`infix`、`prefix`、`postfix`、`notation:p a:p "sym" b:p => rhs`（`max`／`arg`／`lead`／`min` 也可）。
  - `syntax:p "kw" term:p : term` 加 `macro_rules | `(kw $x) => `(…)`；`macro "kw" x:term:p : term => `(…)`。
  - 只支援 `term` 類別、`$x` 形式的 antiquotation、每個 `syntax` 一個樣式；符號不可與內建運算子重疊。
- v3.14：
  - tactic：`rfl`、`exact`、`intro`／`intros`、`apply`、`constructor`、`·`、`rw`／`rewrite`（`←`、`at h`）、`induction x with | c xs => …`、
    `cases x with …`（沒有 `with` 時依建構子順序留下目標）、`have`、`show`、`exfalso`、`trivial`、`assumption`、`t1 <;> t2`、`;`。
  - 還不支援：`rw … at *`、`induction`／`cases` 的目標依賴其他假設（要 revert）、有 index 的歸納型別、`case` 標籤。
- v3.15：
  - `decide`；`simp`、`simp only`、`simp [h, f, ← e]`、`simp at h`／`at h₁ h₂`／`at *`／`at h ⊢`（全域 simp set、Nat 字面量運算、
    `if … then … else` 條件已知時化簡、交換律類引理照 Lean 的順序只往「較小」的方向重寫）。
  - `@[simp] theorem …`（結論是等式）加進 simp set 並寫進 olean；`theorem … := rfl` 照 Lean 標記為 defeq。
  - 還不支援：`omega`（v4.2）、非等式的 `@[simp]`、遞迴或 `match` 定義的 `simp [f]`、`simp_all`、`simp?`。
- v3.16：
  - `inductive`／`structure`／`class`：參數與 index 可以是任意型別（含依值型別、函數型別、`Sort u`），universe 多型、`Prop`，
    結果 universe 會推斷；產生的 recursor 與輔助常數（`casesOn`、`recOn`、`noConfusion`、`ctorIdx`、`injEq`、`sizeOf`、
    `below`／`brecOn`、投影、`_flat_ctor`）與真 Lean 相同。
  - 還不支援：`structure … extends`；有 index 的型別只有 `rec`／`casesOn`／`recOn`；`Prop` 遞迴型別的 `below`。
  - `match`：「_」或變數列寫在建構子列之前時保持由上到下的順序（v3.16 之前 C 後端在這種情形會配錯列）。
- v3.17：
  - `structure … extends A, B`、欄位預設值（可覆寫父結構的預設值）、`{ s with … }` 與 `{ x := …, … }` 填父結構的欄位。
  - 具名引數 `f (x := e)`、明確 universe `f.{u}`、`def f.{u} …`、`<|`、`|>`、`x |>.f`、implicit lambda。
  - `class C (α : Type) (β : outParam Type)`、`semiOutParam`；`instance … where f a := …` 寫在同一行。
  - `syntax (name := n) …`。
  - 還不支援：模組系統的公開 olean（`@[expose]`）、有 index 的型別的 `noConfusion`／`inj`／`sizeOf`。
- v3.18：
  - `instance` 的參數可以寫 `[x : C α]`；`abbrev class`；`Prop` 的 instance 是 theorem。
  - `Prop` 結構與證明欄位：證明投影是 theorem，`inj`／`injEq` 只比對資料欄位。
  - tactic `subst h`。
  - `@&` 借用參數、`protected def`、`∀ x ∈ s, p`、`∃ x < n, p`、`a ∉ s`、`p.1`／`p.2`、`f a ..`（其餘明確引數填 `_`）。
  - `inductive _root_.X`／`structure _root_.X`／`def _root_.X.y` 寫在 namespace 裡；namespace 內的 `deriving instance C for T`。
  - `decide` 與 `rfl` 遇到 `2^16 < 2^32` 這類 Nat 運算時直接算，不再一元展開。
- v3.19：
  - 可選參數 `(x : T := v)`、`(x := v)`：型別是 `optParam T v`，`#check @f` 照 Lean 印出 `@`，定義本體看到的參數型別去掉註記。
  - `show T from e`、`show T; e`（先跟期待型別合一，再寫成 `have this : T := e; this`）；`.c` 在期待型別找不到 `C.c` 時先展開定義再找。
  - `f do …`（`do` 當最後一個引數），`for x in e do`／`unless c do` 的條件裡不吃 `do`。
  - `export NS (a b)`；`protected` 宣告不能用短名解析。
  - 單一判別式、單一變數樣式的 `match d with | y => b` 照 Lean 展成 `let y := d; b`。
  - `simp [f (g _ _) (h _ _)]`、`simp [h.symm]`：複合項當 simp 引理，剩下的 `_` 照 Lean 的 `abstractMVars` 抽成參數。
  - 還不支援：判別式的型別依賴前一個判別式的 `match`（`match a, h with`）、自動推廣、矛盾情形與 `nomatch`。
- v3.20：
  - 依值 `match`：有 index 的型別（`inductive Vec (α : Type) : Nat → Type`）的 pattern，例如 `def Vec.head : Vec α (n+1) → α | .cons a _ => a`
    只需要 `cons` 一種情況；`match b, h with | _, rfl => …` 讓 `b` 由 `rfl` 決定。
  - 分支失敗時自動把判別式型別裡的 index 加成判別式（`Vec.map` 的 `| .nil => … | .cons a v => …`）。
  - class 的 instance-implicit 欄位 `[inh : Inhabited α]` 可以不寫，會合成 instance；`‹C α›.1`、`(inferInstance : C α).f`。
  - 還不支援：有 index 的型別的結構遞迴（改用其他參數遞迴）、同建構子的 injection、`match h with | rfl`（沒寫 `b`）、`nomatch`／`nofun`。
- v3.21：
  - 有 index 的型別可以做結構遞迴（`def Vec.map (f : α → β) : Vec α n → Vec β n | .nil => .nil | .cons a v => .cons (f a) (v.map f)`），
    也會產生 `noConfusion`、`injEq`、`sizeOf_spec` 等輔助常數。
  - 依值 match：`match h with | rfl => …`（不必寫 `b`）、`| Eq.refl _ => …`、index 是式子的 pattern（`def h : P [3] → Nat | .b x => x`）。
  - `nomatch e`、`nofun`：`e` 的型別沒有建構子（`False`、`Empty`、空的 `inductive`）。
  - 還不支援：`nomatch` 要靠 `noConfusion` 推出矛盾的情形（`(h : 1 = 2)`、`(h : n < 0)`）、`| .refl _ =>`。
- v3.22：
  - `nomatch h`／`nofun` 的矛盾情形（`(h : 1 = 2)`、`(h : n < 0)`、`Fin 0`）；`contradiction` tactic（`False`、`¬ p` 與 `p`、`a ≠ a`、`¬ (a = a)`、不同建構子的等式、`decide` 為假）。
  - `match` 的值 pattern：字串、字元、`UInt8` 等、負的 `Int`（`| "x" => … | 'a' => …`），照 Lean 用 `dite` 與 `Decidable` instance。
  - `match` 自動推廣：型別依賴判別式的區域變數（`(h : f b = 1)`）會一起被 match，分支裡看到的是精煉過的 `h`。
  - 巢狀 `match` 依 `|` 的欄位判斷分支歸屬，可以不加括號；分支 `|` 可以從第 0 欄開始。
  - 標頭裡自動綁定的變數，型別裡沒決定的部分變成最前面的 `{α}`（`theorem getD_none : (none : Option α).getD a = a`）。
  - `Bool` 放在型別位置時當成 `b = true`；`instance … : DecidableRel r | p₁ => … | p₂ => …`（instance 的值用分支寫）。
  - tactic 區塊裡的 `match x, y with | … => tac`；`<|>`、`>>`。
  - `Empty.rec`、`False.rec` 這類遞迴子少給主要目標時照 Lean 做 eta 展開。
  - 還不支援：tactic `match` 產生的變數名稱與真 Lean 的 macro scope 不同（證明值相同但綁定子名稱不同）、`.refl _` 的點號建構子參數。
- v3.23：
  - `simpa [lemmas] using e`、`simpa`（有 `this` 時 simp at this）；`rw [foo_iff]`、`simp [foo_iff]`（`↔` 規則）。
  - `refine ⟨?_, h⟩`、`exists x, y`、`suffices h : t by tac`、`funext x`、`rwa`、`change t`、`next => tac`、`try tac`、`first | t₁ | t₂`、
    `all_goals tac`、`repeat tac`、`skip`、`classical`、`(tac; tac)`、`{ tac }`。
  - `rcases h with ⟨a, b⟩ | c`、`obtain ⟨x, hx, rfl⟩ := h`、`rintro ⟨a, b⟩ (c | d)`、`by_cases h : p`、`let ⟨a, b⟩ := h`、
    `replace h : t := e`、`rename_i a b`、`intro ⟨a, b⟩`、`left`／`right`、`revert h`、`generalize h : e = x`、`infer_instance`、`unfold f g`（非遞迴定義）。
  - 還不支援：`omega`、`simp_all`、`split`、`ext`、`dsimp`、遞迴定義的 `unfold`、`case`、`conv`；`let ⟨⟩`／`intro ⟨⟩`／tactic `match` 的 motive 少了 Lean 的 `noImplicitLambda` 標記（證明正確，olean 比對差這一點）。
- v3.24：
  - `simp_all`（每個命題假設輪流用其他假設化簡，最後化簡目標）；simp 會進入 `p → q` 與 `∀ x, p x`（`simp_all` 是 contextual：化簡 `q` 時可以用 `p`）。
  - `split`：目標裡的 `if c then … else …`／`if h : c then … else …` 分成兩個目標（假設名稱 `h✝`，用 `rename_i` 取名）。
  - `rw [f]`、`unfold f`：非遞迴定義用 `f.eq_1`；也看得到只有 `import all` 才看得到本體的 `Init` 定義（例如 `Nat.isPowerOfTwo`）。
  - 多型範圍記法：`a...=b`、`a...<b`、`a...b`、`a<...=b`、`a<...<b`、`a<...b`、`a...*`、`a<...*`、`*...=b`、`*...<b`、`*...b`、`*...*`（`Std.Rcc` 等）。
  - `simp` 會化簡 `(Pt.mk a b).x` 這類投影；`simp [Rxc.HasSize.size]` 這類類別投影會展開 instance 的欄位。
  - `rfl : (p.1, p.2) = p`（結構的 eta）；`h.rec m`、`Eq.rec m h` 從期待型別推 motive（照 Lean 的 elabAsElim）。
  - `open A B` 的 `B` 可以是 `A` 底下的 namespace（`open String.Slice Pattern`）；`open X in cmd` 只對 `cmd` 有效。
  - 還不支援：`omega`、遞迴定義（結構與 well-founded）的 `rw [f]`／`unfold f`、`split` 的 `match` 與 `split at h`、`ext`、`dsimp`、`fun_induction`、自動 congruence（`X.congr_simp`）。
- v3.25：
  - `rw [f]`、`simp [f]`、`simp only [f]`：結構遞迴或 `match` 定義用逐分支等式定理 `f.eq_1`…`f.eq_n`（`fact.eq_2 : ∀ (n : Nat), fact n.succ = (n + 1) * fact n`）；`#check f.eq_i` 也查得到。
  - `let f (x : Nat) : Nat := x + 1`／`have h (x : Nat) : p x := …`；`intros`；`scoped instance`、`local instance`、`instance (priority := low)`；`open Classical in`。
  - `cases h with | isFalse g => … | isTrue g => …`（`h : Decidable p`）。
  - 證明失敗的定理仍以 `sorryAx` 加進環境（只報一次錯，後面用到它的定理照常 elaborate）。
  - 還不支援：`f.eq_def`、遞迴定義的 `unfold f`、分支重疊的 `match`（`| 0 => … | _ => …`）與 well-founded 遞迴的等式定理、`omega`、`split` 的 `match`、`ext`、`dsimp`、`sorry` tactic。
- 測試：`tools/ir_test.sh`（`RUOLEAN`、`LEAN_LIB` 有設才跑；`SELF=1` 再加：ruolean 上自我編譯的 C 與原生相同、
  ruolean 上把自己編成 IR `.olean` 與原生相同（不動點）、ruolean 上編幾個測試的 IR `.olean` 與原生相同）。
  `tools/import_test.sh`（v3.3；有 Lean 4.36 的 `lean` 與 `leanchecker` 才跑）：每個黃金測試編成 `.olean`，真 Lean
  `import` 後 `#eval main` 輸出必須與黃金檔相同、`leanchecker` 必須通過；`tests/import/*.use.lean` 檢查匯出函式的
  `#check`／`#eval`；`tests/import/*.cmp`（v3.4）讓同名測試由真 Lean 與 lean0 各編一次，用 `tools/olean_cmp.lean` 比對常數與編譯器快取；
  `SELF=1` 再 `import` lean0 自己的 IR `.olean` 並呼叫它的函式，也把 lean0 自己的型別與真 Lean 編出的比對。
  `tests/ffi/*.lean`（v3.5）兩個腳本都會跑：ir_test 用 cargo 建 ruolean 的 `leanffi`，import_test 用 `--ffi-glue` 與 `--load-dynlib`。
