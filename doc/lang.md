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
  處理轉義）。插值：`s!"...{expr}..."`（`{expr}` 經 `toString`，目前僅
  Nat；`\{` 表示字面 `{`）。
- Unicode 運算子映射：`≤ ≥ ≠ ∧ ∨ ¬ λ ⇒` → `<= >= != && || ! fun =>`。

## 2. 宣告

- 歸納型別：`inductive T where | C1 | C2 (x : A) (y : B) ...`（可帶型別參數
  `(a : Type)`；`deriving Inhabited`）。
- 結構：`structure S where f : A ...`（欄位存取 `x.f`；建構 `S.mk a b`）。
- 函式：`def f (a b : A) (c : B) : R := e`、`partial def`、`mutual ... end`。
- `where` 子句：主定義後的局部定義展開為頂層定義。
- 型別類：`class C (a : Type) where ...`、`instance ...`（字典傳遞）。
- 命名空間：`namespace Foo ... end Foo` 有名稱解析語義（宣告前綴、
  unqualified 引用優先本命名空間與 `open` 集合）；`section`/`end` 跳過。
- 跳過（parse-only）：`import`、
  `theorem`、`lemma`、`example`、`abbrev`、`axiom`、`variable`、`universe`、
  `set_option`、`attribute`、`@[...]`、`#eval` 等、`private`/`protected`、
  `noncomputable`、`unsafe`。
- 入口：`def main : Nat`（印出值）或 `def main : IO Unit`（執行效果）；
  或 `compile : String → String`（讀檔、編譯、印結果，供自舉使用）。

## 3. 運算式

- 字面量：Nat、字串、字元、`true`/`false`（視為 1/0）。
- 運算子（優先級低→高）：`||`、`&&`、`== != < > <= >=`、`++ + -`、`* / %`；
  前綴 `!`；`-` 與 `/` 飽和（`0 - 1 = 0`、`1 / 0 = 0`）；除零回 0。`==`/`!=` 對字串用
  位元組比較。
- 控制流：`if c then a else b`、`if h : c then ...`（具名）、
  `if let pat := e then a else b`、`match e with | pat => ... | _ => ...`、
  具名 `match h : e with ...`、多 scrutinee `match a, b with | p, q => ...`、
  Nat 常量模式 `| 0 => ...`。
- 模式（可巢狀）：`_`、變數、Nat 字面量、構造子（`some x`、`T.C (D x) y`）、
  串列（`[]`、`[a, b]`、`x :: y :: rest`）。
- 繫結：`let x := v`、`let x : T := v`、`let rec` 不支援；`have x : T := v`、
  匿名 `have : T := v`（綁定 `this`）；`show T from e`；`@f` 顯式應用。
- lambda：`fun x y => e`、`fun (x : T) (y : U) => e`；閉包捕獲所有可見局部
  變數；不做部分應用（呼叫參數數須吻合；全域函式多給參數會對回傳閉包
  續呼叫）。
- do：`do s1; s2 ...`；`let x ← e`（bind）、`let x := e`、
  `let mut x : T := v`（可變）、`x := e`、`for i in [a:b] do ...`（範圍）、
  `for x in xs do ...`（List）、`while c do ...`、`return e`、
  `Id.run do ...`（純 do）。
- 限制：函式呼叫參數須為原子運算式（複雜運算式加括號）；跨行參數建議
  加括號（無完整 offside layout）；插值內不可含未轉義的 `"`/`{`/`}`。

## 4. prelude 函式庫

- 內建（C runtime）：`natEq strEq strLen strByte strSub natToStr byteStr
  utf8Str`。`strLen` 為位元組數。
- List：`length append map foldl foldr filter take drop all any isEmpty
  headD sum reverse`（`all`/`any` 為 list 在前）。
- Option：`map isSome isNone getD`。
- String：`length`（字元數）、`drop`/`take`（字元級）、`push`、
  `startsWith`。
- Nat：`min max pow gcd`。
- Char：`Char.toNat`/`Char.ofNat`（恆等）。
- IO：`IO.println IO.print IO.eprint IO.eprintln IO.FS.readFile`。

## 5. 差異與子集限制（相對完整 Lean 4）

- 單檔編譯：無 import/多模組連結；`namespace` 只跳過不做名稱解析。
- 型別為簡單單態推斷：無依值型別、無宇宙、無證明。
- 通用泛型以型別變數（`a`/`b`）與單參數型別類（`#C` 字典）支援。
- `String.length` 與真 Lean 一致為字元數；`strLen` 為位元組數。
- 部分應用不支援（見 `unit/neg/partial_app.lean`）。
