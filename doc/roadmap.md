# lean0 / lake0 發展藍圖

本文件規劃 lean0 從目前的 v0.3.10（下一個版本為 v0.3.11）走到「支援完整 Lean 4
語法」，再以 lake0 建置 Lean 標準函式庫（`Init`、`Std`）的路線。內容包含
版本目標、主要工作、驗收標準、跨版本基礎工程、測試策略與風險。

> 北極星（Definition of Done）
>
> 1. `lean0` 能解析並 elaboration 完整的 Lean 4 語言（以某一固定 Lean 版本為基準）。
> 2. `lean0` 能用自己編譯自己，三階段自舉得到逐位元相同的不動點。
> 3. `lake0` 能從零建置一份 Lean 標準函式庫 fork，並通過其測試。
> 4. 上述結果都能在 CI 重現，且與真正的 Lean 做差異測試（differential testing）。

---

## 1. 現況（v0.3.10）

已發佈的版本：

| 版本 | 內容 |
|---|---|
| v0.1 | 784 行的最小自舉編譯器：基本宣告、表達式、`match`，型別只用來跳過 |
| v0.2 | 2,525 行；加入型別檢查、型別類、lambda/閉包、純 do、IO do、`for`/`while`/`mut`、字典傳遞，測試與負面測試成形 |
| v0.2.1 | 前端加固：嵌套註解、進位數字與底線、Unicode 識別字與運算子、更多轉義、宣告跳過、`--tokens`/`--parse` 診斷、Unicode 名稱的 C 編碼 |
| v0.2.2 | `«»` 轉義識別字、raw string `r"..."`/`r#"..."#`、C 安全的名稱編碼、多行 `let` 佈局驗證 |
| v0.3 | 表達式語法擴展：typed lambda、`@`、`if let`、`have`/`show` |
| v0.3.1 | `where` 子句、Nat 常量模式 |
| v0.3.2 | 型別標註 `let`/`let mut`、具名 `if`/`match` |
| v0.3.3 | 字串轉義 `\xHH`/`\uHHHH`、`utf8Str` 內建 |
| v0.3.4 | 字串插值 `s!"..."` |
| v0.3.5 | 多 scrutinee `match a, b with ...` |
| v0.3.6 | `for x in xs do`（List 迭代）、`--ds` 診斷 |
| v0.3.7 | prelude 基礎函式庫（List/Option） |
| v0.3.8 | prelude 擴充（String 字元級、Nat） |
| v0.3.9 | prelude List 高階函式 |
| **v0.3.10（目前）** | IO API 擴充（print/eprint/eprintln/readFile） |

v0.3.10 已具備的是一個**單檔、子集、自舉到 C** 的編譯器：

| 領域 | 現況 | 對應位置 |
|---|---|---|
| 詞法 | 手寫累加器 `lexAt`，只追蹤 do 區塊需要的欄位 | `lean0.lean:376` |
| 語法 | Pratt 優先級爬升；部分宣告、部分表達式 | `lean0.lean:506` 起 |
| 型別 | 統合 + HM 風格推導，主要用於型別錯誤偵測 | `lean0.lean:1215` |
| 型別類 | 單參數、monomorphic 實例、字典傳遞（部分） | `lean0.lean:1730` |
| do / 迴圈 | 純 do、IO do、`for`/`while`/`mut` 的降階 | `lean0.lean:1979` |
| 閉包 | lambda lifting + 捕獲環境 | `lean0.lean:1101` |
| 程式碼產生 | 全部值都是 `V = intptr_t`，字串/建構子靠啟發式區分 | `lean0.lean:2237` |
| 執行時 | 極簡 C runtime，無 RC/GC、無大數 | `lean0.lean:2411` |
| 自舉 | 真 Lean 當 stage0，三階段 `cmp` 不動點 | `bootstrap.sh` |

**主要缺口**（由下而上依賴）：

1. 沒有真正的模組系統與獨立編譯，無法處理多檔規模。
2. 沒有完整 layout、Unicode、自訂記法、巨集與 `syntax`。
3. 沒有依值型別（dependent types）、universe、metavariable 與真正的 elaboration。
4. 沒有可信 kernel，因此證明與定理無法被檢查。
5. 值表示法沒有型別標籤，無法支援大數、Float、Array、UTF-8 Char 等。
6. 沒有 `.olean` 等環境序列化格式，套件與增量建置無從做起。

---

## 2. 指導原則

1. **真 Lean 是 oracle。** 每個階段都用真正的 Lean 產生對照答案（parse tree、
   `#check`、`#eval`、錯誤訊息），lean0 的輸出必須對得上。差異測試是一級公民。
2. **分階段自舉。** 在 lean0 能完整編譯自己之前，允許真 Lean 當 stage0；
   目標是在 v1.0 讓 stage0 變成可選，而不是一開始就硬碰循環依賴。
3. **依賴順序：語法 -> elaboration -> kernel -> IR -> runtime -> stdlib。**
   上一層沒過驗收，不推進下一層，避免在錯誤基礎上疊加。
4. **每個階段都要有「唯讀模式」。** `--lex`、`--parse`、`--elab`、`--check`、
   `--eval` 可獨立執行，方便大規模語料測試與除錯。
5. **版本跟隨策略。** 固定一個 stage0 Lean 版本（目前 4.36.0），升級時以一個
   minor 版本為單位並跑完整語料；不追 nightly。
6. **可觀測與可重現。** bootstrap 與 lake0 建置都要能重現；快取要能清除重跑。

---

## 3. 版本總覽

| 版本 | 代號 | 主題 | 關鍵交付 | 粗估 |
|---|---|---|---|---|
| lean0 v0.2.1（已完成） | Frontend | 詞法/Unicode/字面量/診斷 | 新語法測試全過 | L |
| lean0 v0.2.2（已完成） | Layout | `«»`、raw string、C 安全編碼、多行 let | 新語法測試與自舉全過 | L |
| lean0 v0.3（已完成） | Syntax | typed lambda、`@`、`if let`、`have`/`show` | 新語法測試與自舉全過 | L |
| lean0 v0.3.1（已完成） | Syntax | `where` 子句、Nat 常量模式 | 新語法測試與自舉全過 | L |
| lean0 v0.3.2（已完成） | Syntax | 型別標註 `let`/`let mut`、具名 `if`/`match` | 新語法測試與自舉全過 | L |
| lean0 v0.3.3（已完成） | Syntax | 字串轉義 `\xHH`/`\uHHHH`、`utf8Str` 內建 | 新語法測試與自舉全過 | L |
| lean0 v0.3.4（已完成） | Syntax | 字串插值 `s!"..."` | 新語法測試與自舉全過 | L |
| lean0 v0.3.5（已完成） | Syntax | 多 scrutinee `match`（分組降階） | 新語法測試與自舉全過 | L |
| lean0 v0.3.6（已完成） | Syntax | `for x in xs do`（List 迭代） | 新語法測試與自舉全過 | L |
| lean0 v0.3.7（已完成） | Std-lite | prelude 函式庫（List/Option） | 新語法測試與自舉全過 | L |
| lean0 v0.3.8（已完成） | Std-lite | prelude 擴充（String/Nat） | 新語法測試與自舉全過 | L |
| lean0 v0.3.9（已完成） | Std-lite | prelude List 高階函式 | 新語法測試與自舉全過 | L |
| lean0 v0.3.10（已完成） | Runtime | IO API 擴充 | 新語法測試與自舉全過 | L |
| lean0 **v0.3.11**（下一版） | Layout | 完整 offside、模組骨架、oracle、告示/記法覆蓋 | `--parse` 吃多數 `Init` | XL |
| lean0 v0.4 | Elab | 依值型別、metavariable、kernel、instance | `Init` 非 tactic 部分可 elaborate | XL |
| lean0 v0.5 | Runtime | 新 IR、C backend、RC、大數、UTF-8 | `#eval` 語料與真 Lean 一致 | XL |
| lean0 v0.6 | Tactic | `by`、simp/rw、終止檢查、deriving | core 定理可被檢查 | XL |
| lean0 v1.0 | Selfhost | 全自舉、建置並通過 `Init` | 三階段不動點、Init smoke 全過 | L |
| lake0 v0.1 | Build | lakefile、目標模型、建置圖、快取 | `lake0 new/build/run` | M |
| lake0 v0.2 | Deps | git/path 依賴、manifest、增量編譯 | 多套件專案正確重建 | L |
| lake0 v0.3 | Packages | olean0、分開編譯、facet、pack/unpack | 套件可發佈與重用 | L |
| lake0 v1.0 | Stdlib | 端到端建置 `Init`/`Std` | CI 從零建置成功 | L |

時程僅供相對參考：S < 2 週、M 2–4 週、L 1–2 個月、XL 2–4 個月（單一全職開發者，
高度不確定）。lean0 與 lake0 可部分並行：lake0 v0.1/v0.2 不依賴 lean0 的
elaborator，可以先動工。

版本編號：lean0 v1.0 已發佈（穩定發佈、版本凍結）。後續工程強化
（模組系統、診斷、大數、記憶體、lake0 v0.2 等）規劃於
**`doc/roadmap1.x.md`**（v1.1–v1.9，已完成）；研究級工程（依值型別 elaborator、
新 runtime、tactic、完整 `Init`）規劃於 **`doc/roadmap2.x.md`**（v2.0+）。

### 通往 v1.0 的修正計畫（2026-12 修訂）

原 v0.4–v0.6（依值型別 elaborator、新 runtime、tactic）為研究級工程，改列為
**v2.0+ 長期目標**。v1.0 重新定義為「**穩定自舉發佈**」：完整測試、文件、
工具鏈與 CI，單檔編譯器定型。修訂後的版本路徑：

| 版本 | 主題 | 關鍵交付 |
|---|---|---|
| v0.3.11（已完成） | CLI | `--help`、`--stats`、`-o <file>` |
| v0.4.0（已完成） | 效能與工具 | `tools/bench.sh`、基準數據入 README |
| v0.5.0（已完成） | lake0 v0.1 | `tools/lake0`：new/build/run/clean，讀 `lakefile.toml` |
| v0.6.0（已完成） | CI | `tools/ci.sh` + GitHub Actions workflow |
| v0.7.0（已完成） | 文件與範例 | `doc/lang.md`、`examples/{fizzbuzz,bst,fib}.lean` |
| v0.8.0（已完成） | 語法加強 | 巢狀 pattern 落地（P AST + compileP） |
| v0.9.0（已完成） | RC | 健壮性修復、負面測試 14 項、死碼清理 |
| **v1.0（已發佈）** | 穩定發佈 | 三階段不動點、全部測試與 CI 綠燈、版本凍結 |lake0 獨立編號，從 v0.1 起算，可與 lean0 並行開發。

---

## 4. lean0 版本細節

### v0.2.1 — 前端加固（已完成）

**實際交付**：

- 巢狀 `/- -/` 註解；`0x`/`0b`/`0o` 與 `_` 分隔的數字；`\r`、`\0` 轉義。
- UTF-8 Unicode 識別字；`≤ ≥ ≠ ∧ ∨ ¬ λ ⇒` 映射到 ASCII。
- Unicode 識別字在 C 端的 `_xHH` 編碼（含變數、參數、函式名）。
- `import`/`theorem`/`abbrev`/`variable`/`attribute`/`noncomputable` 等
  宣告的 parse-only 跳過。
- 宿主診斷：`--version`、`--tokens`、`--parse`。
- 新測試：`tests/lexer_features.lean`、`tests/unicode.lean`；自舉不動點維持。

**尚未完成（移到 v0.2.2）**：真正的 offside/layout、模組拆分、`«»`、
raw string、字串插值、科學記號、Oracle harness。

### v0.2.2 — 字面量收尾與 C 安全編碼（已完成）

**實際交付**：

- `«...»` 轉義識別字（可含空白與符號）。
- raw string `r"..."` 與 `r#"..."#`。
- `mangle` 改為 C 安全：非 `[A-Za-z0-9_]` 的位元組編成 `_xHH`，修正跨字元切片。
- 驗證多行 `let` 佈局（無需 `;`）與 `do`/`match` 續行。
- 新測試：`tests/raw_strings.lean`（53）、`tests/layout_let.lean`（9）。

**尚未完成（移到 v0.3.3+）**：模組拆分、完整 offside、字串插值、`\xHH`/
`\uHHHH`、科學記號、Oracle harness。

### v0.3 — 表達式語法擴展（第一階段完成）

**實際交付**：

- typed lambda binder：`fun (x : Nat) (y : Nat) => ...`。
- `@f` 顯式應用（目前無隱式參數，等價於 `f`）。
- `if let pat := e then a else b`（降階為 `match`）。
- `have x : T := v; body`、匿名 `have : T := v; body`（綁定 `this`）、
  `show T from e`。
- 新測試：`tests/syntax_v3.lean`（52）；自舉不動點維持。

**尚未完成（移到 v0.3.3+）**：完整 offside layout、模組拆分、字串插值、
`\xHH`/`\uHHHH`、科學記號、自訂記法、巨集、Oracle harness。

### v0.3.1 — 局部定義與常量模式（已完成）

**實際交付**：

- `where` 子句：主定義後的局部定義展開成頂層定義，可與主定義互相引用。
- Nat 常量模式：`match n with | 0 => ... | 1 => ... | _ => ...` 降階為 `==`
  的 if 鏈；`| k => ...` 綁定 `k`。
- 新測試：`tests/where.lean`（8）、`tests/nat_patterns.lean`（68）；
  自舉不動點維持。

**尚未完成（移到 v0.3.3）**：完整 offside layout、模組拆分、字串插值、
`\xHH`/`\uHHHH`、科學記號、自訂記法、巨集、Oracle harness。

### v0.3.2 — 型別標註與具名條件（已完成）

**實際交付**：

- `let x : T := v`、`do` 內 `let mut x : T := v`。
- 具名條件 `if h : c then a else b` 與具名 `match h : e with ...`。
- 新測試：`tests/typed_let.lean`（27）、`tests/io_typed_mut.lean`；
  自舉不動點維持。

**尚未完成（移到 v0.3.3）**：完整 offside layout、模組拆分、字串插值、
`\xHH`/`\uHHHH`、科學記號、自訂記法、巨集、Oracle harness。

### v0.3.3 — 字串轉義（已完成）

**實際交付**：

- `\\xHH`（2 位 hex）與 `\\uHHHH`（4 位 hex）轉義，依 Unicode 碼點編成 UTF-8，
  與真 Lean 語義一致。
- 新內建 `utf8Str : Nat → String`（宿主：`String.singleton (Char.ofNat n)`；
  C：`rt_utf8Str`）。
- 新測試：`tests/escapes.lean`（11）；自舉不動點維持。

**尚未完成（移到 v0.3.4）**：完整 offside layout、模組拆分、字串插值、
`\u{...}` 變長轉義、科學記號、自訂記法、巨集、Oracle harness。

### v0.3.4 — 字串插值（已完成）

**實際交付**：

- `s!"..."` 插值：`{expr}` 經 `toString`（目前僅 Nat）轉字串後以 `++` 串接；
  `\{` 表示字面 `{`。
- 詞法階段以 `interpEnd`/`interpScan` 整段掃出（`\\"` 不會提前結束 token）。
- 限制：插值運算式內不可含未轉義的 `"`、`{`、`}`；僅支援 Nat。
- 新測試：`tests/interp.lean`（1）、`tests/io_interp.lean`；自舉不動點維持。

**尚未完成（移到 v0.3.5）**：完整 offside layout、模組拆分、多 scrutinee
`match`、科學記號、自訂記法、巨集、Oracle harness。

### v0.3.5 — 多 scrutinee match（已完成）

**實際交付**：

- `match a, b with | p1, p2 => ...`：以 `Pat`/`MRow`/`MGL` 列表示一列多
  pattern，依第一個 pattern 分組後降階成巢狀 match。
- 同組 binder 名不同時以 `zipRename` 位置改名統一（`| x, 0 => x | y, 1 => y`
  正確運作）。
- 常量/通配組生成 `==` if 鏈（`litLevel`），構造子組生成 switch（`alOf`）。
- 限制：pattern 不可巢狀；改名不處理 let/lambda 遮蔽。
- 新測試：`tests/match_multi.lean`（127）；自舉不動點維持。

**尚未完成（移到 v0.3.6）**：完整 offside layout、模組拆分、巢狀 pattern、
自訂記法、巨集、Oracle harness。

### v0.3.6 — List 迭代（已完成）

**實際交付**：

- `for x in xs do ...`：新增 `St.sforl`，降階為遞迴輔助函式（沿用 range for
  的 carried-var/loop-struct 機制），對串列 match 遞迴。
- 修正 `for x in [a, b] do` 被誤判為 range 的 bug：以 `[` 內深度 0 是否有
  `:` 判別（`colonInBracket`）。
- 診斷新增 `--ds`：印出降階後的宣告列表。
- 新測試：`tests/for_list.lean`（10）、`tests/io_for_list.lean`；自舉不動點
  維持。

**尚未完成（移到 v0.3.7）**：完整 offside layout、模組拆分、巢狀 pattern、
自訂記法、巨集、Oracle harness。

### v0.3.7 — prelude 基礎函式庫（已完成）

**實際交付**：

- prelude 以子集本身實作（自舉涵蓋）：`List.length`、`List.append`、
  `List.map`、`List.foldl`、`List.reverse`、`Option.map`、`Option.isSome`、
  `Option.isNone`、`Option.getD`。
- 驗證泛型（`a`/`b`）與 lambda 參數在 prelude 與使用者程式皆可用。
- 新測試：`tests/prelude_list.lean`（63）、`tests/prelude_option.lean`（61）；
  自舉不動點維持。

**尚未完成（移到 v0.3.8）**：完整 offside layout、模組拆分、巢狀 pattern、
自訂記法、巨集、Oracle harness、更多 prelude（String/Nat/RBMap）。

### v0.3.8 — prelude 擴充：String 與 Nat（已完成）

**實際交付**：

- `String.length`（字元數）、`String.drop`/`String.take`（字元級，`utf8Seek`/
  `utf8Count` 處理 UTF-8 邊界）、`String.push`、`String.startsWith`。
- `Nat.min`、`Nat.max`、`Nat.pow`、`Nat.gcd`。
- 新測試：`tests/prelude_string.lean`（511）、`tests/prelude_nat.lean`（31）；
  自舉不動點維持。

**尚未完成（移到 v0.3.9）**：完整 offside layout、模組拆分、巢狀 pattern、
自訂記法、巨集、Oracle harness。

### v0.3.9 — prelude List 高階函式（已完成）

**實際交付**：

- `List.filter`、`List.take`、`List.drop`、`List.foldr`、`List.all`、
  `List.any`（all/any 與真 Lean 一致為 list 在前）、`List.isEmpty`、
  `List.headD`、`List.sum`。
- 新測試：`tests/prelude_list2.lean`（2047）；自舉不動點維持。

**尚未完成（移到 v0.3.10）**：完整 offside layout、模組拆分、巢狀 pattern、
自訂記法、巨集、Oracle harness。

### v0.3.10 — IO API 擴充（已完成）

**實際交付**：

- `IO.print`（無換行）、`IO.eprint`、`IO.eprintln`（stderr）、
  `IO.FS.readFile`（讀整檔為字串；`rt_readfileV` 包裝）。
- 修正 `rt_print` 簽名為回傳 `V`（do 區塊需要值語義）。
- 新測試：`tests/io_print.lean`、`tests/io_read.lean`（讀
  `tests/data_io.txt`）；自舉不動點維持。

**尚未完成（移到 v0.3.11）**：完整 offside layout、模組拆分、巢狀 pattern、
自訂記法、巨集、Oracle harness。

### v0.3.11 — CLI 改良（已完成）

**實際交付**：

- `--help`（完整用法，無參數時也印出）、`--stats`（token/decl 計數至
  stderr）、`-o <file>`（C 輸出寫檔）。
- 修訂通往 v1.0 的計畫（見上「通往 v1.0 的修正計畫」）。

### v0.4.0 — 效能與工具（已完成）

**實際交付**：

- `tools/bench.sh`：量測原生 stage2 與解釋執行兩條路徑（fib/lean0 自身/
  bootstrap），重複 N 次取最佳。
- 基準數據更新入 README：stage2 編譯 fib 約 6ms、lean0 自身約 0.5s；
  解釋執行 fib 約 1.9s、lean0 自身約 13s；bootstrap 約 30s。

### v0.5.0 — lake0 v0.1（已完成）

**實際交付**：

- `tools/lake0`：`new`（scaffold lakefile.toml + src/Main.lean）、`build`
  （讀 `lakefile.toml` 的 name/src/main，以 `build/stage2` 編譯主檔、
  `cc -O2` 鏈結）、`run`、`clean`。
- 編譯器位置以 `LEAN0_HOME` 或腳本位置推算。
- 範例專案 `examples/demo`；README 新增 lake0 使用說明。

### v0.6.0 — CI（已完成）

**實際交付**：

- `tools/ci.sh`：本地 CI（FULL=1 自舉 + lake0 範例 + bench 冒煙），
  `--fast` 用黃金檔模式。
- `.github/workflows/ci.yml`：push/PR 觸發，安裝 Lean 4.36.0 後執行
  `tools/ci.sh`。

### v0.7.0 — 文件與範例（已完成）

**實際交付**：

- `doc/lang.md`：子集語言參考（詞法/宣告/運算式/prelude/限制）。
- `examples/fizzbuzz.lean`、`examples/bst.lean`（修正為 lambda 包裝頂層
  函式——子集不支援直接把頂層函式當值）、`examples/fib.lean`。

### v0.8.0 — 巢狀 pattern（已完成）

**實際交付**：

- 新 pattern AST `P`（pwild/pvar/plit/pctor，與 `PL2` 互遞迴）與 pattern
  編譯器 `compileP`：逐層依首 pattern 分組（`groupN`），構造子組以欄位
  `_f<i>` 為新 scrutinee 遞迴編譯；常量/通配組走 if 鏈；binder 衝突以
  `zipRenameNR` 改名。
- 解析器 `parsePatN`：`_`、變數、字面量、構造子含參數、`[a, b]`、
  `x :: xs`；`if let` 同步支援巢狀。
- 修正 `parseCtorArgsN` 對預填 args 誤用 `revPL2` 造成參數反轉的 bug。
- 新測試：`tests/nested_patterns.lean`（300）；自舉不動點維持。

### v0.9.0 — RC：健壮性與清理（已完成）

**實際交付**：

- 修復三個静默錯誤路徑：重複參數（產生壞 C）、空 `match`、pattern 數量
  與 scrutinee 數不符——皆改為拒絕。
- 解析錯誤提升為程式級前導 `#error`（`hasErrD`），負面測試可穩定偵測。
- 死碼清理：舊扁平 pattern 機制移除（過程中修回被誤刪的 `parseMatch`
  與 mutual `end`，以自舉與全測試驗證）。
- 負面測試補齐至 14 項（新增 `ctor_partial`、`dup_param`、`empty_match`、
  `pat_arity`）；自舉不動點維持。

### v1.0 — 穩定發佈（已完成）

**實際交付**：

- `FULL=1` 自舉、`tools/ci.sh`（完整與 --fast）、lake0 範例、bench 冒煙
  全部綠燈。
- README 新增 v1.0 定版說明（語法/函式庫/工具鏈/品質總覽）。
- 版本凍結；v2.0+ 為研究級長期目標。

### v0.3.11 — 完整語法：宣告、記法、巨集

**目標**：語法面「完整 Lean 4」，parse 全部標準庫，並把語法糖降階到核心 AST。

工作項目：

- 全部宣告形式：`def`/`theorem`/`lemma`/`abbrev`/`opaque`/`example`/`axiom`/
  `constant`/`instance`/`class`/`class abbrev`/`inductive`/`structure`/
  `deriving`/`mutual`/`unsafe`/`partial`/`noncomputable`/`attribute`。
- 全部 binder：顯式、隱式 `{α}`、instance `[C α]`、strict implicit `⦃⦄`、
  具名引數、`@`、auto-bound implicit、`variable` 與 `section` 變數。
- 結構語法：`{ x := e }`、`{ s with x := e }`、`⟨...⟩`、欄位記法 `.`、
  projection、anonymous constructor。
- `match` equation compiler：多參數、巢狀/或模式、`| pat =>`、`fun | pat =>`、
  `where`、`let rec`、`let ... in`、`if let`。
- 完整 `do`：`try/catch/finally`、`for`/`while`/`break`/`continue`、`let mut`、
  `←`、`if let`，降階到核心 AST。
- 記法系統：`infixl`/`infixr`/`prefix`/`postfix`、`notation`、scoped/local
  notation、macro `macro_rules`/`syntax`（先做 syntax->parser、macro->AST 展開；
  `elab` 與 tactic 留到 v0.6）。
- 字串插值與 do/match 的降階管線，輸出與真 Lean 等價的核心 AST。
- 依賴求值與名稱解析：hoisting、`where`、`mutual`、前置宣告。

驗收：

- `Init` 與 `Std` 全檔 100% 可 parse。
- 在支援的巨集範圍內，展開後 AST 與真 Lean oracle 一致。
- 既有測試與新增語法測試全過；`unit/neg` 擴充涵蓋語法層錯誤。

### v0.4 — Elaboration 與核心型別理論

**目標**：從「型別只用來跳過」進到真正依值型別的 elaboration 與可信 kernel。

工作項目：

- **Kernel**：`Sort`/`Const`/`App`/`Lam`/`Forall`/`Let`/`Lit`/`Proj`/`MData`；
  universe（`0`、`succ`、`max`、`imax`、universe 參數）；inductive families 與
  自動產生的 recursor；proof irrelevance；`Prop` 與 `Type` 區分。
- **Environment**：宣告順序、依賴檢查、import 合併、名稱解析。
- **Metavariable 與統合**：pattern unification、occurs check、延後解、
  higher-order（Miller）片段、型別即值（defeq）與 reduction。
- **Elaboration**：隱式引數插入、coercion、instance 合成（class hierarchy、
  優先級、`outParam`、default instance）、section variable、auto-bound implicit。
- 分離「elaborated AST」與「trusted kernel 表達式」；kernel 只信任少數建構子。
- 基本指令：`#check`、`#print`、`#reduce`、`#eval`（先支援純函數）。
- 錯誤訊息：位置、期望/實際型別、候選 instance。

驗收：

- `Init` 中所有非 tactic 宣告可 elaborate；`#check` 結果與真 Lean 一致（語料比對）。
- 擴充 `unit/neg`：universe 違規、依值型別錯誤、instance 找不到等皆被拒絕。
- kernel 的型別檢查可獨立執行（`--check`），且不依賴 C 端。

### v0.5 — IR、執行時與 C backend

**目標**：讓 lean0 產生的程式在語意與資料表示上接近真 Lean。

工作項目：

- **Typed IR 與降階**：核心 AST -> 中介 IR -> closure conversion / lambda
  lifting；建構子佈局、direct call、tail call。
- **值表示**：small int/指標 tagging；必要時 boxed/unboxed 特化。
- **Runtime**：
  - `Nat`/`Int` 大數（自製或捆綁 GMP/libtommath，需決定授權與靜態連結）。
  - `UInt8/16/32/64`、`USize`、`Float`（IEEE 754）。
  - `String`（UTF-8、codepoint 走訪）、`Char`（Unicode scalar）。
  - `Array`、`ByteArray`、`Option`/`List` 等常用結構的最佳化表示。
  - Reference counting，或先保守 RC 再加 cycle 處理；明確的記憶體模型文件。
  - `IO`、`ST`；`Task`/threads 留待後續。
- `@[extern]`、`@[implementedBy]`、C FFI 與 ABI 文件。
- `olean0`：環境/宣告的序列化格式（供 lake0 與增量編譯使用）。
- 可選：直譯器（方便 `#eval` 與除錯）。

驗收：

- `#eval` 語料（大數、UTF-8、陣列、字串操作）輸出與真 Lean 逐位元一致。
- 以 ASan/UBSan 建置 runtime，`Init` smoke 無記憶體錯誤。
- 效能預算：runtime 在常見 benchmark 上不超過真 Lean 的 3–10 倍；
  編譯時間不超過真 Lean 的 5 倍（`Init` 規模）。
- 所有舊測試與自舉仍通過。

### v0.6 — 巨集、tactic 與終止檢查

**目標**：把 `by`、常用 tactic、`deriving` 與終止檢查補齊，讓核心定理可被檢查。

工作項目：

- Tactic framework：`by` 區塊、syntax quotation、`macro_rules`、`elab`、
  `termElab`、`TacticM` 的精簡版。
- 常用 tactic：`intro`、`apply`、`exact`、`rfl`、`simp`（基礎 simp set）、
  `rw`、`induction`、`cases`、`constructor`、`decide`、`native_decide`（trusted）。
- `deriving` handler 以巨集實作（`BEq`、`Repr`、`Inhabited`、`Hashable`、
  `DecidableEq` 等）。
- 終止檢查：結構遞迴 + well-founded recursion、`termination_by`、
  `decreasing_by`。
- `mutual`/`where` 的 elaboration 與遞迴群處理。

驗收：

- `Init` 全數可 elaborate；一組 Lean core 定理（含歸納與 rewrite）通過 kernel。
- 對已知錯誤證明能給出可理解的錯誤（不崩潰、不誤判）。
- 差異測試：與真 Lean 的接受/拒絕結果一致（在支援的 tactic 範圍內）。

### v1.0 — 自舉完成與 Init 建置

**目標**：lean0 用自己的前端/elaborator 編譯自己，並通過標準庫子集。

工作項目：

- lean0 全原始碼（多模組）可由 lean0 自行編譯，移除對真 Lean stage0 的硬依賴
  （保留為選用 oracle）。
- 三階段自舉與不動點驗證；可重現建置腳本。
- 以 lean0 建置 `Init` 並執行其測試；修正語意落差。
- 發佈文件、版本標記、CI。

驗收：

- `./bootstrap.sh` 在不安裝真 Lean 的環境（或 `STAGE0=lean0`）可完成自舉。
- stage1/2/3 的 C 輸出逐位元相同。
- `Init` smoke tests 全過；`#eval` 與真 Lean 輸出一致。
- 提供 `KNOWN_LIMITATIONS.md`，明確列出尚未支援的語意。

---

## 5. lake0 版本細節

lake0 是 Lean 原生建置工具，目標是能建置標準庫與一般套件，並盡量與真 `lake`
的 CLI/行為相容。

### lake0 v0.1 — 建置工具骨架

- CLI：`lake0 new`、`build`、`run`、`clean`、`env`、`--jobs`、`--verbose`。
- `lakefile.toml`（優先）與 `lakefile.lean` DSL 的解析（先支援常用子集）。
- 目標模型：`lean_lib`、`lean_exe`、`@[default_target]`。
- 建置圖：模組依賴、topological 排序、平行建置、內容雜湊快取。
- toolchain 選擇：`lean-toolchain` 解析與固定版本。
- 與 lean0 driver 的介面：`lean0 --compile`、`--emit-c`、`--olean`。

驗收：

- `lake0 new hello && lake0 build && lake0 run` 全綠。
- 單一 lib + exe 專案；修改一個模組只重建受影響者。
- 快取清除後可完整重建；平行與序列結果一致。

### lake0 v0.2 — 依賴與增量

- `path`、`git` 依賴（含 branch/tag/rev）；`lake-manifest.json` 鎖定。
- `lake0 update`、`lake0 build --no-cache`、facet 建置。
- 獨立編譯：模組 -> `olean0`，跨套件 import。
- `precompileModules`、`-o`、自訂 build script、hooks、`lake0 test`、
  `lake0 check-build`。

驗收：

- 範例專案含兩個 path 依賴 + 一個 git 依賴，版本鎖定可重現。
- 增量正確性：任意修改後重建結果與 clean build 相同（CI 隨機化測試）。

### lake0 v0.3 — 套件與發佈

- `olean0` 格式穩定化與版本檢查（拒絕不相容的環境）。
- `lake0 pack`/`unpack`、套件快取、離線建置。
- build facets、`lake0 env` 匯出環境變數給編輯器/工具。
- 與真 `lake` 的 CLI 對照表與相容性測試套件。

驗收：

- 可發佈一個含 lib/exe、依賴與 script 的套件，並在乾淨機器離線重建。
- 真 `lake` 的範例專案（選定集合）可在 lake0 上建置。

### lake0 v1.0 — 端到端建置標準庫

- 建置 Lean 標準庫 fork（`Init` 與 `Std` 的選定版本），包含 `--release` 與
  測試目標。
- 可重現建置、CI、建置時間與快取統計。
- 版本升級流程（對齊 lean0 支援的 Lean 版本）。

驗收：

- CI 從零 clone + `lake0 build` 成功建置 `Init`/`Std` 並執行其測試。
- 冷啟動與增量建置時間有基準與回歸監控。
- 與真 `lake` 建置同一份原始碼的成品在行為上等價（測試通過率一致）。

---

## 6. 建議的專案結構（自 v0.2.1 起）

單一 `lean0.lean`（2500+ 行）無法承載完整編譯器，需拆分。過渡期仍以真 Lean
建置，直到 lean0 能處理多模組（v0.3/v1.0）。

```
src/
  Lean0/
    Basic/            -- 工具、字串、集合、錯誤
    Syntax/
      Token.lean
      Lexer.lean      -- Unicode、layout
      Parser.lean     -- 表達式/宣告
      Notation.lean   -- infixl/r、notation
      Macro.lean      -- syntax / macro_rules
    Elab/
      Meta.lean       -- metavariable、統合
      Elab.lean       -- elaboration
      Instance.lean   -- 型別類合成
      Coercion.lean
    Kernel/
      Expr.lean
      Env.lean
      TypeCheck.lean  -- trusted kernel
      Reduce.lean
    IR/
      Core.lean
      Lower.lean
      Closure.lean
    Backend/
      C.lean
      Runtime/        -- C runtime 原始碼
    CLI/
      Main.lean
lake0/
  ...                 -- lake0 原始碼（可先用真 Lean 建置）
stdlib/               -- 標準庫 fork（git submodule 或 vendor）
tests/                -- 分層：syntax/、elab/、eval/、neg/、oracle/
doc/
```

入口 `lean0.lean` 最終只是一個薄殼，負責呼叫 `Lean0.CLI.Main`。

---

## 7. 測試與驗證策略

1. **差異測試（首要）**
   - Oracle harness 以真 Lean 產生：正規化 AST、`#check` 型別、`#eval` 輸出、
     錯誤類別。
   - CI 分三層：`Init`（必過）、`Std`（必過）、Mathlib parse-only（延伸）。
2. **分階段語料**
   - `tests/syntax/`：parse 成功與 AST 比對。
   - `tests/elab/`：`#check` 與型別錯誤比對。
   - `tests/eval/`：程式輸出逐位元比對（含 IO、大數、UTF-8）。
   - `tests/neg/`：必須被拒絕的程式，分成語法/型別/kernel 三類。
3. **性質測試與 fuzz**
   - 詞法/parser 隨機輸入不 crash。
   - 語意 fuzz：隨機小程式，lean0 與真 Lean 的 `#eval` 一致。
4. **自舉測試**
   - 每個版本都維持三階段 `cmp` 不動點；v1.0 移除真 Lean stage0。
5. **建置可重現性**
   - 固定 toolchain、清除快取重跑、雜湊比對。
6. **效能回歸**
   - 建立 benchmark（編譯時間、執行時間、記憶體），每版記錄並設門檻。

**「支援完整 Lean 語法」的量化門檻**：

| 階段 | 指標 | 門檻 |
|---|---|---|
| v0.2.2 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.1 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.2 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.3 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.4 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.5 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.6 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.7 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.8 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.9 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.10 | `tests/` 與自舉不動點 | 全過（已完成） |
| v0.3.11 | `Init`/`Std` parse 成功率 | 100% / ≥99% |
| v0.3.12 | `Init`/`Std` parse 成功率 | 100% / 100% |
| v0.4 | `Init` 非 tactic elaboration | ≥95%（v0.6 達 100%） |
| v0.6 | `Init` elaboration 與定理檢查 | 100% |
| v1.0 | 自舉與 `Init` 測試 | 全過 |

---

## 8. 風險與對策

| 風險 | 影響 | 對策 |
|---|---|---|
| 範圍爆炸（Lean 本體龐大） | 進度失控 | 嚴格的階段驗收；先 `Init` 再 `Std`；Mathlib 僅 parse-only |
| 自舉循環依賴 | 卡住 | 允許真 Lean 長期當 stage0；v1.0 才要求移除 |
| Kernel 正確性 | 證明不可信 | kernel 保持極小、可獨立測試；與真 Lean 交叉檢查 |
| Tactic/`simp` 行為差異 | 差異測試失敗 | 差異測試涵蓋 tactic 範圍；必要時標記 `known-divergence` |
| Unicode/記法/巨集 hygiene | 解析錯誤 | 大量語料 + fuzz；巨集展開與 oracle 比對 |
| 記憶體管理（RC/GC） | 洩漏或崩潰 | 先保守 RC，ASan/UBSan；必要時加 cycle collector |
| `olean0` 格式不穩 | 增量/套件失效 | 版本化格式 + 環境雜湊；不相容即重建 |
| 標準庫版本漂移 | 無法對齊 | 固定 Lean 版本；stdlib 以 submodule 鎖定 |
| 效能不佳 | 實用性低 | 每版 benchmark；先求正確再求最佳化 |

---

## 9. 待決策事項（需要專案擁有者拍板）

1. **可信度**：kernel 是否要求「獨立可信」而不依賴真 Lean？若是，需要更嚴格
   的 kernel 測試與審查流程。
2. **後端**：只做 C，或同時規劃 LLVM/WASM？C 較易自舉，LLVM 效能較好。
3. **標準庫來源**：fork 上游 `Init`/`Std` 當 submodule，或自行重寫相容子集？
4. **目標 Lean 版本**：固定 4.36.0，或升級到某個較新的 LTS？升級會帶動語料更新。
5. **`simp`/tactic 覆蓋範圍**：v1.0 只要求「能檢查 core 定理」，或要對齊常用
   tactic 行為？後者工作量顯著增加。
6. **大數實作**：自製或捆綁 GMP/libtommath（授權、靜態連結、跨平台）。
7. **lake0 與真 lake 的相容層級**：CLI 相容、lakefile 相容，或僅行為等價？

---

## 10. 非目標（本藍圖範圍外）

- Mathlib 全量編譯（僅以 parse-only 語料驗證語法）。
- IDE/LSP、語言伺服器與編輯器整合。
- 多執行緒 runtime、`Task` 的完整語意（可留待 v1.0 之後）。
- 跨平台 Windows 原生支援（先以 macOS/Linux 為主）。
- 與真 Lean 的位元級 ABI 相容（只要求行為等價與 C ABI 文件）。
- 效能超越真 Lean（先以可接受倍率為目標）。
