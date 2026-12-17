# lean0 v3.x 以後：長期計畫（走向 Lean 自舉與 Mathlib）

> 寫於 v2.3（2026-12-14）。使用者的長期目標：一版一版做，直到 lean0
> 能跑完整的 Lean 系統自舉、能跑 Mathlib，速度和 Lean 接近或更快；
> 最好能輸出 `.olean`，再用 [ruolean](https://github.com/ccc-lean/ruolean)
> 執行 Lean 自舉與 Mathlib 的 olean。本文件把這個目標拆成可驗收的版本。
> 計畫會隨實作修正，修正記錄在文末。

## 0. 誠實的規模估計

- 真 Lean 4 的編譯器＋elaborator＋kernel 約 30 萬行 Lean 與 C++；
  `Init`/`Std`/`Lean` 依賴完整依值型別、巨集、型別類合成、tactic。
  Mathlib 約 200 萬行，幾乎每個檔都用 tactic 與 `simp`。
- lean0 目前是約 6k 行、HM 型別推斷、輸出 C 的子集編譯器。兩者差距
  不是「再補幾個語法」，而是要重做前端的核心：依值型別的 `Expr`、
  統一化（unification）、型別類合成、巨集展開、tactic 框架。
- 因此 v3.x 的策略是**借力**：ruolean 已能讀寫真 Lean 的 `.olean`、
  JIT 執行其中的 IR，並能用 JIT 執行真 Lean 的前端。lean0 先做到
  「產出 ruolean 與真 Lean 能吃的 `.olean`」，再逐步把前端換成自己的。

## 1. 兩條路線與選擇

| 路線 | 做法 | 優點 | 缺點 |
|---|---|---|---|
| A. 自建前端 | lean0 自己實作 Lean 4 elaborator／kernel，產出 olean | 完全自主；速度可自行最佳化 | 工作量極大（數年級） |
| B. 混合 | lean0 先產出相容 olean（IR＋kernel `Expr`），能 `import` 真 Lean 的 olean；前端逐步取代 | 每一步都能和真生態互通、可驗收 | 必須逐位元對齊 Lean 的資料格式 |

採用 **B**：每一版都有「真 Lean 或 ruolean 能讀」的可驗收產出。

## 2. 版本總覽

| 版本 | 主題 | 關鍵交付 | 驗收 |
|---|---|---|---|
| v3.0 ✅ | olean 寫出器 | 以 Lean 4.36 compacted region 格式寫出 `.olean`（檔頭、物件圖、`Name`、`ModuleData`） | `ruolean inspect` 與真 Lean 的 `#eval` 讀回內容一致 |
| v3.1 ✅ | λRC IR 輸出 | lean0 的程式降到 Lean 的 `IR.Decl`（`FnBody`/`Expr`/`IRType`），寫進 olean 的 `Lean.IR.declMapExt` | 83 個黃金測試 `ruolean run X.olean main` 輸出正確；lean0 自己編成 IR 後在 ruolean 上編譯 `lean0.lean`，C 輸出與原生逐位元相同 |
| v3.2 ✅ | IR 品質 | 真正的所有權：活躍度分析的 `inc`/`dec`、借用參數推斷，讓 `Array.set!` 等就地更新；閉包只捕捉用到的變數；IR 宣告依 `Name.quickLt` 排序 | ruolean 上自我編譯峰值記憶體 3.3 GB → 158 MB、7.5 → 3.8 秒；ruolean 上的 lean0 把自己編成 IR `.olean` 與原生逐位元相同（不動點） |
| v3.3 ✅ | kernel 常數 I | 寫出 kernel `Expr`（data 欄位照 Lean 4.36 公式算雜湊）與 `ConstantInfo`：`main` 與一階純函式（`Nat`/`String`/`Bool`/`Char` 及其 `List`/`Option`/`Array`）成為 `opaque` 常數，IR 接到別名宣告；寫出 LCNF 的 impure 簽名與 `extraConstNames` | 真 Lean `import` lean0 產出的 olean 後 `#check`／`#eval main` 與匯出函式成功（86 個黃金測試）；`leanchecker` 重新檢查全部通過；lean0 自己的 IR olean 也能被 import 並呼叫 |
| v3.4 ✅ | kernel 常數 II | 使用者的 `inductive`／`structure` 寫成 `inductInfo`／`ctorInfo`／`recInfo`（含遞迴子規則，mutual 區塊依相依關係分組），另寫 `casesOn`、`below`／`brecOn`、投影函式與 `_flat_ctor`；編譯器快取（mono／impure 型別、trivial 結構、建構子 layout）與 `structureExt`；參數或回傳是使用者型別的函式（與真 Lean 表示法相同者）也匯出 | 真 Lean `import` 後對使用者型別 `match`、結構遞迴、`{ x := … }`、`#eval`；`leanchecker` 通過；常數與快取和真 Lean 編同一檔案的結果逐項相同（含 lean0 自己的 625 個常數） |
| v3.5 ✅ | IR 完整性 | 多型函式匯出（隱式型別參數、函式型別參數）；mutual 型別的 `below`／`brecOn`；建構子欄位名稱；UTF-8 字串三種後端一致；`@[extern]` FFI 寫成 IR 的 `Decl.extern`（ruolean `--native`、真 Lean `--ffi-glue`＋`--load-dynlib`） | 真 Lean `import` 後呼叫多型函式與高階函式；含 `@[extern]` 的測試在 ruolean 與真 Lean 都執行正確；mutual 型別的常數與真 Lean 逐項相同 |
| v3.6 ✅ | 讀真 `Init` | lean0 讀真 Lean 的 `.olean`（compacted region 讀取器、import 閉包、kernel 型別、IR 簽名）；型別與 `Init` 相同的 prelude 函式（`List.map`、`String.append`、`Array.push`…共 79 個）改呼叫真 `Init` 的 IR；匯出函式帶 universe 參數（`u_1`…，`Sort`／`Type` 判斷與真 Lean 相同） | `--init=LIB` 下 92 個黃金測試在 ruolean 上輸出不變；這樣編的 lean0 在 ruolean 上讀真 `Init` 自我編譯，C 與 IR `.olean` 都與原生逐位元相同；匯出函式的型別（含 universe）與真 Lean 逐項相同 |
| v3.7 ✅ | Elab I | 依值型別 `Expr`（直接用真 `Init` 的常數）、universe 與 level metavariable、一階 unification（δ／β／ζ／η、結構相等）、隱式參數插入、`--check=LIB`：`#check` 的 elaborate 與照 Lean 預設選項的 delaborator（記法、欄位記號、list／tuple 字面值、綁定子分組、簽名模式、120 字換行） | 114 條手寫 `#check` 與真 Lean 逐字相同；`Init` 抽樣 1810 個常數中 889 條（49%）逐字相同，列為不可退步的門檻 |
| v3.8 ✅ | 印出 | 真正的排版器（Lean 的 `Format`：group／nest／fill、寬度 120）、更多記法與 unexpander（`∃`、`{ x // p }`、`xs[i]`、`#[…]`、`if then else`、`↑` coercion、位元運算、結構實例 `{ x := … }`、`⟨…⟩`）、`pp.proofs` 的 `⋯`、optParam 預設值省略、未用綁定子的命名 | `Init` 抽樣 1810 條中 1738 條（96%）與真 Lean 逐字相同；另有 96 條記法 `#check` 逐字相同 |
| v3.9 ✅ | Elab II | 型別類別合成（從 `Init` 讀 instance、預設 instance、reducible；深度優先回溯、outParam、外層 metavariable 唯讀、卡住重試）、`binop%`／`binrel%`／`unop%`、數字字面值（`OfNat`／`OfScientific`）、coercion（`CoeT` 合成＋`expandCoe`，型別未知時延後）、區域 instance、optParam、`if`／`let`／`have`／`show`／`⟨…⟩`／`#[…]`／`xs[i]`／`s!`／`∃` | 新增 186 條 `#check`（型別類別、運算子、coercion…）與真 Lean 逐字相同；前兩版的 210 條與 `Init` 抽樣 1738 條不退步 |
| v3.10 ✅ | Elab III | 宣告的 elaborate：`def`／`theorem`／`abbrev`／`example`、universe 參數與 level 語法、`namespace`／`section`／`open`／`universe`／`variable`；`match` 與等式風格的 `def` 編譯成 matcher（`f.match_N`：`casesOn`、自然數值用 `dite`、多型、定理、重用）；遞迴子的 iota 化簡；結果寫成 kernel 常數（`--elab-olean`） | 三個使用者檔案（`tests/decl/`）由 lean0 elaborate 並產出 olean，`leanchecker` 接受，46 個常數的型別與值與真 Lean 編同一檔案的結果逐項相同 |
| v3.11 ✅ | Elab IV：型別宣告 | `inductive`／`structure`／`class`／`instance` 的 elaborate：kernel 常數用 v3.4 的產生器，另照真 Lean 產生全部輔助常數（`recOn`、`ctorIdx`、`noConfusionType`／`noConfusion`、`ctorElim`、`C.elim`、`_sizeOf_1`／`_sizeOf_inst`／`sizeOf_spec`、`inj`／`injEq`、`brecOn.eq`）與環境擴充項目（reducible、protected、`noConfusionExt`、instance、simp、matcher、class、inline）；`.c` 前綴的建構子 | 含這些宣告的使用者檔案產出的 olean 被 `leanchecker` 接受，常數與擴充項目和真 Lean 逐項相同；真 Lean `import` 後 `simp`／`cases`／`induction`／`injection` 可用 |
| v3.12 ✓ | Elab V：遞迴與 `do` | 結構遞迴（`brecOn`，含巢狀 match）、`termination_by` 前的簡單情形、`do` 記法（`←`、`let mut`、`for`、`if`、`return`、`unless`）、`deriving`（`Repr`、`BEq`、`Hashable`、`Inhabited`；`DecidableEq`／`Ord` 移到 v3.14）、結構預設值與結構實例 | 使用者檔案的遞迴函式與 `do` 程式產出的 olean 與真 Lean 相同，`leanchecker` 接受 |
| v3.13 ✓ | 巨集與語法擴充 | `infixl`／`infixr`／`infix`／`prefix`／`postfix`／`notation`、`syntax`＋`macro_rules`、`macro`（樣板形式：右手邊是 `` `(…) ``），可擴充的 Pratt parser（詞法前把使用者符號換成佔位記號，前置／後置節點帶優先序）、照 Lean 產生 `ParserDescr` 常數與 app unexpander（`#check` 印出記法）；quotation 編譯出的 `_aux_…_macroRules_…`／`_unexpand_…` 常數與一般的 macro 程式移到 v4.1 | 記法、`syntax`／`macro_rules`／`macro` 的展開結果與 `ParserDescr` 常數與真 Lean 相同，`#check` 印出相同 |
| v3.14 ✓ | Tactic I | `intro`/`exact`/`apply`/`rfl`/`rw`/`cases`/`induction`（加上 `constructor`、`have`、`show`、`exfalso`、`trivial`、`assumption`、`<;>`），證明項照 Lean 的形狀產生、由 kernel 驗證 | `Init` 中簡單引理（`Nat.add_comm` 量級）可證，證明項與真 Lean 相同 |
| v3.15 ✓ | Tactic II | `decide`、`simp`（全域 simp set 的 DiscrTree 查詢、`simp only`、`simp [h, f, ←e]`、`simp at h`／`at *`、Nat 的 simproc、`ite`／`dite` 化簡、交換律類引理照 `acLt` 排序、使用者 `@[simp]`、`simp [f]` 產生 `f.eq_1`）、`defeqAttr` 標記；`omega` 與 simp 剩下的部分移到 v4.2，「`Init` 全部建置」併入 v3.16 | `simp`／`decide` 的測試檔產出的證明項與 olean 擴充項目與真 Lean 相同，`leanchecker` 接受 |
| v3.16 ✓ | Elab VI：依值 inductive | `inductive`／`structure`／`class` 改走依值 elaborator：任意型別的參數與 index、universe 多型與 `Prop`、結果 universe 的推斷；kernel 的 `InductiveVal`／`ConstructorVal`／`RecursorVal`（含 rule、大消去判定）與輔助常數（`casesOn`、`recOn`、`noConfusionType`、`noConfusion`、`ctorIdx`、`injEq`／`inj`、`sizeOf`、`below`／`brecOn`、投影、`_flat_ctor`）照 Lean 產生；檔頭（`module`、`prelude`、`import`）只載入 import 閉包；修好 C 後端 `match` 的列順序錯誤。`extends`、有 index 的型別的輔助常數（`noConfusion`／`inj`／`sizeOf`）、`Prop` 遞迴型別的 `below` 移到 v3.17 | `tests/decl/dind.lean`（依值、universe 多型、遞迴）產出的 101 個常數與 185 筆擴充項目與真 Lean 相同；真 `Init` 裡「無法產生 inductive」的檔案從 90 個降到 0 個 |
| v3.17 ✓ | Elab VII：structure 與 class | `structure … extends`（父結構的子物件欄位、`toParent` 投影、預設值與 `_inherited_default`、`{ p with … }` 的父欄位）、implicit lambda、具名引數 `(x := e)`、明確 universe `f.{u}`、宣告的 universe 參數、`<|`／`|>`／`|>.`；`outParam`／`semiOutParam`（引數期待型別去掉註記、class 投影照 `inferImplicit` 決定 binder、`classExtension` 的 `outParams`／`outLevelParams`、輔助常數哪些保留註記）；auto-bound 隱式引數的型別是 `_`；同一行的 `instance … where f a := …`；尾端 `fun` 當最後一個引數；binder 結束時以範圍內的 instance 與預設 instance 合成；`syntax (name := …)` | `tests/decl/outp.lean`（161 筆擴充項目）、`tests/decl/syn.lean` 與真 Lean 相同；真 `Init/Coe.lean` 的 155 個常數相同（剩 3 個記法 parser 在模組系統裡是 axiom）；真 `Init` 逐檔沒有錯誤的檔案 173 → 181 |
| v3.18 ✓ | Init 逐檔 II | instance：`abbrev class` 展開、父 instance 合成、`[x : C]` binder、instance 參數的 binder 種類照 Lean（各輔助常數保留或改成隱式）；`Prop` 結構與證明欄位（`noConfusion`／`inj`／`injEq` 略過證明欄位、證明投影是 theorem）；`subst`；鬆散變數的 β 代換；`@&` 借用標記；`protected`；綁定子述詞（`∀ x ∈ s`、`∃ x < n`）與 `∉`；`f a ..`；`_root_` 宣告與 namespace 內的 `deriving instance`；二元運算子延後需要期待型別的一側；defeq 先對 matcher／`casesOn`／`_sparseCasesOn` 做 iota、Nat 運算直接計算、mvar 指派保留原式。模組系統、`omega`、`termination_by` 等移到 v3.19 | 新測試 `inst2`／`inst3`／`pf1`／`elab10`／`dv2`／`ns3`／`defeq2` 與真 Lean 相同；真 `Init` 逐檔：沒有錯誤 181 → 188，逾時 13 → 7，當機 4 → 1（80% 的目標未達，改列 v3.19） |
| v3.19 ✓ | Init 逐檔 III | `protected` 名稱不參與短名解析（含讀 olean 的 `protectedExt`）、Miller pattern（`?m x₁…xₙ =?= t`）、universe 約束延後檢查、`export`、參數預設值（`optParam`）、`show … from`、`.c` 展開期待型別再找、期待型別傳播照 Lean 4.36、`f do …`、`match d with | y => b` 展成 `let`；simp：套用式引理參數（`abstractMVars`）、全域 simp 引理只解碼一次、步數上限；CI 修正（IR 後端 `match` 的「_」分支順序、`io_gc_long` 的記憶體門檻）。`omega`／`simpa`、模組系統、依值 match 移到 v3.20–v3.21 | 新測試 `optp`／`elab11`／`simparg` 與真 Lean 相同；真 `Init` 逐檔：沒有錯誤 188 → 190，逾時維持 7（中途一度 12 個，都修回來了）；80% 的目標未達，改列 v3.21 |
| v3.20 ✓ | 依值 match | 有 index 的型別的 `casesOn` 照 Lean 的 `generalizeIndices`（`(h : is = as) → HEq v x → goal`）再由 `unifyEqs` 消去（`subst` 用 `Eq.ndrec` 並 revert 依賴的變數、Nat 位移用 `Nat.Internal.elimOffset`、不同建構子用 `noConfusion` 推出矛盾）；後面判別式的型別裡的前面判別式換成對應的 pattern；判別式精煉（分支失敗時把判別式型別的 index 加成判別式，pattern 是 `?n`）；最上層的 `_` 先當 metavariable；建構子 pattern 裡沒被決定的隱式引數成為 pattern 變數；matcher 的分支型別用 `mdata _inaccessible` 標出不可存取的 pattern；`rfl` pattern 展成 `@Eq.refl _ _`；class 的 instance-implicit 欄位沒給值時合成 instance；`e.f` 在 `f` 只有 `[self : C]` 時把 `e` 當 `self`；`‹t›`。還沒做：有 index 的型別的結構遞迴（`Vec.map` 本體）、同建構子的 injection、`match h with | rfl` 的自動精煉、`nomatch`／`nofun`、有 index 的型別的 `noConfusion`／`ctorIdx`／`sizeOf_spec` 等輔助常數，移到 v3.21 | `Vec.head`／`Vec.tail`／`Vec.map` 的 `match_1` 與真 Lean 相同；新測試 `tests/decl/dmatch`、`tests/check/dmatch` 與真 Lean 相同；真 `Init` 逐檔：沒有錯誤 190 → 193，逾時 7 → 8（`Init/Data/Array/Lemmas` 在 v3.19 就要 58–68 秒，失敗的 match 多了精煉重試，變成約 81 秒） |
| v3.21 ✓ | 依值型別族 | 有 index 的型別的結構遞迴（`Vec.map` 本體）與 `below`／`brecOn`／`brecOn.eq`；`ctorIdx`／`ctorElim`／`C.elim`／`sizeOf`／`sizeOf_spec`；`noConfusionType`（3 個以上建構子用線性形式）／`noConfusion`／`C.noConfusion`（只有欄位決定的 index 才有等式，否則用 `HEq`）；`inj`／`injEq` 共用出現在 index 裡的欄位；reflexive 欄位（`Nat → Tm b`）的 `sizeOf`／`below`／`brecOn`；依值 match：同建構子的 injection（`C.noConfusion`）、判別式精煉到 index 的子項（`P [3]`、`Q (some (1, true))`）、`match h with \| rfl`（不寫 `b`）、`Eq.refl _` 的參數位置；`nomatch`／`nofun`（空型別）；matcher 重用照 `Expr.eqv`（不比綁定子資訊）且不重用別的 theorem 的 matcher；空型別的 `noConfusion`／`ctorIdx._impl`；index 型別的 simp／instance 鍵與 `noConfusionExt`。`omega`／`simpa`／模組系統、`nomatch` 的矛盾情形（`1 = 2`、`n < 0`）移到 v3.22 | 新測試 `tests/decl/vec`、`tests/decl/match_eq` 的常數與環境擴充項目都與真 Lean 相同；真 `Init` 逐檔：沒有錯誤維持 193，逾時 8 → 9（`Init/Data/List/Lemmas` 單獨跑 58–61 秒，v3.20 也一樣，平行跑時超過 60 秒的門檻） |
| v3.22 ✓ | match 與矛盾 | `nomatch`／`nofun` 的矛盾情形與 `contradiction` tactic（`¬ p` 與 `p`、`a ≠ a`、`¬ (a = a)`、不同建構子的等式、`decide` 為假）；空 match 照 Lean 產生；Decidable 的 `.isTrue`／`.isFalse` pattern；結構相依欄位的 revert；值 pattern（字串、字元、`UIntN`、負 `Int`，用 `dite` 與 `Decidable` instance）；`match` 自動推廣型別依賴判別式的區域變數；巢狀 match 依 `|` 的欄位判斷分支、第 0 欄的 `|`；matcher／`_sparseCasesOn` 的編號照 Lean 的 `DeclNameGenerator`（theorem 本體用子編號 `match_p_i`）；自動綁定變數型別裡的未知數變成 `{α}`；`Bool` 當型別；instance 的值用分支寫；欄位的 `private`；tactic `match`、`<|>`、`>>`；遞迴子少給主要目標時 eta 展開；class 型別的 metavariable 指派做型別檢查；instance 鍵照 `forallTelescopeReducing` 展開 `DecidableRel`。`omega`／`simpa`／`macro_rules`／強制轉型／模組系統移到 v3.23 | 新測試 `tests/decl/match2`（matcher 編號、推廣、值 pattern…）的常數與擴充項目與真 Lean 相同；`Init/Data/Option/Basic` 整檔沒有錯誤；真 `Init` 逐檔：沒有錯誤 193 → 195，逾時 9 → 11（`Init/Data/String/Pattern/Char` 的 instance 搜尋現在會拒絕型別不符的指派，變正確但變慢；其餘一個是平行跑時的邊界） |
| v3.23 ✓ | tactic 補齊 | `simpa`（照 `Lean.Elab.Tactic.Simpa`：先 simp 目標、`using e` 用 `note` 再 simp at、最後比對）、`rw`／`simp` 的 `↔` 規則（`propext`）；`?_` 洞與 `refine`（在 `fun` 之下的 `?_` 照延遲指派的結果）、`exists`、`suffices`、`funext`、`rwa`、`change`、`next`、`try`、`first`、`all_goals`、`repeat`、`skip`、`classical`、`( … )`、`{ … }`；`trivial` 照 macro_rules 由新到舊的順序；`rcases`／`obtain`／`rintro`（模式 `x`、`_`、`-`、`rfl`、`⟨…⟩`、`p \| q`，直接 `casesOn`，欄位多於模式時合併最後一個）；`by_cases`（找不到 `Decidable` 時用 `Classical.propDecidable`）；tactic `let`、`replace`、`rename_i`、`intro ⟨…⟩`、`left`／`right`、`revert`、`generalize`、`infer_instance`、非遞迴定義的 `unfold`（`deltaExpand` 加 `id`）；simp 的前處理照 `SimpTheorems.preprocess` 產生輔助引理（`↔`、`¬`、`≠`、`∧`、一般命題變成 `= True`；`@[simp]` 屬性是 `X._simp_k`，simp 引數是 `decl._simp_1_k`）；match 的建構子欄位型別照 Lean 的 `instantiate` 做 beta | 新測試 `tests/decl/tac3`、`tests/decl/tac4`（74 個常數與 69 筆環境擴充項目與真 Lean 相同）；真 `Init` 逐檔：沒有錯誤 195 → 196，當掉維持 1，錯誤數下降（`Nat/Lemmas` 300 → 260、`Array/Range` 50 → 40），逾時 11 → 12（大檔現在做得比較多，`Array/Lemmas` 單獨跑 66 → 100 秒） |
| v3.24 ✓ | Init 逐檔 VI | `simp_all`（照 `Lean.Meta.SimpAll`）、simp 進入 `→` 與 `∀`（`simpArrow`／`simpForall`，contextual）、假設前處理照 `preprocess`；`split`（目標裡的 `if`／`dite`，照 `findSplit?`、`byCasesDec`、`simpIfTarget`）；`rw [f]` 用 `f.eq_1`；讀 `.olean.private`（`import all` 才看得到的本體）；多型範圍記法 `a...=b`、`a<...<b`、`*...*`、`a...*` 等；simp 化簡結構投影函式（`reduceProjFn?`）、`simp [類別投影]` 在 `.instances` 透明度展開 instance（`@[instance_reducible]`）；defeq 的結構 eta（`isDefEqEtaStruct`）；`.rec` 一律照 elabAsElim 從期待型別推 motive；`open A B` 依序解析、`open … in` 只對下一個指令有效 | 新測試 `tests/decl/tac5`、`tac6`、`tac7`、`range`、`simpproj`、`etarec`、`openin` 的 olean 與真 Lean 相同；真 `Init` 逐檔錯誤數下降（見變更紀錄） |
| v3.25 ✓ | Init 逐檔 VII | 定理證明失敗但標頭正確時以 `sorryAx` 註冊（後面用到它的地方不再連鎖報錯）；結構遞迴與 `match` 定義的逐分支等式定理 `f.eq_i`（照 `Lean.Elab.Eqns`：binder 名稱、隱式參數、撞名加 `_k`、rfl 定理）與 `rw [f]`／`simp [f]`／`simp only [f]`、保留名稱（`#check f.eq_2` 時才產生）；`let f (x : A) : B := v`、`intros`、證明無關的 defeq、`scoped`／`local instance` 與 `priority := low`、`[∀ x, Decidable (p x)]` 這類函式型別的 instance 目標；`elimMVarDeps`；自訂消去子（`customEliminatorExt`：`Decidable.falseTrueCases`、`BitVec.cons_induction` 等，`cases` 照 `generalizeTargetsEq` 加等式假設） | 新測試 `tests/decl/v325a`、`v325b`、`v325c` 的 olean 與真 Lean 相同，`tests/check/eqns` 的 21 條 `#check` 完全相同；真 `Init` 逐檔錯誤數下降（見變更紀錄） |
| v3.26 ✓ | Init 逐檔 VIII | `cases`／`induction`／`rcases`／`subst` 帶上依賴主變數的假設（照 Meta 的 revert／intro）；`axiom`（olean 的 `axiomInfo`）；Eq.rec 等 K 型遞迴子的化簡（`toCtorWhenK`）；`[DecidableEq α]` 這類要展開才看得到類別的區域 instance；class／inductive 標頭剩下的 universe 變成 `u_1`；被明確參數遮蔽的 `variable` 不納入；使用者記法（`notation "{" "}"` 不再蓋掉大括號、`binop%`／`binrel%`、種類名稱撞名加 `_1`、字串與 `«»` 不做符號替換）；`⊕`／`⊕'`／`×'`／`~~~`／`~`（Perm）、`∅`、集合記法 `{a, b}`；`⟨[…]⟩`、`⟨.x⟩`、`@& T α`；`.rec` 點記號用期待型別的結果型別；函數欄位的 `sizeOf`；`protected` 欄位；只能消去到 Prop 的 `recOn`；olean 寫出大於 2^63 的自然數字面量（mpz 物件） | 新測試 `tests/decl/v326a`～`v326j` 的 olean 與真 Lean 相同；真 `Init` 逐檔錯誤數下降（見變更紀錄） |
| v3.27 ✓ | Init 逐檔 IX | `fun \|`、`.` 佔位（`(. → .)`）、`sorry`／`admit`、`erw`、`haveI`／`letI`（代換，不留 `let_fun`）、`specialize`、`clear`、tactic `if`；`match h : e with` 與 `rfl` 樣式；`induction`／`cases … using`（motive 從結論的頭推、motive 先當 metavariable、主目標不一定在最後、instance 引數合成不了就變成最後的目標）；有 index 的 `induction`（motive 抽象 index，`with` 的名字只給明確欄位）；`subst` 依賴等式本身（`Eq.rec`）；`apply` 把項裡沒指派的 `_` 加成新目標；商型別的 `Quot.lift`／`Quot.ind` 化簡；defeq 延後頭是 metavariable 的引數；具名引數的點記號位置；接收者的型別用 inferType（beta 化簡）；型別位置帶 `Sort ?u` 再試（`b.casesOn P Q`）；建構子綁定子遮蔽 `variable`；class 的 `outParam` 參數當區域 instance；simp 前處理用 reducible 透明度；`[inst : BEq α]` 排版；`def … where` 用真正的建構子 | 新測試 `tests/decl/v327a`～`v327d`、`tests/check` 新增 9 條 #check（`dmatch`、`elab`），`init_sample` 門檻 1739 → 1740；真 `Init` 逐檔沒有錯誤 204 → 209、逾時 27 → 25；`Init/Core.lean` 錯誤 78 → 15 |
| v3.28 ✓ | Init 逐檔 X | 剖析：`↦`、`bif`、`↑e`（不帶期待型別 elaborate 再轉型）、`fun (a, b) =>`、`fun {..} =>`、巢狀 `fun \|` 的變數名、tactic 區塊裡的 `a[i]`／`rw[…]`、`where` 裡的註解行、List 的 `<+:`／`<:+`／`<:+:`；`congr`（照 `mkCongrSimp?`：fixed／eq／cast 引數種類、λ 形式的同餘引理、子目標先 reducible `rfl`、`assumption`、遞迴、最後預設透明度 `rfl`）；`ext`／`ext1`（讀 `extExtension`，依型別的鍵與優先序 apply，樣式 intro）；`xs[k.val]` 的 `Fin.isLt`；使用者 instance 的 DiscrTree 鍵：隱式的 Sort 引數是 `other`；`simpa … using` 只拿 `h` 收尾 | 新測試 `tests/decl/v328a`、`v328b`，`tests/check/elab` 新增 2 條 #check；真 `Init` 逐檔：沒有錯誤 209 → 210、逾時 25 → 26、段錯誤 3 → 0，兩次都跑完的 635 個檔案錯誤數 11117 → 10792；`Init/Core.lean` 錯誤 15 → 8 |
| v3.29 ✓ | Init 逐檔 XI | `omega`（照 `Lean.Elab.Tactic.Omega`：係數串列與約束區間、`tidy`、等式消去、`bmod` 處理難等式、Fourier–Motzkin、析取分 case；前端照 `addFact`／`pushNot`／`asLinearCombo`，Nat 轉型、`/`、`%`、`min`／`max`、`Fin`；證明項用 `Init.Omega` 的引理組成）；`falseOrByContra`；`xs[i]` 的索引證明最後試 `omega`；`tools/kcheck.lean`：用真 Lean 的 kernel 檢查 lean0 寫出的證明 | 新測試 `tests/kcheck/Omega`、`GetElem`（證明交給真 Lean kernel 檢查），CI 加上 kernel 檢查；真 `Init` 逐檔：沒有錯誤 210 → 211，`omega` 的錯誤 439 → 129，兩次都跑完的 633 個檔案錯誤數 9876 → 9646，逾時 26 → 30（omega 通過後後面的步驟跑得更遠） |
| v3.30 ✓ | Init 逐檔 XII | `let rec` 與 `where`（照 Lean 提升成輔助定義 `f.g`：外層區域變數與 instance 參數依 `variable` 的規則抓成參數、輔助定義之間的相依、呼叫處改成 `f.g (x := x)`；`@[attr]`、樣式分支、同一行或另起一行的 `where`）；`termination_by`／`decreasing_by`（略過）；剖析：`⁻¹`（`Inv.inv`）、`xs[i]'h`、`i#n`／`i#'h`（`BitVec`）、`letI`／`haveI`、`let (a, b) := v`、`show T by tac`、`\| p₁ \| p₂ => e` 多樣式分支、do 裡匿名的 `have`、結構欄位型別裡的具名引數 `(α := α)`；iota 化簡：主引數的頭是定理（如 `Eq.symm h`）時也走 K 化簡（字面值 `match` 的 `rfl`） | 新增 `tests/kcheck/LetRec.lean`（33 個常數通過真 Lean kernel）；真 `Init` 逐檔：沒有錯誤的檔案 211 → 226，兩次都跑完的 631 個檔案錯誤數 9465 → 9204；`Init/Core.lean` 錯誤維持 8 |
| v3.31 ✓ | Init 逐檔 XIII | 巢狀遞迴子的 iota 化簡：主引數的 whnf 只算一次（原本 `qIotaFall` 再算一次，每層巢狀多一倍，成為指數時間；`String` 的 KMP 證明 `Invariants.inc` 從逾時到 18 秒）；`variable` 的自動綁定（`variable [BEq α]`、`variable {f : α → β}` 會先補上 `{α}`）；`where` 結構實例的欄位接受樣式分支（`fst \| 0 => …`）；二元關係在一邊沒有期望型別時先 elaborate 另一邊、用它的型別再試；`(· < · : T)` 的型別標註套在 `·` 展開後的 `fun` 上 | `Init` 的檔案 elaborate 沒有錯誤 226 → 231，逾時 36 → 25，兩次都跑完的 630 個檔案錯誤數 9583 → 9409；`tests/kcheck/VarAuto.lean` 通過真 Lean 的 kernel |
| v3.32 | Init 逐檔 XIV | defeq 速度（whnf 快取、lazy delta：`Init/Data/Ord/Vector` 的 `compare_map_map` 一條就要 55 秒，大型 `Lemmas` 檔案逾時）；`mutual` 定義與互相呼叫的 `where` 子句；沒有型別標註的 `let rec`／`where`；`let (a, b) ←`；autoParam 參數；`@[match_pattern]`；`f <\| .deflate` 這類 `<\|` 右邊的點記法；`rw` 的 unit eta（`bind_pure_unit`）；well-founded 遞迴（`sqrt.iter` 等）與它的等式定理；`f.eq_def`／`unfold f`、`split` 的 `match`、`dsimp`、`fun_induction`、`conv`；`fixedIndicesToParams`、`IndPredBelow`；`cases h` 的 `unifyEqs`、`▸` 的 revert 退路；`hcongr` | `Init` 的檔案 elaborate 沒有錯誤的比例 ≥ 40%；`Init/Core.lean` 沒有錯誤 |
| v3.33 | 自舉 Lean | 以 lean0 編譯 `Lean`／`Lake` 套件；產物在 ruolean 或原生執行 | `Init` 全部建置成功（產出的 olean 與真 Lean 可互換使用）；lean0 產出的 Lean 前端能編譯 `Init`（第二階段自舉） |
| v4.x | Mathlib 與速度 | 見 [roadmap4.x.md](roadmap4.x.md)：平行建置、`Std`／`Lean` 套件、Batteries／Aesop、Mathlib 的 tactic、全量建置與速度追平 | Mathlib 全部建置；時間與真 Lean 比較 |

## 3. 速度目標

- v3.1 起每版記錄三個數字：lean0 自舉時間、`ruolean run` 執行 lean0 產物的
  時間、與真 Lean 編譯同一份程式的時間。
- v3.10 起 elaboration 速度與真 Lean 比較（同一檔案、同一台機器）；目標是
  v3.16 時在 `Init` 建置上不慢於真 Lean 的 1.5 倍，v4.x 追平或更快（細節見 roadmap4.x.md）。
- 加速手段：平行 elaborate（每個宣告獨立）、olean 以 mmap 載入、符號表
  雜湊化（v2.8 進行）、ruolean 的 JIT 機器碼快取。

## 4. 相依與風險

| 風險 | 對策 |
|---|---|
| olean 格式隨 Lean 版本變動 | 固定在 Lean 4.36.0（與 ruolean 共同支援的版本），版本號寫進檔頭並在讀取時檢查 |
| kernel `Expr` 雜湊、`Name` 雜湊需與 Lean 逐位元一致 | 沿用 ruolean 已驗證的雜湊實作（`hash.rs`）當參考；差分測試 |
| 依值型別 elaborator 工作量 | 每版只做能被真 Lean 驗收的子集；以真 Lean 的 `Init` 原始碼當語料 |
| 速度目標 | 每版量測；必要時把熱點（unifier、whnf）寫成 C runtime 原語 |

## 5. 修正紀錄

- 2026-12-14（v2.3）：建立本文件；原 roadmap2.x 的 v2.4 Elab、v2.5 Kernel、
  v2.6 Tactic、lake0 v1.0 併入 v3.5–v3.9。
- 2026-12-15（v3.0）：olean 寫出器完成。驗收改為更嚴格的「空模組與 `lean -o` 逐位元相同」（7 個模組名稱）＋真 Lean
  `import` 成功＋`ruolean inspect` 讀得懂。寫出器用 lean0 子集寫成（`lean0.lean` 第 11 節），種子與自編譯產物輸出相同。
  基底位址算法（`Name.hash % 0x7f0000000000`，64 KiB 對齊）與結構共用都對照 Lean 原始碼確認。
- 2026-12-15（v3.1）：IR 後端完成（`lean0.lean` 第 12 節）。`LEAN0_OPTS=--olean-ir=<模組名>` 把程式（含用到的 prelude，
  另以 `Init.*` 外部函式重寫的 IR 版 prelude）降成 Lean IR，寫進 `.olean`。83 個黃金測試在 ruolean 上全部通過；
  lean0 自我編譯在 ruolean 上產出與原生逐位元相同的 C。速度紀錄：原生 lean0 自我編譯 0.35 秒；ruolean 執行
  IR 版 lean0 自我編譯 6.4 秒（main 5.7 秒，其中惰性 JIT 約 1 秒）。RC 目前是保守的「只 inc 不 dec」，
  所以插入一版 v3.2「IR 品質」處理所有權與就地更新，原 v3.2 以後順延一號。ruolean 需用
  `LEAN_INCLUDE=<lean>/include cargo build --release` 建置（lean.h 內嵌函式如 `String.getUtf8Byte`）。
- 2026-12-15（v3.2）：IR 品質完成。RC 改成仿 `ExplicitRC` 的活躍度分析加借用推斷，ruolean 上自我編譯（輸出 C）
  峰值記憶體 3.3 GB → 158 MB、時間 7.5 → 3.8 秒（原生 0.4 秒）。追查 ruolean 上的 lean0 寫 IR `.olean` 爆記憶體時，
  發現閉包捕捉整個作用域，讓寫出器的輸出緩衝被共用、每次 `push` 都複製（ruolean 複製共用的 `ByteArray` 時容量還加倍，
  另在 ruolean 修正）；改成只捕捉用到的變數後，ruolean 上的 lean0 把自己編成 IR `.olean` 與原生逐位元相同（26 秒；
  原生 3.1 秒）。也確認了真 Lean 的 IR 直譯器能正確執行 lean0 的 IR，但直接 `import` 需要常數才找得到宣告所在模組，
  所以把「UTF-8 安全的字串操作」與「`#ext:` FFI 的 IR 版」併進 v3.3，v3.3 的驗收加上「IR 直譯器找得到宣告」。
  下一個速度目標：原生 lean0 輸出 IR（3.1 秒）比輸出 C（0.5 秒）慢約 6 倍，原因待量測（借用推斷與 RC 用串列當集合是嫌疑之一）。
- 2026-12-15（v3.3）：kernel 常數 I 完成。`lean0.lean` 第 11b 節寫出 kernel `Expr`（`data` 欄位：雜湊、深度、旗標、鬆綁範圍，
  照 Lean 4.36 的計算公式；app 以 `mixHash` 混合兩個完整的 data 字），`main` 與一階純函式寫成 `opaque` 常數
  （值是型別的居民，例如 `IO Unit` 用 `fun w => EST.Out.ok () w`），IR 端加上與常數同名的別名宣告呼叫 `_lean0.*`。
  真 Lean 的 `#eval` 還需要 LCNF 的 impure 簽名（`Lean.Compiler.LCNF.impureSigExt`，參數 IR 型別與借用旗標），
  也一併寫出。結果：86 個黃金測試在真 Lean `import` 後 `#eval main` 輸出正確，`leanchecker` 全部通過；
  真 Lean `import Lean0` 後可直接 `#eval` lean0 自己的函式（151 個常數）。自建 IR `.olean` 3.4 MB → 3.6 MB，時間不變。
  途中發現 v3.2 的閉包捕獲漏掉 `p.name` 這類點號名稱的開頭（C 編譯失敗），已在 v3.2 分支修正並加測試。
  原 v3.3 的 inductive／structure、UTF-8 字串、`#ext:` FFI 移到新的 v3.4，之後各版順延一號。
- 2026-12-15（v3.4）：kernel 常數 II 完成。使用者的 `inductive`／`structure` 依相依關係分成 mutual 區塊（nested、
  reflexive、用到不認識型別的整塊跳過），寫出 `inductInfo`、`ctorInfo`、`recInfo`（遞迴子型別與規則照 kernel 的產生方式），
  以及 `casesOn`（`match` 要用）、`below`／`brecOn.go`／`brecOn`（結構遞迴要用，目前只有單一型別的區塊）、
  結構的投影函式與 `S.mk._flat_ctor`。真 Lean 的編譯器對匯入的型別不會重算 mono／impure 型別與建構子 layout，
  要在定義型別的模組寫好（`monoTypeExt`、`impureTypeExt`、`trivialStructureInfoExt`、`ctorLayoutExt` 等，
  依 `Name.quickLt` 排序），也照 `ToImpureType` 的規則算出（純量欄位依 8／4／2／1 位元組排位移）。
  新工具 `tools/olean_cmp.lean` 把 lean0 寫出的常數與快取和真 Lean 編同一個檔案的結果逐項比對：`io_inductive`
  （75 個常數、109 個快取項目）與 lean0 自己（625 個常數、930 個快取項目）全部相同。參數或回傳是使用者型別的函式，
  只在 lean0 與真 Lean 的值表示法相同時匯出（列舉在簽名裡寫成 `tobj`，呼叫端會 box；有 `Bool`／`Char` 純量欄位或
  trivial 結構的不行）；lean0 自己匯出的函式從 151 個增加到 691 個，真 Lean 可以直接 `#eval compile "…" "" ""`。
  多型函式、mutual 型別的 `below`、UTF-8 字串、`#ext:` FFI 移到新的 v3.5「IR 完整性」，之後各版順延一號。
- 2026-12-15（v3.5）：IR 完整性。多型函式的型別變數變成隱式參數 `{α : Type}`，IR 別名前面補 `◾` 參數；函式型別參數
  （真 Lean 的閉包經 `lean_apply` 呼叫，引數與結果都是 box 過的）也匯出，`opaque` 的值沒有預設值時用同型別參數或 `sorryAx`。
  `below`／`brecOn` 推廣到 mutual 區塊，`io_inductive` 的 81 個常數與真 Lean 相同；建構子欄位名稱照真 Lean 取名（`a`、`a_1`…）。
  UTF-8 經檢查已經正確（lean0 的位元組原語只在字元邊界切開），加上三種後端的測試。`@[extern "c"]` 寫成 IR 的
  `Decl.extern`：ruolean 讀 `ExternAttrData` 的 C 名稱，真 Lean 的直譯器卻用名稱編碼（`l___lean0_f`）找符號，所以新增
  `--ffi-glue` 產生轉接函式；`runtime/lean0_ffi.h` 以 `-DLEAN0_FFI_LEAN_H` 切到 lean.h 的 ABI，同一份 C 檔兩邊共用。
  universe 參數（`{α : Type u}`）沒有做：lean0 的使用者型別都在 `Type`，留到 v3.6 讀真 `Init` 時一起處理。
- 2026-12-15（v3.6）：讀真 `Init`。新的 `.olean` 讀取器（第 11c 節）照 Lean 4.36 的 compacted region 格式讀物件（`Name`、
  `Array`、`String`、`List`、建構子欄位與純量區），算 `Init` 的 import 閉包（約 1000 個模組），讀 kernel 常數與 `.ir` 裡的
  `declMapExt`，整理出 38568 個 IR 簽名（0.2 秒）。第 11d 節把 prelude 的函式依名稱雜湊找到 `Init` 的常數，比對 kernel 型別
  （universe 參數依位置對應、略過 `@&` 留下的 `mdata`），相同而且 IR 簽名 lean0 能呼叫的（物件、`u8`／`u32`／`u64`／`float`
  與 `◾`）共 79 個：`LEAN0_OPTS="--olean-ir=M --init=LIB"` 時這些呼叫改成 `Init` 的 IR 函式，引數依簽名 unbox、借用參數照簽名
  不消耗。lean0 原本的 `IR prelude` 實作仍保留給部分套用與沒對上的函式。匯出函式加上 universe 參數：自動繫結的型別變數照真 Lean
  取 `u_1`…，用在 `List`／`Option` 等裡面的是 `Type u_1`，其餘是 `Sort u_1`，明寫 `{α : Type}` 的是 `Type`；`olean_cmp` 改為
  也比對匯出函式的型別。順帶修正兩個與真 Lean 不同的地方：list 樣式在不同分支用同一組名稱（`[x, y]` 與 `[a, x, y]`、`[y, x, a]`）
  時變數被錯誤代換；`!` 的運算元優先序（`!a :: b` 是 `!(a :: b)`、`!n == 3 && b` 是 `(!(n == 3)) && b`）。
  讓 `import Init` 的使用者程式直接用 `Init` 的型別與 instance（取代整個 prelude）需要型別類別與 elaborator，移到 v3.7／v3.8。

- 2026-12-15（v3.7）：Elab I。新的第 13 節直接用真 `Init` 的常數做依值型別的 elaboration：`Expr`／`Level` 從 `.olean` 讀出
  （依 `Name` 雜湊分 65536 桶，略過 `mdata`），有 universe 與 level metavariable、δ／β／ζ 化簡、一階 unification（含 η 與結構相等）、
  型別推導；`#check` 的語法有 `fun`／`∀`／依值箭頭、綁定子群 `(x y : A)`／`{}`／`[]`／`⦃⦄`、`=`、`×`、`@`、`_`、型別標註、
  list 與 tuple 字面值、欄位記號 `e.f`（`[1].length`、`n.succ`、`Nat.zero.succ`），隱式參數自動補 metavariable，數字是
  `OfNat.ofNat Nat n (instOfNatNat n)`（其他型別的數字要型別類別，留到 v3.9）。delaborator 照 Lean 的預設選項：中綴記法與優先序、
  `@` 的時機、欄位記號、list／tuple 字面值、`∀` 與箭頭、綁定子分組（`@&` 的 `mdata` 不合併，跟 Lean 一樣）、單一名稱時的簽名模式
  （`List.map.{u, v} {α : Type u} … : …`，遇到不依值的無名綁定子就停）、剩下的 level metavariable 改名 `u_1`…、超過 120 字時型別換行。
  新的 `tools/check_test.sh`：`tests/check/basic.lean` 的 114 條與真 Lean 逐字相同；`Init` 抽樣 1810 條中 889 條相同，當作門檻。
  順帶修正 lean0 的一個舊錯誤：樣式中的 `true`／`false` 被當成變數（`| X.a n false => …` 會吻合任何 Bool），以及 `!f x` 的剖析
  （現在跟 Lean 一樣是 `!(f x)`）。剩下的差異大多是排版器與記法，獨立成 v3.8，型別類別以後各版順延一號。

- 2026-12-15（v3.8）：印出。delaborator 改用 Lean 的 `Std.Format`（group／nest／fill，寬度 120），各語法類別照 Lean 是
  `fill(nest 2 …)`，括號用 `ppDedentIfGrouped`，右端開放的項（`fun`、`∀`、`if`、`have`）不在最右邊時加括號。從 `Init` 的 `.olean`
  讀四個環境擴充：`coeExt`（印 `↑x`／`⇑f`／`↥S`）、`structureExt`（結構實例 `{ x := a, … }`，含展平的父結構；有
  `pp_using_anonymous_constructor` 屬性的印 `⟨…⟩`）、`Match.Extension`（`match` 記法，模式取自 matcher 的型別）。新記法與
  unexpander：位元運算、`&&`／`||`／`^^`、`¬`／`!`／`-`／`~~~` 前綴、`<$>`、`•`、一般中綴表（`!=`、`⊆`、`∪`、`<+:`、`>>=`、`<|>`…）、
  `if then else`／`if h : c`、`xs[i]`／`xs[i]?`／`xs[i]!`、`∃`（合併巢狀）、`{ x // p }`、範圍 `a...=b`、`()`、`#[…]`、`h ▸ m`、字元字面值、
  `n#w`、`a⁻¹`、`have`／`let`。`pp.proofs` 的 `⋯`；尾端等於預設值的 optParam 引數省略，簽名印 `(x : T := d)`；綁定子命名照 Lean 的
  `getUnusedName`（衛生名稱印 `a✝`、`a✝¹`，簽名中與前面撞名的印 `n✝`，未用的 inst 綁定子印 `[T]`）；短名稱撞到區域變數時加 `_root_.`。
  抽樣從 889 升到 1738 條（96%），新增 `tests/check/notation.lean`（96 條，與真 Lean 逐字相同）。剩下的差異：簽名中的 autoParam
  （`:= by tac`）、`do` 記法、motive 回傳函式型別時的 `(motive := …)`、`{x | p}`、private 名稱、少數縮排。
  順帶修正編譯器的樣式比對錯誤：字面值群組沒有 `_` 的後備列，`(0, true) | _` 會吻合 `(0, false)`。新測試 `tests/io_lit_tuple_pat.lean`。

- 2026-12-16（v3.9）：Elab II，型別類別。從 `Init` 的 `.olean` 讀 `instanceExtension`（類別、優先序、synthOrder）、
  `defaultInstanceExtension` 與 `reducibilityCore`。合成照 Lean 的語意：目標的 outParam 與只出現在 outParam 的 universe 先換成新的
  metavariable，外層的 metavariable 唯讀（要指派就算「卡住」，等更多資訊再試），只展開 `@[reducible]`，`∀` 目標先 intro；
  instance 依優先序、後宣告的先試，深度優先回溯；區域 instance（含 `[inst : C α]` 綁定子）最先試。函式套用時的 `[..]` 參數
  先放進待解清單，每次套用後重試，最後依優先序套用預設 instance（`OfNat ?α n` → `Nat`、`OfScientific` → `Float`、`HAdd α α α`…）。
  運算子照 `Lean.Elab.Extra`：`binop%`／`binrel%`／`leftact%`／`rightact%`／`unop%` 的葉子先 elaborate，分析出最大型別再插入 `↑`；
  `binrel%` 的 `Prop` 遇到 `Bool` 期望型別時 `decide`。Coercion 照 `coerceSimple?`：合成 `CoeT α e β`，再把 `@[coe_decl]` 的投影展開
  （需要的投影化簡〔建構子上的 `.1`〕也加進 whnf）；型別裡還有未知 metavariable 時延後，用對區域變數抽象過的 metavariable 代替
  （instantiate 時 β 化簡，同 Lean 的 delayed assignment）。另外：自然數字面值的判等與 `Nat.add` 等運算、`max ?u ?v =?= 0`、
  引數用完時填入 optParam 預設值、型別標註 `(e : T)` 先用預設 instance 定下 `T` 的數字型別、整個式子是證明時不省略成 `⋯`。
  新語法：`if`（`ite`／`dite`）、`let`／`have`／`show … from`、`⟨…⟩`（依期望型別找唯一建構子）、`#[…]`、`xs[i]`（證明用區域假設）／
  `xs[i]!`／`xs[i]?`、`s!"…{x}"`、`∃ x : T,`、`1e3`／`1.5e-3`、`<$>`／`>>=`／`<<<`／`>>>`／`&&&`／`|||`／`^^^`、字元字面值、
  連續欄位記號 `xs.reverse.head!`。新的 `tests/check/elab.lean`（186 條，與真 Lean 逐字相同）。
  計畫調整：原 v3.9 的「`Init` 非 tactic 檔案產出 olean」需要宣告層級的 elaborate，獨立成 v3.10（Elab III），之後各版順延一號。
- 2026-12-16（v3.10）：Elab III，宣告。`def`／`theorem`／`abbrev`／`example` 的標頭與值一起 elaborate（期望型別往引數傳、
  instance 依 DiscrTree 鍵排序、`[inst : C α]` 用 macro scope 名稱），level metavariable 換成 `u_1`…，寫成 `defnInfo`／`thmInfo`
  （高度照 Lean 的 `getMaxHeight`，`abbrev` 是 `@[reducible]`），`LEAN0_OPTS="--check=LIB --elab-olean=M"` 寫出 `.olean`。
  `namespace`／`section`／`end`／`open`／`universe`／`variable`（只納入用到的 variable 與相關的 instance 參數），名稱依目前的
  namespace 解析與縮寫。`match`（多個判別式）與等式風格的 `def f : T | pats => rhs` 照 Lean 的 `Match.mkMatcher` 產生 matcher：
  pattern 先當成項 elaborate（變數與 `_` 是區域變數），正規化（`n+1` → `Nat.succ n`、`_` 依欄位命名），決策樹依序處理
  變數、自然數值展開、值（`dite`＋`Eq.ndrec_symm`）與建構子（`casesOn`，motive 照目前判別式的值）；判別式的型別裡的區域變數
  成為 matcher 的參數，universe 改名 `u_1`…，motive 是 `Prop` 時不加 universe（定理的 matcher 叫 `f.match_N_1`），相同的 matcher
  重用。分支右邊的期望型別是把判別式換成 pattern 的期望型別（`theorem zz (n : Nat) : n + 0 = n` 的分支是 `0 + 0 = 0`）。
  elaborator 補上遞迴子的 iota 化簡（`n + 0 =?= n` 經 `Nat.brecOn` 算得出來）與型別推導時的 β 化簡（`motive x` 的 motive 是 λ）。
  `∀ (a : Unit), p` 這種「定義域不是命題、本體是命題」的非依值 pi 照 Lean 印成 `∀`。新的 `tests/decl/`（basic、scope、match）
  與 `tools/decl_test.sh`：`#check` 與真 Lean 逐字相同，寫出的 olean 通過 `leanchecker`，用 `olean_cmp --all` 比對真 Lean 的每個常數。
  計畫調整：`instance`／`structure`／`inductive`／結構遞迴／`do` 移到新的 v3.11（Elab IV），之後各版順延一號。
- 2026-12-15（v3.11）：Elab IV 的範圍改為「型別宣告」。`inductive`／`structure` 在 elaborate 路徑裡交給 v3.4 的 kernel
  常數產生器，結果當成記憶體中的模組加進環境，之後的宣告可直接使用；另照真 Lean 產生全部輔助常數（`noConfusion` 家族的衛生
  universe 名稱、`ctorElimType` 的二分 `cond`、`_impl` 是 unsafe 的 opaque 等）。真 Lean `import` 時還需要環境擴充項目，照真 Lean 的
  編碼寫出：reducible／instance reducible、protected、`auxRecExt`、`sparseCasesOnExt`、`implementedBy`、`noConfusionExt`（regular／
  perCtor）、namespace、`SizeOf` instance 與 `sizeOf_spec`／`injEq` 的 simp 項目（DiscrTree 鍵）、matcher 資訊、inline、completion 黑名單、
  `classExtension`；依 `Name.quickLt` 排序。三個測試檔（共 233 個常數）的常數與擴充項目都和真 Lean 逐項相同，真 Lean `import` 後
  `simp`（含 `simp [Col.isRed]` 展開 matcher）、`cases`、`induction`、`injection`、`noConfusion` 都能用。`class` 的投影是 `[self : C α]`、
  沒有 sizeOf／inj。`instance` 照 `mkInstanceName` 取名（含 `_<模組>` 後綴與重名的 `_1`）、支援 `where`／`⟨…⟩`／`{ … }` 寫法與
  `(priority := n)`，寫出 instance 擴充項目（DiscrTree 鍵、synthOrder），型別裡的 `OfNat T 0` 照真 Lean 改用原始字面值；真 Lean `import` 後
  `decide`、`rfl` 與 `#synth` 都與匯入真 Lean 的 olean 相同。`namespace`／`section` 登記的 namespace、`abbrev` 的 inline 項目也補上。
  新測試 `tests/decl/types.lean`（221 個常數、421 筆擴充項目）與 `tests/decl/inst.lean`（55 個常數、89 筆），`tools/decl_test.sh` 用
  `tools/olean_ents.lean` 比對擴充項目。修正：`p.1⟩` 的詞法、結構欄位型別裡的箭頭綁定子名稱。還不支援 reflexive inductive。
  計畫調整：原本也放在 v3.11 的結構遞迴與 `do` 獨立成 v3.12（並加上 `deriving`），原 v3.12–v3.15 順延為 v3.13–v3.16；
  v4.x 另寫成 [roadmap4.x.md](roadmap4.x.md)。
- 2026-12-15（v3.12）：Elab V，遞迴與 `do`。結構遞迴照 `Lean.Elab.Structural`：找出遞減的參數，把遞迴呼叫換成 `below` 裡的投影，
  產生 `f._f`（`brecOn` 的 F）、`f`、`f._unsafe_rec`（`implemented_by` 用）與 `f._sunfold`，寫出 `recExt` 與 `eqnInfoExt`；
  autoImplicit、`def A.f` 的 namespace、matcher 的 level metavariable 也補上。level 照 Lean 的 `mkLevelMax'`／`normalize`／
  `isLevelDefEq` 化簡，`let` 照 `letToHave` 變成 `have`，match 改成 row-major 編譯。`do` 照 Lean 新的 do elaborator 寫成 CPS：
  join point（`__do_jp`）、`for`／`ForIn.forIn` 的 `ForInStep`、`mut` 變數的元組、`return`／`break`／`continue`、`(← e)` 提升；
  `Bind.bind` 的 β 照 `mkBindUnlessPure` 取自接續本體的型別。`match` 只列部分建構子時照 `mkSparseCasesOn` 產生
  `X._sparseCasesOn_N`（`Nat.hasNotBit` 的 catch-all），同檔重用。`deriving` 照 Lean 的 handler 產生命令文字再 elaborate：
  `BEq`（列舉用 `ctorIdx`，其餘 `match` 與 `&&`）、`Hashable`（`mixHash`）、`Repr`（`Repr.addAppParen`／`Format.bracket`）、
  `Inhabited`（依序試建構子，必要時加 `[Inhabited α]`），名稱照 `mkInstanceName`／`mkAuxFunName`。結構欄位預設值產生
  `S.f._default`（參數隱式、只帶用到的欄位、值 `id T e`、abbrev 提示），結構實例 `{ x := e }`／`{ s with … }`／`{ … : T }` 照 Lean
  展開預設值與投影（來源不是區域變數時先 `have __src`）。修正：`@C _ …` pattern 的參數位置不當 pattern 變數、namespace 裡的
  `inductive` 名稱、`I._sizeOf_inst` 登記成 instance、`noConfusionType` 的 universe 名稱用短名稱的雜湊。新測試
  `tests/decl/rec`、`do`、`sparse`、`deriving`（258 個常數、484 筆擴充項目）、`struct`，全部與真 Lean 相同。
  計畫調整：`DecidableEq`／`Ord` 的 deriving 需要 tactic（`decide`、`cases`），移到 v3.14–v3.15 的 tactic 之後。
- 2026-12-15（v3.13）：巨集與語法擴充。`infixl`／`infixr`／`infix`／`prefix`／`postfix`／`notation`、`syntax`＋`macro_rules`、`macro`
  （右手邊是 `` `(…) `` 樣板，`$x` 換成引數）。做法：宣告時記下「符號 → 佔位記號」，之後每個命令在詞法分析前把使用者符號
  （字串與註解以外、照 Lean 的最長比對與識別字邊界）換成 `⁅uL…⁆`（前置，帶節點優先序與其餘項目的形狀）、`⁅uT…⁆`（後置）、
  `⁅us…⁆`（其餘符號）；Pratt parser 依形狀剖析引數（照各自的優先序），elaborate 時把記法右手邊的參數換成引數。
  優先序照 Lean：`infixl:p` 是 `p`／`p`／`p+1`，`infixr` 是 `p`／`p+1`／`p`，`infix` 是 `p`／`p+1`／`p+1`；`notation` 沒寫時
  最後是符號用 `max`、否則 `lead`；`syntax`／`macro` 沒寫時 `lead`。照 Lean 產生 `ParserDescr`／`TrailingParserDescr` 常數
  （種類名稱照 `mkNameFromParserSyntax`：符號去空白、首字大寫，引數是 `_`，在 namespace 裡加前綴），與真 Lean 相同；
  右手邊是「常數套用到每個參數各一次」的記法照 Lean 登記 app unexpander，`#check` 用最後登記的記法印出，括號照優先序。
  還沒做：quotation 編譯出的 `_aux_M___macroRules_…`／`_aux_M___unexpand_…` 常數與 `parserExtension`／`macroAttribute`
  擴充項目（`tools/olean_cmp.lean` 另外計數，不算不同）、`$x` 以外的 antiquotation（`$[…]*`、`$x:ident`）、`term` 以外的語法類別、
  一個 `syntax` 對多個樣式。這些要執行 Lean 寫的 macro 程式，移到 v4.1。驗收標準原本寫的「`Init/Prelude.lean`、`Init/Core.lean`
  剖析與展開一致」也併入 v4.1（`Init/Core.lean` 的 macro 大多不是樣板形式）。新測試 `tests/decl/notation.lean`、`macro.lean`。
- 2026-12-15（v3.14）：Tactic I。`by` 剖析成 tactic 記號串（照欄位切出每個 tactic，`| …` 分支、`·` 區塊、`;`、`<;>`），目標是
  metavariable，`intro`／`have`／`rw … at h` 用延後指派（lambda、`have`、代換），全部做完再由內到外解開。證明項照 Lean：`rfl` 是
  `Eq.refl`／`Iff.rfl`／`HEq.refl`；`apply` 從參數個數差開始試，非相依的新目標在前；`constructor` 依序試建構子；`rw` 照
  `Lean.MVarId.rewrite`：規則的參數換成 metavariable，`kabstract`（前序、頭與引數個數相同、在 reducible 透明度下 defeq）、
  motive `fun _a => …`、`congrArg`，目標用 `Eq.mpr`（外面包 `id`），假設用 `Eq.mp` 換成新的區域變數，之後試 `with_reducible rfl`
  （語法相同、Nat 位移、同頭逐一比較引數、只有字面量的 Nat 算術）；`induction` 用 `Nat.recAux`／`T.rec`，`cases` 照 Lean 先一般化成
  `x = t → G` 再用 `T.casesOn`（Nat 是 `Nat.casesAuxOn`），每個分支 `Eq.ndrec` 把 `x` 代換回去（Prop 的主引數直接清掉）。
  defeq 補強：lazy delta 照 `ReducibilityHints` 的高度只展開較高的一邊、`proj` 的結構比較、`a + k =?= b + k`、卡住的遞迴子先把
  主引數化簡（`brecOn` 對齊）、欄位記號的型別是 metavariable 時先合成 instance；詞首的 `have`／`let` 照 `checkColGt` 切出值。
  新測試 `tests/decl/tactic.lean`：43 個定理（`add_comm`、`add_assoc`、`zero_mul`、`List.length_append`、`and_swap`…），
  與真 Lean 的證明項相同，`leanchecker` 通過。還沒做：`rw … at *`、`induction`／`cases` 的相依假設（revert）、有 index 的型別、
  `case`、`(xs ++ []).length` 這種 `binop%` 葉子型別含 metavariable 的情形。
- 2026-12-15（v3.15）：Tactic II。`decide`：合成 `Decidable p`，kernel 化簡到 `isTrue`，產生 `of_decide_eq_true`。`simp` 照
  `Lean.Meta.Simp` 的主迴圈：pre 重寫、pre simproc（`reduceIte`／`reduceDIte`）、`reduceStep`（含要展開的定義）、congruence、
  post 重寫、post simproc（Nat 的 `reduceAdd`／`Mul`／`Sub`／`Div`／`Mod`／`Pow`／`Succ`、字面量的 `<`／`≤`／`=` 用
  `eq_true_of_decide`）。全域 simp set 從 import 的 olean 讀出 `simpExtension` 的 DiscrTree 項目，依鍵查詢；交換律類引理
  （perm）只在 `acLt` 判定變小時才用（LPO，instance 引數略過，fvar 照 local context 的順序，`Name.lt` 照 Lean）。
  `rfl` 標記：import 的常數看 `Lean.defeqAttr`，本檔的定理看值是不是剛好 `:= rfl`（照 `MutualDef.lean` 的 `markDefEq`）。
  `simp at h`／`at *` 照 `simpGoal`：有證明用 `Eq.mp` 加 `assertHypotheses`，沒有證明直接換型別，結果是 `False` 用
  `False.elim` 關閉目標。`@[simp]` 屬性把定理加進本檔的 simp set 並寫進 olean；`simp [f]` 對非 reducible 的定義產生
  `f.eq_1`（`backwardDefeqAttr`）並在 `reduceStep` 展開。新測試 `tests/decl/simp.lean`、`simp2.lean`。`omega` 的證明項
  （`Lean.Elab.Tactic.Omega` 的線性組合證書）要逐字重現代價太高，移到 v4.2（Batteries 大量用到），屆時也考慮直接執行
  Lean 自己的實作（v4.1 的 metaprogram 執行）。還沒做：非等式的 `@[simp]` 定理（`_simp_1` 輔助引理）、遞迴或 `match`
  定義的 `simp [f]`、條件未定的 `ite` 自動 congruence、simp 的 bucket 快取（`simp.lean` 目前約 8 秒）。
- 2026-12-15（規劃調整）：v3.15 之後用 lean0 逐一 elaborate 真 `Init` 的 667 個檔案，185 個沒有錯誤；最多的錯誤是
  「無法產生 inductive 的常數」（67 個檔案）：v3.4 的 inductive 產生器只認得非依值的 `Ty` 與固定的幾個 `Init` 型別。
  因此原本的 v3.16（自舉）拆成三版：v3.16 依值 inductive、v3.17 `Init` 逐檔、v3.18 自舉。
- 2026-12-15（v3.16）：Elab VI，依值 inductive。新的產生器先把 `inductive`／`structure`／`class` 的參數、index 與建構子
  elaborate 成依值的型別（universe 參數照宣告順序，結果 universe 從欄位推斷），再照 `Lean.Meta.mkRecFor` 產生 recursor
  （rule、大消去判定、`Prop` 型別只消去到 `Prop`）。v3.11 的輔助常數產生器改成通用版：參數任意型別、universe 多型
  （層級照 Lean 的 `mkLevelMax'`／`mkLevelIMax'` 化簡），`noConfusion` 對參數逐一 `Eq.ndrec`（依賴的後續 binder 一起
  revert），`ctorElimType` 的 `PULift` 層級、`sizeOf` instance 只給型別建構子參數、`injEq` 對依賴前面欄位的欄位用
  `HEq`；新產生 `below`、`brecOn.go`、`brecOn`（`PProd` 右巢狀）與結構的 `_flat_ctor`。`casesOn` 與投影不再標成
  reducible（與 Lean 相同）。檔頭照 `module`／`prelude`／`import` 只載入 import 閉包。順便修好 C 後端的 `match` 錯誤：
  `[(v, w)]` 這種「_」列寫在 `(v, (t, l)) :: r` 之前時，舊的分組把「_」列接到建構子組的最後，長度 2 的串列會配到第二列；
  現在分組時保持由上到下的順序（新測試 `tests/io_match_order.lean`）。新測試 `tests/decl/dind.lean`：101 個常數與 185 筆
  擴充項目與真 Lean 相同。真 `Init` 逐檔：沒有錯誤的檔案 157 → 173，「無法產生 inductive」的檔案 90 → 0。還沒做：
  `structure … extends`（16 個檔案）、有 index 的型別只產生 `rec`／`casesOn`／`recOn`（缺 `noConfusion`、`inj`、`sizeOf`、
  `ctorIdx`、`below`），`Prop` 遞迴型別的 `below`，都移到 v3.17。
- 2026-12-15（v3.17）：Elab VII，structure 與 class。`structure … extends` 照 Lean 產生父結構的子物件欄位、`toParent`
  投影（多重繼承時重疊欄位攤平）、`_flat_ctor`、預設值（含父欄位的覆寫與 `_inherited_default`）與 structure instance
  的父欄位。elaborator 加上 implicit lambda、具名引數、明確 universe `f.{u}`、宣告的 universe 參數與 `<|`／`|>`／`|>.`。
  `outParam`：引數的期待型別照 `consumeTypeAnnotations` 去掉註記（`@&` binder 的數字字面量保留 `borrowed` mdata），class
  投影照 `Expr.inferImplicit` 決定哪些參數是隱式，結果 universe 照 `accLevel` 拆開 `max`／`imax`，輔助常數裡 recursor
  一族去掉註記、型別本身／建構子／投影／`ctorIdx`／`inj`／`sizeOf` 保留，`classExtension` 寫出 `outLevelParams`。
  其他：auto-bound 隱式引數的型別是 `_`、同一行的 `instance … where`、尾端 `fun` 當最後一個引數、`noConfusion` 證明裡
  revert 的假設移到 context 最後、`syntax (name := …)`。新測試 `tests/decl/outp.lean`、`tests/decl/syn.lean`。真
  `Init/Coe.lean` 的 155 個常數與真 Lean 相同；剩下的差異是模組系統：公開 olean 把沒有 `@[expose]` 的定義（記法的
  parser）變成 axiom，另外真 Lean 只登記 import 裡還沒有的 namespace。真 `Init` 逐檔沒有錯誤的檔案 173 → 181。
  計畫調整：80% 的目標這版達不到，`Init` 逐檔拆成 v3.17（structure／class）與 v3.18（模組系統、有 index 的型別的輔助
  常數、其餘錯誤類別），自舉順延為 v3.19。目前最多的錯誤：欄位記法無法解析、太多引數、還不支援的 tactic、
  `instance` 的值無法 elaborate、`theorem` 的 binder 語法。
- 2026-12-16（v3.18）：Init 逐檔 II。instance：錯誤訊息、`abbrev class` 展開成本體的 class、父 instance 合成、
  `[x : C]` 具名 instance binder、`Prop` 的 instance 寫成 theorem、重複 instance 去重；instance 參數在 `rec`／`casesOn`／
  `noConfusionType`／`sizeOf_spec`／`injEq` 保留 instImplicit，在 `noConfusion`／`inj`／`ctorIdx` 改成隱式，`_sizeOf_inst`
  照 Lean 處理。證明欄位：`noConfusion` 的每個建構子欄位數、`inj`／`injEq` 的等式都略過證明欄位，只有證明欄位的建構子
  不產生 `inj`；證明投影是 theorem。elaborator：`subst`、β 代換遇到鬆散變數時先提升（修好 `GetElem` 的 `h` 型別）、
  `@&` 借用標記（∀ 的 binder 型別保留 mdata，λ 拿掉）、`protected` 進 `protectedExt`、綁定子述詞 `∀ x ∈ s`／`∃ x < n`、
  `∉`、`p.1`／`p.2`、`f a ..`、λ 的 DiscrTree 鍵是 `other`、`_root_` 的 inductive／structure／def（namespace 內照樣解析
  短名）、namespace 內的 `deriving instance`、二元運算子的一側需要期待型別（`.zero`、`⟨⟩`）時先 elaborate 另一側。defeq：
  matcher、`casesOn`、`_sparseCasesOn` 的主引數是建構子時先 iota 化簡再比對（`Dyadic.Inv` 從逾時變成 0.6 秒）；不同名
  的常數頭不再比對引數；Nat 的二元運算在 whnf 與 defeq 直接算（`decide` 證 `2^16 < 2^32` 不再沿 `Nat.rec` 一元展開）；
  `?m := t` 指派原式而不是 whnfCore 過的式子（`rfl` 的隱式引數與真 Lean 相同）。新測試 `tests/decl/inst2`、`inst3`、`pf1`、
  `elab10`、`dv2`、`ns3`、`defeq2`。真 `Init` 逐檔：沒有錯誤的檔案 181 → 188，逾時 13 → 7，當機 4 → 1；因為原本逾時的
  檔案現在跑完，錯誤總行數反而增加（16805 → 19584）。計畫調整：80% 的目標再順延，v3.19 是 `Init` 逐檔 III（tactic、
  instance 的值、模組系統、剩下的逾時），自舉改為 v3.20。
- 2026-12-16（v3.19）：Init 逐檔 III。名稱：`protected` 宣告不能用短名解析（本檔與 olean 的 `protectedExt`），`export NS (a b)`。
  elaborator：Miller pattern（`?m x₁…xₙ =?= t` 指派 `fun xs => t`）、`imax ?u ?v =?= 1` 之類的 universe 約束延後到最後（`apply funext`
  可用）、參數預設值 `(x : T := v)`（型別是 `optParam`，定義本體看到去掉註記的型別，`#check @c` 照 Lean 加 `@`）、`show T from e`
  照 `elabShow`、`.c` 在期待型別找不到時先展開定義（`resolveDotName`）、期待型別傳播照 Lean 4.36（結果型別頭是 mvar 也傳）、
  `do` 的 bind 先不帶期待型別、失敗再帶上重試、`f do …` 尾隨引數、`for x in e do`／`unless c do` 的 `e`／`c` 不吃 `do`、
  `match d with | y => b` 展成 `let y := d; b`（`expandSimpleMatch`，不再多出 `match_1`）。simp：`simp [f (g _ _) (h _ _)]`、
  `simp [h.symm]` 這種套用式參數照 `abstractMVars` 把剩下的 mvar 抽成 `fun x_0 …` 再包一層，證明項與真 Lean 逐位元相同；全域
  simp 引理在載入時解碼一次（原本每一步都從 olean 重新解碼，約 25ms）；步數上限 1000。`Init/Data/Array/Range.lean` 從逾時變成
  7 秒。從 olean 載入的巨集範圍名稱（`a._@._internal._hyg.0`）寫出時保留原樣。自編譯在 8MB 堆疊下偶爾當機：`tlHasLetRec`
  改成尾遞迴，`bootstrap.sh` 放大堆疊。instance 搜尋記住每個目標的祖先目標，子目標跟祖先一樣就換下一個 instance（Miller pattern 之後 `ReflCmp compare`
  會經 `compareOn id` 繞回同一個目標、把步數用光，`Init/Data/Ord/UInt` 等三個檔案一度退步）。CI 修正（修在 v3.17、往前合併）：`io_gc_long` 固定 32MB 回收間隔；IR 後端的 `match`
  照順序比對，v3.16 的分組把「_」組放在建構子組前面會先吃掉後面的列（C 後端把「_」當預設所以沒事），現在「_」組排到最後；
  `match_order` 輸出多行，改成 `io_match_order`；v3.17 的 `#check Nat.add 1 2` 印成 `Nat.add ⋯ ⋯`（型別推導看穿 mdata，從 v3.18 移回）。新測試 `tests/decl/optp`、`elab11`、`simparg`。真 `Init` 逐檔：沒有錯誤 188 → 190，逾時維持 7、當機 1。
  還沒做的：依值 match（`Init/Control/Except.lean` 的 `match a, h with`、自動推廣、矛盾情形、`nomatch`）。計畫調整：v3.20 是依值
  match 與 `instance` 的值，v3.21 是 `Init` 逐檔 IV（`omega`、`simpa`、`macro_rules`、強制轉型、模組系統），自舉改為 v3.22。
- 2026-12-16（v3.20）：依值 match。有 index 的型別的 `casesOn` 照 Lean 的 `Cases.cases`：先 `generalizeIndices`（motive 是
  `fun as x => (h : is = as) → HEq v x → goal`，再套 `Eq.refl`／`HEq.refl`），每個分支用 `unifyEqs` 消去等式：`HEq` 先 `eq_of_heq`，
  一邊是區域變數就 `subst`（`Eq.ndrec`，依賴它的變數照順序 revert 進 motive），兩邊 defeq 就略過，Nat 位移用
  `Nat.Internal.elimOffset`，不同建構子用 `noConfusion_of_Nat … ctorIdx` 推出 `False.elim`，都不是就 whnf 再試（`n+1` 照 smart
  unfolding 是 `Nat.succ (Nat.add n 0)`）。matcher 的判別式型別抽掉前面的判別式；分支型別裡不可存取的 pattern 用 `mdata _inaccessible`
  標出。pattern：後面判別式的期待型別代入前面的 pattern；判別式精煉（`elabMatchAltViews`）：分支失敗時把判別式型別裡的 index
  區域變數加成新的判別式、pattern 是 `?n`，被決定就是不可存取的，否則成為名為 `n` 的 pattern 變數；最上層的 `_` 一樣先當
  metavariable；建構子 pattern 裡沒被決定的隱式引數成為 pattern 變數（名稱取建構子的綁定子名稱），pattern 變數依出現順序排；
  `rfl` pattern 展成 `@Eq.refl _ _`。`Vec.head`／`Vec.tail`／`Vec.map` 的 `match_1`、`match b, h with | _, rfl` 的 matcher 與證明都與真
  Lean 逐位元相同。另外：class 的 instance-implicit 欄位（`[inh : Inhabited α]`）沒給值時合成 instance、`e.f` 在 `f` 只有
  `[self : C]` 參數時把 `e` 當 `self` 傳、`‹t›`（`(by assumption : t)`）。新測試 `tests/decl/dmatch`、`tests/check/dmatch`。
  真 `Init` 逐檔：沒有錯誤 190 → 193，逾時 7 → 8（`Init/Data/Array/Lemmas` 在 v3.19 就要 58–68 秒，失敗的 match 多了精煉重試，變成約 81 秒；v3.21 處理）。還沒做的：有 index 的型別的結構遞迴（`Vec.map` 本體真 Lean 對 `Vec` 遞迴、lean0 改對 `n`）、
  同建構子的 injection、`match h with | rfl`（不寫 `b`）的自動精煉、`nomatch`／`nofun`、有 index 的型別的 `noConfusion`／`ctorIdx`／
  `sizeOf_spec` 等輔助常數；這些併入 v3.21。
- 2026-12-16（v3.21）：依值型別族。有 index 的型別（`Vec α n`、`Tm : Ty → Type`、`Fin2 : Nat → Type`）的輔助常數全部照 Lean 產生：
  結構遞迴與 `below`／`brecOn`／`brecOn.go`／`brecOn.eq`（index 是欄位本身時 `Eq.ndrec` 代入並 revert 依賴的欄位）、`ctorIdx`、
  `ctorElimType`／`ctorElim`／`C.elim`、`_sizeOf_1`／`_sizeOf_inst`／`sizeOf_spec`、`noConfusionType`（3 個以上建構子用
  `ctorIdx` 的線性形式）、`noConfusion`、`C.noConfusion`（只有含欄位的 index 才有等式；有這種 index 就用 `HEq`）、`inj`／`injEq`
  （出現在結果 index 裡的欄位兩邊共用，沒有其他欄位就不產生）；reflexive 欄位（`(Nat → Tm b)`）的 IH 是 `Π ys, motive (f ys)`，
  `sizeOf` 跳過它。依值 match：同建構子的 injection 用 `C.noConfusion`；判別式精煉照 `getIndexToInclude?` 找到 index 的子項
  （`P [3]` 的 `3`）；`match h with | rfl`（Lean 先 elaborate pattern，型別不符才精煉；lean0 以前把卡住的 coercion 當成成功）；
  不寫 `@` 時建構子的明確參數（`Eq.refl _` 的 `a`）也是不可存取的；`nomatch`／`nofun` 在空型別上產生
  `False.elim (motive x) (I.casesOn (fun _ => False) x)`。matcher 重用照 `Expr.eqv`（不比綁定子資訊，`(a b)` 與 `{a b}` 共用），
  別的 theorem 的 matcher 在另一個非同步環境裡，不重用。空型別的 `noConfusion` 走一般形式並有 `ctorIdx._impl`。olean 的環境
  擴充項目：index 型別的 `_sizeOf_inst` 鍵是 `I/(np+ni)`、`injEq`／`sizeOf_spec` 的 simp 鍵帶 index 的式子、`noConfusionExt` 的位置
  算進 index、`perCtor` 的欄位數包含 index 裡的欄位。新測試 `tests/decl/vec`、`tests/decl/match_eq`。真 `Init` 逐檔：沒有錯誤維持 193，逾時 8 → 9（`Init/Data/List/Lemmas` 單獨跑 58–61 秒，v3.20 也一樣，平行跑時超過 60 秒的門檻）。
  還沒做的：`nomatch` 的矛盾情形（`1 = 2`、`n < 0`、`Fin 0` 要 `noConfusion` 與 Nat 位移）、`.refl _` 這種點號建構子的參數位置；
  `omega`／`simpa`／模組系統移到 v3.22，自舉改為 v3.23。
- 2026-12-16（v3.22）：match 與矛盾。`nomatch`／`nofun` 與 `contradiction` 照 Lean 的 `contradictionCore` 的順序處理矛盾的假設（`¬ p` 與 `p`、`a ≠ a` 與 `¬ (a = a)`、不同建構子的等式用 `noConfusion_of_Nat`、`decide` 為假）；空 match、Decidable pattern、相依欄位的 revert。matcher 與 `_sparseCasesOn` 的名稱照 Lean 的 `DeclNameGenerator`：每個宣告共用一個編號，新 matcher 用掉 2、新 sparse 用掉 1、重用不用，theorem 本體是子產生器（`match_p_i`），別的 theorem 的子名稱看不到。`match` 照 `Meta.getFVarsToGeneralize` 自動推廣：型別依賴判別式的區域變數成為額外判別式（名稱保留），分支裡清掉。值 pattern 照 `caseValues`：`dite (x = v)` 加 `Eq.ndrec_symm`。標頭的 `addAutoBoundImplicits`：自動綁定變數型別裡的未知數變成 `{α}`、`{α_1}`。其他：巢狀 match 依欄位、第 0 欄的 `|`、`Bool` 當型別、instance 的分支值、欄位的 `private`、tactic `match`、`<|>`／`>>`、遞迴子 eta 展開、簽名裡名稱是關鍵字的綁定子不放進簽名、instance 鍵展開 `DecidableRel`。class 型別的 metavariable 指派先做型別檢查（`BEq.rfl (α := α)` 不再指派成 `instBEqOption`）。缺少情況的 match 在遞迴型別上試探 cases 最多 8 層（`Init/Data/Nat/Basic` 原本會無限展開）。新測試 `tests/decl/match2`。真 `Init` 逐檔：沒有錯誤 193 → 195，逾時 9 → 11（`String/Pattern/Char` 的 instance 搜尋變正確但變慢）。tactic `match` 產生的變數名稱與真 Lean 的 macro scope 不同，`omega`／`simpa`／模組系統移到 v3.23，自舉改為 v3.24。
- 2026-12-16（v3.23）：tactic 補齊。`simpa` 照 `Lean.Elab.Tactic.Simpa`（`using e` 用 `MVarId.note`，實例化時 beta 掉，不留 `have`）；`rw` 與 simp 引數接受 `↔`；`?_` 在 `fun`／match 分支之下做成 `?m x₁ … xₖ`（等同 Lean 的延遲指派）；`rcases`／`obtain`／`rintro` 照 RCases 直接 `casesOn`（motive 不一般化成等式）；`by_cases`、`let`、`replace`、`rename_i`、`intro ⟨…⟩`、`left`／`right`、`revert`、`generalize`（`kabstract` 加 `Eq.refl`）、`unfold`（非遞迴：`deltaExpand` 加 `id`）、`infer_instance`、`exists`、`suffices`、`funext`、`rwa`、`change`、`next`、`try`、`first`、`all_goals`、`repeat`、`( … )`、`{ … }`；`trivial` 照 macro_rules 的順序。simp 前處理：`@[simp]` 的 `↔`／`¬`／`≠`／`∧`／一般命題定理產生 `X._simp_k`（`propext`／`eq_false`／`eq_true`／`Bool.of_not_eq_true`），simp 引數產生 `decl._simp_1_k`（同值共用）；原本本檔的 `↔` simp 定理被忽略，現在照 Lean 使用（`Init/Data/Char/Lemmas` 等 10 個檔案原本會因此當掉，已修好）。match 的建構子欄位型別照 `instantiate` 做 beta（`∃ n, P n ∧ Q n` 的巢狀模式）。新測試 `tests/decl/tac3`、`tests/decl/tac4`。真 `Init` 逐檔：沒有錯誤 195 → 196，逾時 11 → 12。80% 的目標還很遠（最常見的缺口：`simp_all` 184、`omega` 143、`split` 126、`generalize` 以外的 `ext`／`dsimp`／遞迴 `unfold`），移到 v3.24，自舉改為 v3.25。
- 2026-12-16（v3.24）：Init 逐檔 VI。`simp_all` 照 `Lean.Meta.SimpAll`（假設輪流化簡、改過的假設用 `id` 包證明、最後重新 assert）；simp 進入 `→`／`∀`（`implies_congr`、`implies_congr_ctx`、`forall_congr`，參數照 `mkAppM` 做 eta 化簡）；假設當規則時照 `preprocess`（`fun xs => h xs`）；level 代換照 `mkLevelMax'`／`mkLevelIMax'`；defeq 不讓 metavariable 抓到跑出範圍的變數。`split` 照 `findSplit?`、`byCasesDec`、`simpIfTarget`（目標裡的 `if`／`dite`）。`rw [f]` 用 `f.eq_1`；讀 `.olean.private`（`import all` 才看得到的本體）。多型範圍記法。simp 化簡結構投影函式（`reduceProjFn?`），`simp [類別投影]` 在 `.instances` 透明度展開 instance（讀 `@[instance_reducible]`）。defeq 的結構 eta（`isDefEqEtaStruct`）。`.rec` 一律照 elabAsElim 從期待型別推 motive。`open A B` 依序解析、`open … in` 展開成匿名 section。投影函式（含證明欄位）用欄位記號排版，其他定理不用。GC 門檻改為存活量的兩倍（至少 64 MiB），自我編譯快約 12%（CI 效能門檻）。新測試 `tests/decl/tac5`、`tac6`、`tac7`、`range`、`simpproj`、`etarec`、`openin`；`init_sample` 門檻 1738 → 1739。真 `Init` 逐檔：沒有錯誤 196 → 198，錯誤數 16797 → 15080，逾時 13 → 22（往下跑得更遠的檔案超過 60 秒）。80% 的目標還遠：最常見的缺口是 instance 合成、遞迴定義的 `rw [f]`（方程式引理）、`omega`，新增 v3.25「Init 逐檔 VII」做這些，自舉改為 v3.26。
- 2026-12-16（v3.25）：Init 逐檔 VII。定理證明失敗但標頭 elaborate 成功時照 Lean 以 `sorryAx` 註冊，`rw` 把引數的 elaborate 錯誤往上傳（原本 796 個「rw：不是等式 Sort」其實是前面失敗的定理沒有註冊造成的連鎖錯誤）。結構遞迴與 `match` 定義的逐分支等式定理 `f.eq_i`：照 `Lean.Elab.Eqns`，綁定子是剩下的參數再加分支欄位，樣式是變數的判別式保留參數，`_` 欄位用建構子的欄位名稱，跟參數撞名加 `_k`，證明是 `Eq.refl`，放進 `backwardDefeqAttr`（simp 當 rfl 定理直接化簡）；`rw [f]` 依序試 `f.eq_1…f.eq_n`，`simp [f]` 換成這些定理；命令裡用到 `f.eq_i` 時才產生（保留名稱）。`let f (x : A) : B := v`／`have` 帶參數，let 變數的值在 whnf 時展開（zeta-delta）；`intros`；defeq 的證明無關；`scoped instance`／`local instance` 與 `priority := low`／`mid`／`high`（`open` 與 `namespace` 時啟用 olean 裡的 scoped instance）；`[∀ x, Decidable (p x)]` 這類函式型別的 instance 目標；`DecidablePred` instance 照展開後的類別建索引；`kabstract` 也比對 `∀`／`fun` 樣式。`elimMVarDeps`：型別依賴區域變數的 metavariable 改成 `?m' x`；型別類別合成時遇到唯讀的 `?m x` 先延後。自訂消去子（讀 `customEliminatorExt`）：`cases h` 對 `Decidable` 用 `Decidable.falseTrueCases`，照 `generalizeTargetsEq` 加 `h = a →` 等式假設。`rw` 之後的 rfl 檢查對 Nat 字面量算術直接求值（原本交給 defeq，`String.Pattern` 的大證明項會卡住）；whnf 補上 kernel 的 Nat 加速運算 `land`／`lor`／`xor`／`shiftLeft`／`shiftRight`／`gcd`／`log2`；指令迴圈改成尾遞迴。新測試 `tests/decl/v325a`、`v325b`、`v325c`、`tests/check/eqns`。真 `Init` 逐檔：沒有錯誤 198 → 201，錯誤數 15080 → 11361，逾時 22 → 33（不再連鎖報錯，檔案往下跑得更遠；改了 rfl 卡住後其中 9 個在 60 秒內跑完；`SInt/Lemmas` 原本就逾時，現在跑到深層 whnf 時堆疊溢位）。`omega`、`f.eq_def`／遞迴 `unfold`、重疊分支與 well-founded 的等式定理、`split` 的 `match`、`ext`、`dsimp` 移到新的 v3.26「Init 逐檔 VIII」，自舉改為 v3.27。
- 2026-12-16（v3.26）：Init 逐檔 VIII。`cases`／`induction`／`rcases`／`subst` 照 Meta 先 revert 依賴主變數的假設，做完再 intro；`axiom`（olean 寫出 `axiomInfo`）；`variable` 被明確參數遮蔽時不納入。Eq.rec 等 K 型遞迴子（`RecursorVal.k`）在主變數不是建構子時照 `toCtorWhenK` 補上建構子再化簡；`[DecidableEq α]` 這類要 whnf 才看得到類別的區域 instance；class／inductive 標頭剩下的 universe metavariable 照 `levelMVarToParam` 變成 `u_1`；只能消去到 Prop 的 `recOn` 不帶 motive universe；`.rec` 這類點記號在期待型別是函式型別時用它的結果型別。使用者記法：`notation "{" "}"` 這種單純括號不再登記成佔位符號（原本會蓋掉之後所有 `{α}` 綁定子）、`binop%`／`binrel%`／`unop%` 等巨集、種類名稱撞名時照 `mkUnusedBaseName` 加 `_1`、字串字面量與 `«»` 名稱裡不做符號替換。新記法 `⊕`、`⊕'`、`×'`、`~~~`、`~`（`List.Perm`）、`∅`、集合記法 `{a, b}`（`insert`／`singleton`，印出時還原）；`⟨[…]⟩`、`⟨.x⟩`、`@& T α`。函式欄位的 `sizeOf` 只在合成得到非預設的 `SizeOf` instance 時才算進去；`protected` 欄位；olean 寫出大於 2^63 的自然數字面量（mpz 物件）。新測試 `tests/decl/v326a`～`v326j`。真 `Init` 逐檔：沒有錯誤 201 → 204，逾時 33 → 27；兩次都跑完的 617 個檔案錯誤數 11203 → 10534（總錯誤數 11361 → 11743 是因為 8 個原本逾時的檔案現在跑完，`List/Perm`、`String/Slice` 解析得更遠反而逾時）；`Init/Core.lean` 錯誤 247 → 78。`omega`、`f.eq_def`／遞迴 `unfold`、等式定理的其餘情況、`split`、`ext`、`dsimp`、`fun_induction`、`fixedIndicesToParams`、`IndPredBelow`、`{x}` 歧義與 `{..}` 樣式移到新的 v3.27「Init 逐檔 IX」，自舉改為 v3.28。
- 2026-12-16（v3.27）：Init 逐檔 IX。語法：`fun |`／`λ |`、`.` 佔位（`(. → .)`）、`sorry`；內建中綴 `≈`、`⊆`、`⊂`、`⊇`、`⊃`。tactic：`sorry`／`admit`、`erw`、`haveI`／`letI`（代換，不留 `let_fun`）、`specialize`、`clear`、tactic `if`；`apply` 照 Lean 把項裡沒指派的 `_` 加成新目標（`newMVars ++ otherMVarIds`）。`match h : e with`（分支多一個 `h : e = 樣式`）與 `rfl` 樣式；`cases h` 兩邊 whnf 之後是區域變數時用 `subst`；`subst` 依賴等式本身時改用 `Eq.rec`。`induction`／`cases … using` 照 `getElimInfo`：motive 從結論的頭推、先當 metavariable（minor 的型別 beta 化簡）、主目標不一定在最後（`Quot.recOnSubsingleton`）、instance 引數在 motive 還沒定時合成不了就變成最後的目標；有 index 的 `induction`（motive 抽象 index，依賴的假設 revert）；`with` 的名字只給明確欄位（`useNamesForExplicitOnly`）；多個目標與帶引數的消去子先報錯。定義相等：`Quot.lift`／`Quot.ind` 化簡、`Nat.zero` 與字面量、結構 eta；頭是 metavariable 的引數先跳過、比完其他引數再回來（Lean 的延後）。具名引數不算點記號的位置；接收者的型別用 inferType（`instantiateBetaRevRange` 的 beta）；型別位置失敗時帶 `Sort ?u` 再試（`b.casesOn P Q`）；建構子綁定子遮蔽同名的 `variable`；class 的 `outParam` 參數當區域 instance；simp 前處理用 reducible 透明度（`Bool.lean` 原本卡住）；`[inst : BEq α]` 排版；`def … where` 用真正的建構子名稱。新測試 `tests/decl/v327a`～`v327d`，`tests/check` 新增 9 條 #check，`init_sample` 門檻 1739 → 1740。真 `Init` 逐檔：沒有錯誤 204 → 209，逾時 27 → 25；兩次都跑完的 641 個檔案錯誤數 12071 → 11383；`Init/Core.lean` 錯誤 78 → 15（剩下的：`fixedIndicesToParams`、`congr`、`▸` 的 revert 退路、強制轉型卡住、instance 的值）。v3.26 的 CI 自我編譯 1.682 秒剛好超過門檻 1.68 秒；本機同一台機器量 v3.25／v3.26／v3.27 都約 1.50 秒（約 53 µs／行），差別來自 CI 機器。`omega`、`f.eq_def`／遞迴 `unfold`、`split`、`ext`、`dsimp`、`congr`、`fixedIndicesToParams`、`IndPredBelow`、`unifyEqs` 移到新的 v3.28「Init 逐檔 X」，自舉改為 v3.29。
- 2026-12-17（v3.28）：Init 逐檔 X。剖析：`↦`（同 `=>`）、`bif c then t else e`（`cond`）、`↑e`（照 `coeNotation`：e 不帶期待型別 elaborate，再轉成期待型別）、`fun (a, b) =>`（括號裡有逗號就是樣式）、`fun {..} =>`；`fun` 樣式與巢狀 `fun |` 的變數名加上位置（原本內外層撞名，`Subsingleton (Decidable p)` 的強制轉型卡住）；tactic 區塊的結尾判斷認得 `a[i]`、`rw[…]`、`#[`；`where` 的欄位切塊把只有註解的行當空行（`CoeTail` 的 `thunkCoe`）；List 的 `<+:`／`<:+`／`<:+:`／`<+`。`congr`／`congr n` 照 `Lean.Meta.mkCongrSimp?` 與 `MVarId.congrN`：引數分成 fixed（結果型別或後面的引數依賴它、inst-implicit）、cast（證明）、eq，同餘引理是 λ 項（每個 eq 引數一層 `Eq.rec`，最裡面 `Eq.refl`，綁定子去掉 `outParam`），apply 之後的子目標先 reducible `rfl`、再 `assumption`、再遞迴分解、最後預設透明度 `rfl`（函式型別的等式留給 `ext`）；`Decidable` instance 引數（`subsingletonInst`）與頭不同的情況先用舊的 `congrFun`／`congr` 組法。`ext`／`ext1`／`ext x y`／`ext : n`：讀 `Lean.Meta.Ext.extExtension`，依目標型別的 DiscrTree 鍵（常數、arrow、other）找 `@[ext]` 定理，照優先序 apply，新目標用樣式 intro 再遞迴。`xs[k.val]`（`k : Fin n`）的索引證明 `Fin.isLt`；索引證明的 assumption 先找 reducible 相同的假設，完整 defeq 只對同一個關係的假設做（`a ≤ b` 對 `i < n` 會展開很久）；`simpa … using e` 照 Lean 只拿 `h` 和目標比較。使用者 instance 的 DiscrTree 鍵：隱式引數是 Sort（如 `cond` 的 `{α := Prop}`）時照 `isType` 用 `other`。instance 錯誤訊息帶上類別名稱。新測試 `tests/decl/v328a`、`v328b`（`congr` 的證明項與真 Lean 相同），`tests/check/elab` 新增 2 條 #check。真 `Init` 逐檔：沒有錯誤 209 → 210，逾時 25 → 26（新逾時的 `Option/Lemmas`、`Range/Polymorphic/NatLemmas` 單獨跑約 56～60 秒，在 60 秒門檻邊緣），段錯誤 3 → 0（三個原本段錯誤的檔案現在跑完）；兩次都跑完的 635 個檔案錯誤數 11117 → 10792；`Init/Core.lean` 錯誤 15 → 8（剩下的：`Thunk` 的強制轉型、`apply_eqRec`、`TransGen.trans` 的 `fixedIndicesToParams`、`Sigma`／`PSigma` 的 `DecidableEq`、`Squash` 的 `Subsingleton`，與兩個連鎖錯誤）。`Vector/Algebra` 現在剖析得到 `where` 裡的欄位，卻在 `simpa` 收尾的 defeq 逾時（失敗的 defeq 展開太深）。`omega`、`let rec`、`f.eq_def`／遞迴 `unfold`、`split`、`dsimp`、`fun_induction`、`conv`、`fixedIndicesToParams`、`IndPredBelow`、`unifyEqs` 與 defeq 的速度移到新的 v3.29「Init 逐檔 XI」，自舉改為 v3.30。
- 2026-12-17（v3.29）：Init 逐檔 XI。`omega` 照 `Lean.Elab.Tactic.Omega` 移植：問題的資料與運算（`IntList` 的 `combo`／`sdiv`／`gcd`、`Constraint` 的 `scale`／`combine`／`div`、`normalize?`／`positivize?`／`tidy?`）與 `Init.Omega` 的定義逐項相同，因為 kernel 以 `decide`／`rfl` 對照；等式消去（係數有 ±1 的直接代入，沒有的用 `bmod` 引進新 atom）、Fourier–Motzkin（優先不增加約束、其次精確消去）、析取分 case（第一支有新事實才分，否則丟掉）；每個事實記錄來歷（假設、`tidy`、`combine`、`combo`、`bmod`），找到矛盾後才組證明項（`not_sat'_of_isImpossible`、`combo_sat'` 等）。前端照 `addFact`／`pushNot`（Nat／Int／Fin 的 `=`、`≤`、`<`、`∣`、`¬`、`∧`、`∨`、`↔`、`→`、`∃`、Subtype）與 `asLinearCombo`（`+`、`-`、`*`（一邊是常數）、`/` 與 `%` 常數、`min`／`max`、`^`、Nat 轉型往內推、`Prod.fst`／`snd`、`Fin.val`，新 atom 帶來的事實：Nat 轉型非負、自然數減法的二分、`x / k` 的上下界、`x % k` 的範圍、`ite` 的析取）。`falseOrByContra`：intro、`Decidable.byContradiction`（合成不到 instance 用 `Classical.byContradiction`）、非 Prop 用 `False.elim`；開頭的 assumption 只比字面（Lean 用 reducible defeq，完整 defeq 在 `Int.DivMod.Lemmas` 太慢）。與 Lean 的差別：約束用串列（Lean 用 HashMap），消去順序不同，證明項不同但同樣通過 kernel；沒有包成 `_proof_1` 輔助定理。`xs[i]` 的索引證明在假設與 `Fin.isLt` 都不行時試 `omega`。新工具 `tools/kcheck.lean`：真 Lean 匯入 lean0 寫出的 .olean 記錄的模組，把每個 theorem／def 交給 kernel 的 `addDecl`，值裡有 `sorryAx`（lean0 推導失敗時寫的）也算失敗；`tools/kcheck_test.sh` 跑 `tests/kcheck/Omega`（16 個定理）與 `GetElem`，CI 的 ruolean 工作加上這一步。真 `Init` 逐檔：沒有錯誤 210 → 211，`omega` 的錯誤 439 → 129，兩次都跑完的 633 個檔案錯誤數 9876 → 9646；逾時 26 → 30（`Option/Lemmas` 跑完，`Array/Extract`、`Int/DivMod/Lemmas`、`List/Sort/Lemmas`、`Grind/Ring/FieldSolver` 逾時：抽樣顯示時間花在 omega 之後的 simp／whnf，單獨跑約 56～66 秒；`Nat/Gcd` 從記憶體不足變成逾時）；`Init/Core.lean` 錯誤仍是 8。`let rec`、`f.eq_def`／遞迴 `unfold`、`split`、`dsimp`、`fun_induction`、`conv`、`fixedIndicesToParams`、`IndPredBelow`、`unifyEqs` 與 defeq 的速度移到新的 v3.30「Init 逐檔 XII」，自舉改為 v3.31。
- 2026-12-17（v3.30）：Init 逐檔 XII。`let rec` 與 `where` 照 Lean 提升成輔助定義 `f.g`：本體裡用到的外層區域變數與 instance 參數依 `variable` 的納入規則變成參數（含 do 區塊、tactic 與 match 樣式的變數範圍），輔助定義之間的相依算兩輪，呼叫處換成 `f.g (x := x)`；`where` 支援 `@[attr]`、修飾字、樣式分支、同一行開始的子句；`termination_by`／`decreasing_by` 略過。剖析：`⁻¹`、`xs[i]'h`、`i#n`／`i#'h`、`letI`／`haveI`、`let (a, b) := v`、`show T by tac`、多樣式分支、do 裡匿名 `have`、欄位型別的 `(α := α)`。iota：主引數頭是定理時走 K（`Eq.ndrec_symm` 的 `rfl`）；只限 K，避免 `Nat.lcm_div` 卡住。真 `Init` 逐檔：沒有錯誤的檔案 211 → 226，錯誤 9465 → 9204；`String` 的 KMP 證明因為 `]'h` 能剖析後走進沒有快取的 defeq 而逾時，列入 v3.31。自舉改為 v3.32。
- 2026-12-17（v3.31）：Init 逐檔 XIII。iota 化簡把呼叫端算好的主引數 whnf 傳給 `qIotaFall`，不再重算（巢狀 `List.brecOn.go` 鏈原本每層多一倍，`String` 的 `ForwardSearcher` 從 150 秒逾時到 18 秒，`Nat.lcm_div` 31 → 17 秒）；`variable` 命令先把繫結型別裡用到、還沒宣告的小寫或希臘字母短名稱補成 `{x}`；`where` 結構實例欄位接受 `| p => e` 分支；二元關係一邊在沒有期望型別時失敗、另一邊乾淨時，先 elaborate 乾淨的一邊再用它的型別回頭試；`(e : T)` 裡的 `·` 只在 `e` 裡展開。`Init` 逐檔：無錯 226 → 231、逾時 36 → 25、共同 630 檔錯誤 9583 → 9409。defeq 快取等移到 v3.32，自舉改為 v3.33。
