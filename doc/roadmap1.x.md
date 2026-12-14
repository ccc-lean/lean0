# lean0 / lake0 v1.x 發展藍圖

本文件銜接 `doc/roadmap.md`：v1.0 已定版（單檔、自舉、子集 Lean 4 → C
編譯器）。v1.x 的定位是**工程強化**——讓 lean0 從「能自舉的示範」走向
「可用的工具」，並為 v2.0+（依值型別 elaborator、新 runtime、tactic、
完整 `Init` 建置）鋪路。

> 原則（沿用 roadmap.md 並加嚴）
>
> 1. 每一版都維持三階段自舉不動點與全部測試綠燈；新語法必須能被子集
>    本身表達（自舉涵蓋）。
> 2. 與真 Lean 的差異測試（`FULL=1`）為主要驗收手段。
> 3. 每版交付「小而完整」；計畫隨時可修正，但修正需記錄於本文件。
> 4. 優先序：正確性 > 語義一致性 > 模組化 > 效能 > 研究功能。

---

## 1. 現況（v1.0）與已知缺口

已具備：單檔自舉編譯器、35 功能測試 + 14 負面測試、prelude 函式庫
（List/Option/String/Nat/IO）、工具鏈（ci/bench/lake0/CLI 診斷）、
巢狀 pattern、多 scrutinee match、do（for/while/mut）、插值與轉義。

已知缺口（v1.x 的靶子）：

| 缺口 | 現況 | 影響 |
|---|---|---|
| 模組系統 | `import`/`namespace`/`open` 只跳過；單檔編譯 | 無法組織中大型程式；與真 Lean 語料脫節 |
| 錯誤診斷 | 無行號；parse 錯誤只有 `syntax error` | 除錯成本高 |
| Nat | 64 位整數，溢出靜默繞回 | 與真 Lean 數值語義分歧 |
| 記憶體 | `malloc` 不回收 | 長跑程式洩漏 |
| 字串 | 位元組導向，部分函式字元級 | 語義與真 Lean 不完全一致 |
| 效能 | 無回歸門檻 | 改動可能無感退化 |
| lake0 | 單主檔、無依賴/快取/測試命令 | 專案工作流原始 |

---

## 2. 版本總覽

| 版本 | 代號 | 主題 | 關鍵交付 | 粗估 |
|---|---|---|---|---|
| lean0 v1.1（已完成） | Modules I | `import` 語義 + lake0 多檔建置 | 多檔專案編譯執行 | M |
| lean0 v1.2（已完成） | Modules II | `namespace`/`open` 名稱解析 | 命名空間程式正確編譯 | L |
| lean0 v1.3（已完成） | Diagnostics | 行號與錯誤定位 | 錯誤含行號；負面測試訊息斷言 | M |
| lean0 v1.4（已完成） | Runtime I | 大數 Nat（word boxing + base-2^30 bignum） | 任意精度 Nat，與真 Lean 一致 | L |
| lean0 v1.5（已完成） | Runtime II | 記憶體管理 | arena + 記憶體統計；RC 延後 | L |
| lean0 v1.6（已完成） | Strings | Char/UTF-8 完整語義 | String 函式字元級一致 + splitOn 等 | M |
| lean0 v1.7（已完成） | Perf | 效能門檻與生成碼最佳化 | strConcat O(N) 拼接 + bench 門檻 | M |
| lake0 v0.2（已完成） | Build II | 依賴/快取/test | path 依賴、增量建置、`lake0 test` | M |
| lean0 v1.9（已完成） | RC | 盤點與凍結 | 覆蓋矩陣、文件同步、v1.9.x 凍結 | S |
| lean0 v2.0+ | Research | 研究級功能 | （見 `doc/roadmap2.x.md`） | XL |

排序理由：模組化（v1.1–v1.2）解鎖中大型程式與語料測試，先於 runtime
強化；診斷（v1.3）在模組化後立即受益（多檔錯誤定位）；大數（v1.4）與
記憶體（v1.5）是語義一致性的兩大缺口；字串（v1.6）與效能（v1.7）收尾。

---

## 3. 版本細節

### v1.1 — 模組系統 I：import 與多檔建置（已完成）

**實際交付**：

- lake0 從主模組沿 `import` 拓撲排序（依賴在前），循環 import 與缺模組
  報錯；跨模組 top-level 重名建置期檢查（發現 lean0 對重名宣告靜默
  接受，故此檢查為必要保護）；串接編譯（剝除 import 行）。
- `lake0 new` 升級雙模組樣板；新增 `examples/multi`（Util/List2/Main），
  輸出與真 Lean 手動串接版一致。
- 修正 bash 3.2 相容性：無關聯陣列改字串清單；全形括號併入變數名問題
  加花括號。

**目標**：一個執行檔由多個 `.lean` 組成。

- 語義：`import Foo` 由 lake0 解析（編譯器端維持跳過），建立模組依賴圖：
  拓撲排序、重複 import 去重、循環 import 報錯、模組名 ↔ 檔名映射
  （`Foo.lean` 於 `src/`）。
- 實作策略（兩階段）：
  - A（本版）：**串接**——依拓撲序串接原始碼（剝除 import 行）後單次
    編譯。約束：跨模組 top-level 名稱不得重複（lake0 建置期檢查）。
  - B（v1.2+ 視需要）：分檔編譯 + 跨模組 prototype 生成。
- lake0：`lake0 build` 編譯 src/ 全部模組（入口 `main` 欄位指定）；
  `lake0 new` 樣板加入第二模組。
- 驗收：`examples/multi`（三模組：util/list/main）建置執行，輸出與
  真 Lean 手動串接版一致；單檔行為完全不變；自舉不動點維持。
- 風險：串接的名稱衝突（以建置期重名檢查把關）；含 `main` 的模組唯一性。

### v1.2 — 模組系統 II：namespace/open 名稱解析（已完成）

**實際交付**：

- parseDecl 發出 `#ns:`/`#end`/`#open:` 標記（`end` 後為宣告關鍵字時
  不消耗名稱——修正 mutual-inductive `end` 誤吞）。
- `resolveNs` 兩段 pass：`nsCollect` 收集全名（funcD/inductiveD+ctors/
  structD+mk/classD；類別方法不收集以維持字典分派）、`nsRewrite` 前綴
  宣告並改寫引用與型別（rwNsE/rwNsSts/rwNsTy 執行緒化 locals）。
- 解析序：當前命名空間（內層優先）→ `open` 集合 → 全域。
- 新測試：`tests/namespace1.lean`（18）、`tests/namespace2.lean`（143，
  含參數遮蔽與嵌套命名空間）；自舉與既有 typeclass 測試不受影響。

**目標**：`namespace`/`open` 有真語義，帶命名空間的程式可編譯。

- 解析階段：新增 `resolveNs` pass（在 `expandAll` 之前）：
  - namespace 堆疊；宣告全名前綴（`def bar` 於 `namespace Foo` → `Foo.bar`）。
  - 引用改寫：unqualified 引用優先當前命名空間，其次全域；
    qualified 引用 `T.C` 若 `Foo.T.C` 存在則前綴。
  - `open Foo` 記錄別名集合；`end` 配對堆疊。
- 約束：先不與 typeclass 字典/方法解析互動（字典名稱已帶前綴者除外）。
- 驗收：namespace + open + 跨命名空間引用的正面測試（與真 Lean 行為
  一致）；現有測試（`section Demo` 等）不受影響；自舉不動點維持。
- 風險：與字典傳遞、method 呼叫的交錯；以「簡單情況先行」控制爆炸半徑。

### v1.3 — 診斷：位置資訊（已完成）

**實際交付**：

- 位置編碼 `行*2^20 + 欄*2 + first`：`lexAt` 執行緒化行數（換行/註解/
  跨行字串以 `countNL` 計數），`posCol`/`posFirst`/`splitGo` 同步改。
- `parseProgram` 攔截 `errD` 發出 `#err:<行>` 標記；截斷型失敗（rest =
  TL.nil）於 `parseProgramDR` 發 `#err:?`；`compileDL` 輸出
  `#error syntax error (行 N)`（扣除 prelude 偏移 +1 轉人類行號）。
- 修復過程中發現並記錄 `compileP` 潛在限制：structure scrutinee 混用
  建構子+變數 pattern 時巢狀子 match 缺 fallback（lean0 自身已規避）。
- 負面測試新增 `parse_err`（15 項）；自舉不動點維持。

**目標**：錯誤訊息可定位。

- 詞法：`layoutPos` 編碼加入行號（`lexAt` 執行緒化行數），`posCol`/
  `posFirst`/`splitGo` 同步改編碼（`行*2^20 + 欄*2 + first`）。
- 錯誤：`checkFn`/parse 錯誤至少帶「宣告名 + 行號」；`--parse` 顯示
  `errD` 位置。
- 負面測試升級：可斷言訊息子字串（如 `重複的參數`、行號）。
- 驗收：全部 `unit/neg` 錯誤含位置；bootstrap 全綠；直譯與原生編譯
  輸出一致（不動點）。
- 風險：位置編碼改動觸碰 layout（`splitGo`/do 區塊）；以回歸測試保護。

### v1.4 — Runtime I：大數 Nat（已完成）

**實際交付**（計畫修訂：中途一度降級為「BigInt 函式庫」，最終仍以 runtime
級大數交付——word boxing 方案證實可行）：

- V 標記：低位 = 1 為 int63 小整數（`rt_small`/`rt_getS`/`rt_isS`）；
  堆上 bignum 以 base-2^30 limbs（`Big`）表示；`V == 0` 即 Nat 0。
- 生成碼算術/比較全面改走 `rt_n*` helpers（small fast path 以
  `__builtin_*_overflow` 偵測溢出升級 bignum）；`&&`/`||` 短路且產出
  tagged Bool；`if` 條件直接以 C 真值（false = 0）。
- 修復：`rt_toBig` 缺第三 limb（≥2^60 截斷）；`normLE` else 分支重複
  求值致 O(2^n)（let 綁定一次求值）。
- bench：stage2 編譯 lean0 0.47s → 0.64s（<1s 門檻維持）；bootstrap
  44s。`tests/bignum.lean`（255，2^100/fib 100/fact 25/大數 %·/）與
  真 Lean 一致；`termination_by`/`decreasing_by` 支援由本測試驅動。

**目標**：Nat 與真 Lean 數值語義一致（任意精度）。

- C 端：小整數 fast path（tagged int64），超出即 heap bignum；
  `rt_natEq/rt_nsub/rt_ndiv/rt_nmod/rt_natToStr` 重寫。
- 編譯器自身大量用 Nat（長度/位置/雜湊），fast path 必須維持效能：
  bench 門檻「stage2 編譯 lean0 自身 < 1s」。
- 驗收：`fib 100`、`2^100`、`100!` 與真 Lean `#eval` 一致；現有測試
  全綠；bench 無 >10% 回歸。
- 風險：效能回歸——先量測現況（bench）再實作；實作後以門檻把關。
  決策點：自製 bignum 或捆綁 libtommath（見 roadmap.md 待決策 6）。

### v1.5 — Runtime II：記憶體管理（已完成）

**實際交付**（採方案 A：arena；RC 延後）：

- 新增 bump allocator `rt_alloc`：16-byte 對齊、單一區塊至少 4 MiB、
  容量以 2 的冪次成長；區塊滿即配置新區塊並重設位移，舊區塊保留
  （既有指標仍有效），程式結束由 OS 一次回收。
- 所有 `Str`／`Node`／`Big` 改走 `rt_alloc`；`rt_natToStr` 的暫存
  buffer 仍以 `malloc`／`free` 配對，避免短命配置在 arena 中累積。
- `rt_memstat` 與環境變數 `LEAN0_MEM=1`：driver 於 `atexit` 印出
  `[lean0-mem] total=<累計位元組> chunks=<區塊數>`；不設變數則零輸出。
- `bootstrap.sh` 新增步驟 [3b]：驗證 fib 與「編譯 lean0 自身」皆輸出統計。
- 實測：fib 5.8 MB／2 區塊；編譯 lean0 約 696 MB／168 區塊；
  stage2 編譯 lean0 0.67 s（<1 s 門檻維持）。
- 已知取捨：arena 無生命周期資訊，不回收短命暫存；長跑迴圈的配置量
  仍會成長（與 v1.4 的純 `malloc` 不回收相同），真解為方案 B（RC）。

**目標**：長跑程式不洩漏。

- 方案 A（先做）：**arena/region**——一次配置、程式結束釋放；適合
  CLI 批處理語義。改動小、無效能損耗。
- 方案 B：**引用計數**——Node 加計數，clo/node/str 統一釋放；
  需驗證閉包捕獲是否成環（成環則需弱引用或接受洩漏）。
- 驗收：記憶體計數器（自製 rt 統計）顯示 fib/編譯 lean0 的配置量
  有界；方案 B 時長跑 RSS 穩定。
- 風險：RC 效能開銷（每一賦值計數）；arena 與 Lean 語義不同但對
  命令列工具可接受——決策點記錄於本文件。

### v1.6 — 字串與 Char（已完成，對齊 Lean 4.36 API）

**實際交付**：

- 新增 UTF-8 解碼 `utf8Decode`／`strCharAt`（以 `utf8Seek` 定位字元起點，
  支援 1–4 byte 碼點）。
- 新增字元級函式：`String.toList`（`List Nat`，Char 視為 Nat）、
  `String.foldl`、`String.map`、`String.splitOn`、`String.join`、
  `String.intercalate`、`String.isEmpty`、`String.endsWith`、
  `String.isPrefixOf`、`String.toUpper`／`toLower`（ASCII）、
  `String.capitalize`。
- 新測試 `tests/prelude_string2.lean`（11 項，含 `αβγ` 多位元組），
  與真 Lean `#eval` 逐項比對（2047）；自舉不動點維持。
- 修訂：`String.rev` 不存在於 Lean 4.36，等價於
  `String.join (List.reverse (String.toList s))`；`dropRight`／`takeRight`／
  `trim` 於 4.36 已移除（4.12 為 `String.Slice` API），暫不提供以維持
  差異測試可比。
- 工具鏈：CI 與 README 的 stage0 Lean 版本由 4.12.0 升為 4.36.0。

**目標**：字串語義與真 Lean 對齊。

- `String.split`/`splitOn`、`String.rev`、`String.map`、`String.dropRight`/
  `takeRight`、`String.trim`（字元級，`utf8Seek`/`utf8Count` 為基礎）。
- `String.push`/`foldl` 與多位元組輸出（IO 層 UTF-8 驗證）。
- 驗收：每個函式與真 Lean `#eval` 比對（含 αβγ 多位元組案例）。

### v1.7 — 效能門檻與生成碼（已完成）

**實際交付**：

- 新增內建 `strConcat : List String → String`（C 端 `rt_strConcat`）：先
  掃一遍算總長、再一次配置並複製，O(總長)；codegen 的 `genCtorsAll`／
  `genProtosAll`／`genFnsAll` 改為先建 `List String` 再一次串接，取代
  逐段 `++` 的二次複製。
- `rt_strCat` 空字串短路（`a` 或 `b` 為空時直接回傳另一方），減少 codegen
  大量「空結果 ++ 尾段」的複製。
- 實測：stage2 編譯 lean0 約 0.67 s、fib 約 7 ms（未退化）；編譯 lean0 的
  累計配置量由約 696 MB 降至約 589 MB，峰值 RSS 約 701 MB → 354 MB。
- 門檻制度：`tools/bench.sh --check`（預設重複 3 次）以預算把關——fib
  ≤ 0.10 s、lean0 自身 ≤ 1.50 s（`BENCH_MAX_FIB`／`BENCH_MAX_LEAN0`
  可覆寫）；`tools/ci.sh` 第 3 步改跑此檢查。README 記錄實測值。
- 未採：自尾遞迴→C 迴圈、match 跳躍表、`rt_apply` 特化（cc -O2 已處理
  常見尾呼叫；留待有數據驅動需求時再評估）。

**目標**：效能可回歸防護，並擇優落地 1–2 項最佳化。

- 制度：bench 結果（stage2 編譯 lean0 自身、fib 執行）記錄於 README，
  回歸 >10% 阻擋合併。
- 候選（擇優）：自尾遞迴 → C 迴圈；match 多 arm → 跳躍表；
  `rt_apply` 熱路徑特化；cc 旗標檢討（-O2 現況）。
- 驗收：門檻入 CI（`tools/ci.sh` 加 bench 比對）；自舉不動點維持。

### lake0 v0.2 — 依賴、快取與測試（已完成）

- `lakefile.toml` 新增 `deps = [...]`（path 依賴）；模組解析先查本專案
  `src/`，再依序查各依賴的 `src/`；支援 `Foo.Bar` → `Foo/Bar.lean`。
- 建置快取：以「串接內容 + 編譯器 cksum」為鍵（`build/.key.<name>`），
  未變更時跳過 native 編譯與 `cc` 鏈結。
- `lake0 test`：編譯並執行 `tests/*.lean`（可 import 專案/依賴模組），
  有 `tests/expected/<name>.out` 時逐字比對，統計通過/失敗並以退出碼回報。
- `lake0 new` 產生 `src/Util.lean`、`src/Main.lean`、`tests/Smoke.lean`
  與黃金檔（配合 v1.1 多模組）。
- 範例：`examples/multi` 依賴 `examples/lib`；`examples/demo`、`examples/multi`
  皆有 `tests/`；`tools/ci.sh` 第 2 步驗證建置、快取命中、test 與路徑依賴。
- 驗收：修改單一模組僅重建受影響產物（串接模式下為「全重建但快取
  C 與鏈結」）；`lake0 test` 於 examples 運作。

### v1.9 — RC：盤點與凍結（已完成）

- 語法覆蓋矩陣（支援/部分/跳過）入 `doc/lang.md` §6；`doc/lang.md` §4
  prelude 清單補上 v1.6 的 String API 與 v1.7 的 `strConcat`；§5 修正
  過時描述（namespace 解析、lake0 多模組）。
- 負面測試補齊：新增 `unit/neg/type_arith.lean`（Nat 與 String 混算）、
  `unit/neg/mut_outside_do.lean`（`let mut` 在 do 外）、
  `unit/neg/bad_field.lean`（非結構體欄位存取）；共 19 項，
  lean0 與真 Lean 皆拒絕（`FULL=1` 驗證）。
- README「已知限制」改寫以符合現況（型別檢查、閉包/字典、v1.7 拼接
  最佳化已列入）；`--version` 更新為 `lean0 v1.9`。
- 版本凍結 v1.9.x：僅收 bug 修復；新特性移至下一輪 roadmap。
- 驗收：`FULL=1 ./bootstrap.sh` 與 `tools/ci.sh` 全綠；文件與實作一致抽查
  （`doc/lang.md` §6 矩陣逐項對照測試與 prelude 實作）。

---

## 4. 跨版本基礎工程（每一版都要）

- 三階段自舉不動點；`FULL=1` 差異測試；`tools/ci.sh` 綠燈。
- 每版：正面測試（與真 Lean 比對）+ 至少一項負面測試 + 文件同步
  （README 變更節、`doc/lang.md` 若涉語法）。
- bench 記錄（v1.7 起為門檻）。

## 5. 風險與對策

| 風險 | 影響 | 對策 |
|---|---|---|
| namespace 解析與字典/method 交錯 | 名稱錯綁 | 簡單情況先行；以真 Lean 比對測試保護 |
| 大數/RC 效能回歸 | 編譯器自舉變慢 | fast path + bench 門檻；已實測 +36%（0.47→0.64s，<1s 門檻維持） |
| 串接模組名稱衝突 | 靜默錯誤 | lake0 建置期重名檢查（改為錯誤而非警告） |
| 位置編碼改動破壞 layout | do/match 續行退化 | layout 回歸測試先行（`layout*.lean`） |
| 直譯器偶發非確定性（曾觀察一次） | 假陽性/假陰性 | CI 重跑策略；必要時以 stage2 複核 |
| compileP 對 structure scrutinee 混用建構子+變數 pattern 缺 fallback | 靜默垃圾值 | **v2.0 已修復**（矩陣展開把 `_` 列下推至各建構子組；`tests/struct_fallback.lean`）|
| arena 不回收短命暫存 | 長跑迴圈配置量仍成長 | 已記錄；方案 B（RC／region reset）於後續版本評估 |

## 6. 決策點

1. v1.1 串接（A）何時升級分檔（B）——當重名檢查成為負擔或編譯時間
   超門檻。
2. v1.4 大數：自製 vs libtommath。
3. v1.5 記憶體：已先採 arena（方案 A）；RC（方案 B）延後，屆時再定
   是否需要 cycle collector。
4. v1.6 Char 是否升為一等型別（影響 pattern/codegen）。

## 7. 非目標（v1.x 範圍外）

- 依值型別、elaborator、tactic（v2.0+，見 `doc/roadmap2.x.md`）。
- 多執行緒、`Task` 語意；Windows 原生支援。
- 與真 Lean 位元級 ABI 相容；olean0 二進位格式（分檔編譯落地後再議）。
