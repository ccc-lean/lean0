# lean0 / lake0 v2.x 發展藍圖

本文件銜接 `doc/roadmap1.x.md`（v1.9 已凍結）與 `doc/roadmap.md` 的 v2.0+
長期目標（依值型別 elaborator、kernel、新 runtime、tactic、完整 `Init`
建置）。v2.x 的定位：**研究級自舉平台**——先用工程手段補齊結構地基
（分檔編譯、IR、RC、FFI），再啟動研究級功能（依值型別、kernel、
tactic），全程維持自舉不動點。

> 原則（沿用 roadmap1.x 並加嚴）
>
> 1. 每一版都維持三階段自舉不動點與全部測試綠燈；「解釋執行與原生
>    編譯逐位元一致」是 v2.x 所有新表示（IR／分檔／RC）的先決條件。
> 2. 與真 Lean 的差異測試（`FULL=1`）為主要驗收手段。
> 3. 每版交付「小而完整」；計畫隨時可修正，但修正需記錄於本文件。
> 4. 優先序：正確性 > 語義一致性 > 模組化 > 效能 > 研究功能。
> 5. 研究級功能（依值型別／kernel／tactic）以獨立 pass／旗標落地
>    （如 `--elab`、`--check`），主線編譯路徑不受影響，可隨時關閉。

---

## 1. 現況（v1.9 凍結）與已知缺口

已具備：單檔自舉編譯器（lean0.lean 約 3.6k 行）、40 功能測試（含 8 個
IO 逐位元比對）+ 19 負面測試、prelude（List/Option/String/Nat/IO）、
大數 Nat（int63 + bignum）、arena 配置與記憶體統計、UTF-8 字元級字串、
namespace/open 名稱解析、行號診斷、lake0 v0.2（path 依賴、增量快取、
`lake0 test`）、bench 效能門檻（`tools/bench.sh --check`）。

已知缺口（v2.x 的靶子）：

| 缺口 | 現況 | 影響 |
|---|---|---|
| 模組系統 | lake0 串接編譯；重名靠建置期檢查 | 無法分開編譯；編譯時間隨規模線性；olean0 無從落地 |
| 中間表示 | AST 直接生成 C | 尾遞迴靠 cc -O2；match 逐 arm 比較；最佳化空間受限 |
| 記憶體 | arena 不回收（RC 兩度延後）→ v2.2 保守式 GC 已解決 | 長跑程式配置量持續成長 |
| 資料型別 | ~~無 Array~~ → v2.3 持久向量 Array；仍缺 ByteArray/UInt*/Float | 表達力與語料相容性不足 |
| FFI | 無 | 無法繫結 C 函式庫；生態封閉 |
| 型別系統 | 單態推斷 + 單參數型別類 | 無依值型別/universe/kernel；研究目標未啟動 |
| 正確性債 | compileP fallback（v2.0 已修）；**剖析失敗時常靜默產生錯誤程式碼**（v2.3 修掉 do 區塊結尾 match、迴圈內條件賦值、巢狀迴圈外層變數三例；v2.5 盤點後各種語法錯誤都已報錯，另修巢狀樣式欄位互相覆寫） | 已處理 |

---

## 2. 版本總覽

| 版本 | 代號 | 主題 | 關鍵交付 | 粗估 |
|---|---|---|---|---|
| lean0 v2.0 ✅ | Modules III | 分檔編譯 | 每模組獨立 C + 文字介面 `.i0`；compileP fallback 修復；lake0 分檔建置 | L |
| lean0 v2.1 ✅ | IR | Typed IR 與降階 | 語句式 IR；自尾遞迴→迴圈；`rt_ap0..3` 特化；無 GNU 語句運算式 | L |
| lean0 v2.2 ✅ | Runtime III | 記憶體回收（改為保守式 GC） | 長跑堆積有界；`LEAN0_GC=0` 退回 arena；型別推斷 O(log n) 替換表 | L |
| lean0 v2.3 ✅ | Data I | Array 與點記法 | 持久向量 `Array`、`a[i]!`/`a[i]?`、`#[..]`；`x.f` 依型別派送；do 區塊 if／提前 return 修正 | M |
| lean0 v2.4 ✅ | Data II | 數值型別與型別導向派送 | `UInt8/16/32/64`、`Float`；數字字面值多型；`++`/`==`/`toString` 依型別派送；structure 字面值 `{ x := .. }` | M |
| lean0 v2.5 ✅ | Lang I | `Int`、`Char`、匿名建構子、點記法鏈 | `Int`（Euclid 除法、大整數）；`Char` 獨立型別；`⟨a, b⟩`（運算式／樣式／let）；`a.f.g`、`"s".f`；全域函式當值與部分套用 | M |
| lean0 v2.6 ✅ | Lang II | 真 Lean 慣用寫法 | 前置點建構子 `.c`、建構子箭頭簽名、方程式風格定義、`n+k` 樣式；帶參數 structure、`Prod`／`(a, b)`／`α × β`；`(· + 1)`、`fun (x : T)`、樣式 lambda；Nat→Int 自動轉型 | M |
| lean0 v2.7 ✅ | Data III & FFI | `ByteArray`、二進位 IO、`@[extern]` | `ByteArray`、`IO.FS.readBinFile/writeBinFile`；`@[extern "c"]` 繫結 C 函式（`lean0_ffi.h`、lake0 `csrc`）；管線 `|>`／`<|`／`|>.`；`IO.println` 接受任意 ToString 值 | M |
| lean0 v2.8 ✅ | Speed | 編譯器效能 | 全域宣告雜湊索引、名稱解析雜湊、Nat 快速路徑 inline、字串繩；自編譯 0.88s → 0.20s；`^` 運算子；Nat 乘法溢位修正 | M |
| lake0 v0.3 ✅ | Packages | git 依賴、manifest | Lake 寫法的 `[[require]]`（path／git／rev／subDir）、遞迴依賴、`lake-manifest.json` 鎖定、`lake0 update`／`deps`；依賴的 `csrc` | M |
| lean0 v2.9 ✅ | Corpus I | 真實程式語料 | 8 支真 Lean 風格語料全過：`Except`／`throw`／型別導向 `pure`／`←`（Option、Except）；`deriving BEq`；`instance : C T := ⟨…⟩`；型別類別方法 `C.m`；do 區塊 `match`、`if let`、`(a, b) := …`；項層級 `let` 換行；`{ x := 1 : T }` | M |
| lean0 v2.10 ✅ | Lang III | 常用語法與 prelude 補齊 | `let rec`、`abbrev`、`def main (args : List String)`、迴圈 `break`／`continue`、`(f x) y`；排序、`max?`／`min?`、`trimAscii`、`splitToList`、`xs[i]!`（List）、`IO.getEnv`；namespace 後的語法錯誤不再被吞掉 | M |
| lean0 v2.11 ✅ | RC | 盤點與凍結 | 覆蓋矩陣更新、文件同步、v2.11.x 凍結 | S |
| lean0 v3.x | Lean-compat | 輸出 `.olean`、銜接 ruolean、走向 Lean 自舉與 Mathlib | 見 `doc/roadmap3.x.md` | XXL |

（v2.2 起「引用計數」改為保守式 GC，理由見 v2.2 節。v2.3 起計畫修正：
原 v2.4–v2.6 的研究項目（universe/metavariable、kernel、tactic）併入 v3.x，
因為使用者的長期目標是讓 lean0 產出真 Lean 能讀的 `.olean`，研究期必須直接
對齊 Lean 4 的 `Expr`／kernel 而不是自建一套；v2.x 剩下的版本專注在
「讓 lean0 能編譯更多真實 Lean 程式碼」與編譯器效能。v2.6 起再修正：
真實 Lean 程式碼大量使用 `.leaf`、方程式風格定義、`(a, b)` 與帶參數的
structure，這些比 FFI 更常擋住語料，所以 v2.6 改做 Lang II，ByteArray/FFI
移到 v2.7，效能移到 v2.8。）

排序理由：分檔編譯（v2.0）解鎖介面檔與 lake0 套件化，且是編譯時間
規模化的前提，故居首；IR（v2.1）先於 RC（v2.2），因為釋放點的安插
需要 IR 的生命週期資訊，物件模型一次定好避免二次翻修；資料型別與
FFI（v2.3–v2.5）依賴 IR 的表示層；v2.6 的效能工作放在語言面補齊之後，
避免最佳化被新語法打掉。研究級工作（依值型別、kernel、tactic、`.olean`）
全部移到 v3.x。lake0 v0.3 與 lean0 v2.4–v2.6 可並行。

---

## 3. 版本細節

### v2.0 — 分檔編譯（Modules III）【已完成】

**實際交付**：`compile (src deps opts)` 以 `LEAN0_OPTS` 分 `--prelude`/
`--interface`/`--module` 三模式（預設空值＝舊單檔路徑，輸出逐位元不變）；
`.i0` 為文字介面（`def`/`inductive` 簽名，body `:= 0`）；驅動程式以
`argv[argc-2]` 讀依賴、`argv[argc-1]` 讀原始碼；lake0 逐模組產 `.i0`/`.c`、
prelude 一次、最後一次 link（每模組增量快取，`--concat` 保留舊路徑）；
compileP 以矩陣展開修復 structure scrutinee 混用 pattern 的 fallback
（`tests/struct_fallback.lean` 回歸）。跨模組**重名仍受限**（未解除，
由 lake0 建置期拒絕）、跨模組型別類別不支援（loud link error）。

**目標**：一個執行檔由多個模組各自編譯、最後鏈結；串接限制解除。

- 編譯器端：新增逐模組模式（`--module <名>`）：輸出該模組的 C（函式
  定義 + 對外符號）與**介面檔** `.i0`（匯出宣告的名稱、型別、ctor
  參數數、欄位表）。跨模組呼叫以 extern 原型引用，連結期合併。
- 介面格式先取**文字型 `.i0`**（可 diff、可手改調試）；二進位 olean0
  延後至 lake0 v0.3 視需要再定（決策點 1）。
- 符號命名沿用 `_xHH` 編碼；跨模組重名檢查移入編譯器（lake0 的建置期
  檢查降級為快速失敗提示）。
- 正確性債：修復 compileP 對 structure scrutinee「建構子+變數混用
  pattern」缺 fallback 的問題（補巢狀子 match），並補負面/正面測試。
- lake0：`lake0 build` 改走分檔（串接路徑保留一版作 `--concat` 相容
  開關，用於問題二分）。
- 驗收：`examples/multi` 分檔建置輸出與串接版逐位元一致；自舉維持
  單檔路徑不動點；bench 編譯 lean0 不退化（>10% 阻擋）。
- 風險：跨模組原型與符號遮蔽；以「先全量重編、只快取介面」控制增量
  複雜度。

### v2.1 — Typed IR 與降階（IR）【已完成】

**實際交付**：新增 §7b 語句式 IR（`CodeR`/`CodeA`，明確暫存編號
`_t<n>` 由呼叫鏈線性配置）→ 純式仍內聯、非純式降為語句（`while (1)`、
`switch`、`continue`），不再產生 GNU 語句運算式 `({ ... })`；自尾遞迴
（`hasSelfTail`/`hasSelfTailA`）降為 `while` 迴圈＋參數重綁定
（`assignParams`），互遞迴未處理；`match` 沿用 `switch`（同一
scrutinee 已天然跳躍表），新增 `hasDefaultA` 避免重複 `default:`；
closure 呼叫按 arity 特化 `rt_ap0..3`（≥4 退回 `rt_apply`）。
語意細節：`let` 若名字已在作用域內則降為**賦值**（支援 `do` 區塊的
可變變數與 `x := e` 語句），否則以 `{ V v_x = ...; }` 區域宣告；pattern
綁定同名參數（`for` 迴圈頭）同樣改為賦值，修復迴圈狀態不更新的死迴圈。
結果：41 個黃金檔＋19 個負面測試全綠、自舉不動點成立。效能**未達標**：
stage2 編譯 lean0 0.91s（目標 ≤0.6s）、解釋執行編譯 lean0 24.6s（較
v2.0 約 18.4s 退化），C 輸出 +13%（IR 展開的暫存與語句），列為 v2.2
前的待優化項（純式內聯、暫存縮減已做一輪，仍不足）。

**目標**：C 生成改經中間表示，最佳化有了著力點。

- AST → IR（基本區塊 + 顯式 let/jump）→ C 三段式；closure conversion
  與 lambda lifting 顯式化（目前隱藏在 genExpr）。
- 自尾遞迴 → C `while` 迴圈（參數重綁定）；互遞迴暫不處理。
- match：同一 scrutinee 的密集 ctor arms → 跳躍表；其餘維持鏈式比較。
- `rt_apply` arity 特化：常見 arity（0–3）直接呼叫，避免節點封裝。
- 直譯器維持走 AST（雙路徑一致性靠黃金檔保護，不強求共用 IR——
  決策點 2）。
- 驗收：全部黃金檔逐位元不變（C 原始碼可變、執行輸出不可變）；bench
  有改善或持平（目標：stage2 編譯 lean0 ≤ 0.6s，解釋執行編譯 lean0
  下降 ≥ 10%）；`FULL=1` 全綠。
- 風險：IR 改動觸碰全部 codegen；分兩步（先 IR 直譯到 C 的純降階，
  再逐項最佳化），每步全測試。

### v2.2 — 記憶體回收（Runtime III）【已完成，計畫修正：RC → 保守式 GC】

**計畫修正（記錄）**：原訂引用計數需要在 IR 上做所有權／借用推斷，並在每個
賦值、match 分支、閉包捕獲處安插 retain/release，牽動全部 codegen；而目前
物件沒有種類標頭，`Node` 欄位也無型別資訊。改採**保守式 mark-sweep GC**：
只改 runtime，codegen 幾乎不動（僅字面量與 `main` 入口），一樣達成「長跑
堆積有界」，且不受閉包環影響（決策點 3 因此消解）。RC 保留為 v2.x 之後、
IR 具備生命週期資訊時的選項（可做原地更新最佳化）。

**實際交付**：
- runtime 移出成 `runtime/prelude.c`（唯一來源），`tools/genprelude.py` 生成
  `lean0.lean` 的 `def prelude`，`bootstrap.sh` 開頭 `--check` 同步。
- 配置器：大小類別（8 位元組級距至 256、之後至 4096）＋ 64 KiB 對齊區段
  （每區段單一類別、單一種類），大物件個別 `malloc`；區段雜湊表支援內部指標
  （含未對齊的字元指標）。`Str` 字元與表頭同塊；字面量 `rt_lit` 以位址快取、
  指向靜態資料。
- 回收：根＝C 堆疊（`main` 記下 `__builtin_frame_address(0)`，`setjmp` ＋
  `__builtin_unwind_init` 溢出暫存器）＋ `rt_root` 靜態槽；顯式標記堆疊；
  sweep 重建 free list，全空區段回收再利用。門檻 `max(存活量, 32 MiB)`。
- 分檔編譯：所有 runtime 狀態集中在弱符號 `rt_H`，各模組的 runtime 副本共用
  同一堆積（lake0 範例驗證）。
- `LEAN0_GC=0` 關閉回收（arena 退路）、`LEAN0_GC=<位元組>` 固定間隔壓力回收；
  `LEAN0_MEM` 增加 `gc=`/`live=`/`peak=`。
- 效能（順帶修復 v2.1 起 CI bench 門檻失敗）：型別替換表 `SubL` 由跨宣告累積
  的關聯串列改為持久 trie（O(n) → O(log n)）；零參數、非 IO 的常數定義只求值
  一次（CAF 快取，快取槽登記為 GC 根）。

**結果**：stage2 編譯 lean0 由約 1.8 秒（本機與 CI 皆超過 1.5 秒門檻）降至約
0.5 秒；累計配置 794 MB → 約 180 MB（字面量不再複製），堆積峰值約 50 MB（原 arena 即為累計量）。
`tests/io_gc_long.lean` 累計配置約 490 MB、堆積峰值 ≤ 64 MiB（arena 約 500 MB）。
`LEAN0_GC=0`／`LEAN0_GC=262144` 下編譯 lean0 與不動點逐位元相同；gcc/clang
-O0～-O3 皆驗證。

**已知限制**：保守式掃描可能讓少量垃圾多活一輪；單執行緒、堆疊向下成長
（x86_64/arm64 的 Linux/macOS）；ASan 與保守式堆疊掃描不相容（改以
`LEAN0_GC` 壓力測試與自舉逐位元比對把關）。

<details><summary>原 RC 計畫（保留作參考）</summary>

**目標**：長跑程式 RSS 有界；arena 保留為退路。

- `Node`/`Str`/`Big` 加計數欄；`rt_retain`/`rt_release`；釋放點由 IR
  的變數生命週期（作用域離開 / 覆寫前）安插。
- 閉包捕獲：捕獲變數一律 retain；已知的「函式值回指自身容器」環
  （self-recursive closure）接受洩漏並文件化（決策點 3）。
- 環境變數 `LEAN0_RC=0` 退回 arena 路徑（兩條 runtime 並存一版）；
  `LEAN0_MEM` 統計加上 release 計數。
- 驗收：長跑迴圈（`io_while` 萬次規模放大版）RSS 有界且與 arena 版
  對照成立；fib/編譯 lean0 的 bench 開銷 ≤ 20%；ASan 無錯誤（CI 抽
  一個 job 或本地腳本）。
- 風險：計數開銷觸碰所有賦值路徑；以 bench 門檻把關，超標則僅對
  heap 物件計數（small int 不計）。

</details>

### v2.3 — Array 與點記法（Data I）【已完成】

**交付**

- runtime：`Array` 以持久向量（32 路 trie + tail，同 Clojure）實作，
  `push`/`set!`/`pop` 為 O(log₃₂ n) 且不破壞舊值；越界 `a[i]!` 印
  `PANIC: index out of bounds` 後回傳預設值，與真 Lean 編譯後行為一致。
- 語法：`#[a, b, c]`、`a[i]!`、`a[i]`、`a[i]?`、`(e).f`；識別字可含
  `!`／`?`（`set!`、`findIdx?`）。
- prelude：`Array.empty/mkEmpty/push/size/getD/set!/modify/pop/back!/back?/
  isEmpty/toList/foldl/foldr/map/mapIdx/filter/any/all/reverse/append/
  range/replicate/findIdx?/find?/extract/take/drop`、`List.toArray`；
  `for x in arr` 直接走訪陣列。
- 點記法（原排在 v2.5，提前做）：`x.f args` 依 `x` 的型別派送到
  `T.f`，接收者放在第一個型別頭為 `T` 的參數（與 Lean 相同）；型別
  未知時延後到約束解完再決定；structure 投影也走同一路徑。
- `toString` 依型別派送（Nat／String／Bool／使用者型別）。
- 迴圈 helper 與母函式一起做型別推斷（loop group inference），
  去掉 helper 參數必須能單獨推出型別的限制。
- do 記法修正（四個既有的靜默錯誤）：區塊結尾 `match`、迴圈內
  `if` 條件賦值、巢狀迴圈攜帶外層 `mut`、`for _ in`；新增區塊式
  `if`／`else if` 與迴圈內提前 `return`（`DoR` 內部型別）。
- 效能：字串字面值改為每個呼叫點快取一次（`RT_LIT`），自舉編譯
  lean0 從約 0.56s 降到約 0.45s。
- 驗收：`tests/io_array`、`io_field`、`io_do_mut` 與真 Lean 逐位元一致；
  `unit/neg` 新增 4 項（陣列無此方法、元素型別混用、元素型別不符、
  非 `mut` 變數在 if 中賦值），真 Lean 同樣拒絕。

**計畫修正**：UInt*/Float 移到 v2.4，`@[extern]` 移到 v2.5，ByteArray
隨 v2.5 FFI 一起做（主要用途是 IO 與 C 介接）。

### v2.4 — 數值型別與型別導向派送（Data II）【已完成】

**交付**

- runtime：`UInt8/16/32/64` 與 Nat 同一表示（小整數或 bignum），運算後取模
  2^bits；`Float` 為不需掃描的裝箱 double，`toString` 格式與真 Lean 一致
  （`%f`、`NaN`、`inf`）。`sqrt/exp/log/sin/cos/pow` 只在程式用到時才編入並需
  `-lm`；`floor/ceil/round/abs` 不依賴 libm。
- 數字字面值多型：字面值的型別由上下文決定（`(3 : UInt8)`、`x + 1`），未定型時
  預設 Nat；UInt 字面值溢位依 Lean 規則取模；Float 字面值 `1.5`、`2.5e-3`、
  負號 `-x`。
- 運算子依型別派送：`+ - * / %`、比較、`==`/`!=`、`++` 依運算元型別改寫成對應
  runtime 函式；`==` 與 `toString` 對 List／Array／Option（可巢狀）用型別描述字串
  在 runtime 走訪；使用者定義的 `T.beq`、`T.toString` 優先。String 可比大小。
- 位元運算 `&&& ||| ^^^ <<< >>>`（Nat 任意精度、UInt 取模）。
- 型別標註 `(e : T)`；structure 字面值 `{ x := 1, y := 2 }`（由期望型別決定結構，
  不知道時找欄位集合唯一相符的結構）與 `{ p with x := 3 }`。
- 單檔模式只保留從使用者程式可達的 prelude 函式，輸出的 C 變小，沒用到 Float
  數學的程式不需要 `-lm`。
- 修正既有錯誤：`n % 0` 原本回傳 0，改為與 Lean 相同的 `n`。
- 驗收：`tests/io_num`、`io_struct_lit` 與真 Lean 逐位元一致；`unit/neg` 新增 6 項
  （UInt8 與 Nat 混用、字面值當 String、Float 取餘數、Float 乘 Nat、structure 缺
  欄位、structure 多出欄位），真 Lean 同樣拒絕。

**未做（移到 v2.5）**：`Int`；點記法鏈（`c.toNat.toUInt64`）；匿名建構子 `⟨a, b⟩`；
Char 目前仍等同 Nat，`toString 'a'` 印出數字。

### v2.5 ✅ — `Int`、`Char`、匿名建構子、點記法鏈（Lang I）

- `Int`：runtime 以「小整數與 Nat 同表示（可為負）＋大整數 Node{符號, 量值}」實作，
  `+ - * / %`、比較、`==`、`toString`、`-x` 依型別派送；`/`、`%` 為 Euclid 除法
  （`-7 / 2 = -4`、`-7 % 2 = 1`，與 Lean 4 相同），除以 0 得 0、`% 0` 得原值。
  `-5` 未定型時預設為 Int；`(n : Int)`、`let i : Int := n` 會把 Nat 轉成 Int。
  prelude：`Int.ofNat/negSucc/neg/toNat/natAbs/toString/ediv/emod/tdiv/tmod/sign/toFloat/max/min`、
  `Float.ofInt`。（真 Lean 沒有 `Nat.toInt`，計畫中的這項取消。）
- `Char` 成為獨立型別（runtime 表示仍同 Nat）：字元字面值支援 `\n \t \r \0 \\ \'` 與
  UTF-8 多位元組字元；字元樣式 `| 'a' =>`；`toString 'a'` 印 `a`；`String.toList/map/foldl`
  改用 Char，並補 `String.any/all/contains/get!/front/back/singleton/ofList`、`Char.isDigit…toLower`。
- 匿名建構子 `⟨a, b⟩`：運算式用與 structure 字面值相同的「約束記錄 → 解完改寫」機制，
  依期望型別換成 `T.mk` 或唯一建構子；期望型別已知時會先統一欄位型別（`⟨1.5, 2⟩ : Pt`
  的 `2` 是 Float）。樣式 `| ⟨a, b⟩ =>` 依 scrutinee 型別解析；`let ⟨a, b⟩ := e`（運算式與 do）。
- 點記法鏈 `b.p.x`、`c.toNat.toUInt64`（剖析時拆成 `let _fld := b.p; _fld.x`）、字串與字元
  字面值接收者 `"abc".length`、全域常數 `origin.x`（名稱解析階段改寫）。
- 全域函式當值與部分套用：`xs.map inc`、`xs.map (add 10)`、`s.any Char.isDigit`，在 lambda
  提升階段以雜湊表查參數個數後做 η 展開。
- `let x : T := e` 的標註現在會檢查（以前直接略過）；`decide b` 為恆等。
- 剖析錯誤盤點：多出的 token、未閉合括號、殘缺 match 臂、do 區塊多餘符號等都已報
  `#error syntax error (行 N)`，原計畫的「一律報錯」已達成。
- 修正舊 bug：巢狀建構子樣式的欄位變數一律叫 `_f0, _f1…`，內層會覆寫外層（`| ⟨a, _⟩ :: _`
  在 -O0 下 segfault）；現在依 scrutinee 加前綴（`_f0_0`）。識別字不再吞進 `⟨ ⟩ → ≤` 等符號。
- 驗收：`tests/io_int`、`io_char`、`io_dotchain`、`io_anon`、`io_anon_pat` 與真 Lean 逐位元一致；
  `unit/neg` 新增 8 項（Nat 取負、Int 給字串、Int 位元運算、Char 加法、Char 當 Nat、
  匿名建構子引數個數、多建構子型別用 ⟨⟩、樣式變數型別錯），真 Lean 同樣拒絕。

**未做（移到 v2.6）**：`@[extern]` FFI、`ByteArray`；Nat 與 Int 混合運算的自動轉型
（`i + n`，真 Lean 會插入 `↑n`）；帶型別參數的 structure。

### v2.6 ✅ — 真 Lean 慣用寫法（Lang II）

v2.5 之後拿真 Lean 風格的小程式試編，最常擋住的是以下寫法，全部補上：

- 建構子箭頭簽名 `| node : Tree α → α → Tree α → Tree α`、`| rect (w : Nat) (h : Nat) : Shape`。
- 前置點 `.leaf`、`.node l v r`：運算式（約束 `#dotc:c`，依期望型別解析成 `T.c`）
  與樣式（依 scrutinee 型別）；期望型別未知時報錯。
- 方程式風格定義 `def f : A → B | p => e`（多參數 `| p, q =>`）：補上 `_eq1.._eqk`
  參數、本體為 `match`；`n+k` 樣式（`#suc:k` 群組，以 if 鏈編譯）。
- 希臘字母型別變數；隱式參數 `{α : Type}` 略過。
- 帶型別參數的 structure：`Decl.structD` 加上參數清單，欄位型別以實際型別引數
  代換（`fieldTyAt`）；structure 字面值與 `with` 也支援。
- `Prod`（prelude structure）：`(a, b)`、`α × β`、`p.1`/`p.2`、樣式與 `let (a, b) :=`；
  `toString`／`==` 用描述字串 `P<d1><d2>`，輸出與真 Lean 相同（巢狀不攤平）。
- 每個 structure 自動產生投影函式 `S.f`（`xs.map Prod.fst`；介面檔不輸出）。
- `(· + 1)`／`(· * ·)`／`(·.f)`；`fun (x : T) =>` 標註參與推斷；樣式 lambda。
- Nat 與 Int 混合的二元運算：推斷時若一邊確定是 Nat、另一邊確定是 Int，
  記錄 `#bco`，改寫時在 Nat 那邊包 `Int.ofNat`。
- 驗收：新 golden `io_tree`、`io_prod`、`io_lambda`、`io_coe` 與真 Lean 輸出一致；
  負面測試 7 項（未知的 `.c`、期望型別未知、參數化 structure 欄位型別錯、
  序對元素型別錯、序對樣式元數錯、lambda 標註型別錯、建構子簽名元數錯）。

**未做**：`(fun x => e) a`（直接套用括號內 lambda）；lambda 參數未標註時的
Nat→Int 轉型（需要期望型別往下傳）。

### v2.7 ✅ — `ByteArray`、二進位 IO、`@[extern]` FFI（Data III & FFI）

v3.0 要寫出 `.olean`，需要位元組陣列與二進位檔案輸出，所以排在效能工作之前。

- `ByteArray`：runtime 物件 `{tag, len, buf}`，緩衝區 `{cap, used, d[]}` 不含指標
  （GC 不掃描）；`push`／`++` 在「len == used 且有空間」時就地追加，否則倍增複製，
  舊值保持不變（持久語意）。API：`empty push size get! set! append extract toList data
  foldl isEmpty`、`List.toByteArray`、`ByteArray.mk`、`String.toUTF8`、`String.fromUTF8!`；
  `==`／`toString` 走描述字串 `Y`。
- `a[i]!` 改為約束 `#idx`：依容器型別解析成 `baGet` 或 `arrGet`。
- `IO.FS.writeBinFile`、`IO.FS.readBinFile`、`IO.FS.writeFile`。
- `@[extern "c_name"] opaque f : A → B`（或 `opaque f (x : A) : B`）與
  `@[extern "c_name"] def …`：宣告的本體換成 `#ext:c_name` 呼叫，產生 C 原型
  `V c_name(V, …);`。C 端用 lean0 ABI，匯出輔助函式（weak 符號，分檔連結不衝突）
  宣告在 `runtime/lean0_ffi.h`：`lean0_box_nat`、`lean0_mk_string`、`lean0_string_cstr`、
  `lean0_mk_bytearray`、`lean0_bytearray_data` 等。lake0 v0.3 的 `csrc` 欄位把 C 檔一起連結。
- 管線 `x |> f`、`f <| x`、`xs |>.f a`。
- `IO.println`／`IO.print`／`IO.eprint(ln)` 的引數推斷與改寫時一致包上 `toString`
  （String 解析成恆等，不增加成本），對齊真 Lean 的 `[ToString α]`。
- 大寫鏈 `ByteArray.empty.isEmpty`：最長的全域前綴當值，其餘當欄位存取。
- 修正：分檔編譯時把別的模組的函式當值（`xs.map Lib.f`）會產生未宣告的 C 變數；
  閉包提升改用「外部介面＋本模組」的函式表（`liftProgM`）。
- 驗收：golden `io_bytes`（寫出再讀回逐位元一致、管線、任意值 println）與真 Lean
  輸出相同；`examples/ffi`（getenv、字串反轉、ByteArray 校驗和、IO 動作、函式當值）
  分檔與 `--concat` 都可建置並通過 `lake0 test`，納入 CI；負面測試 5 項。

**未做**：與真 Lean `lean.h` ABI 相容（v3.x 銜接 ruolean 時再評估）；Nat 輔助函式只處理小於 2^62 的值。

### lake0 v0.3 ✅ — git 依賴與 manifest

- 改用與 Lake 相同的 `[[require]]` 寫法（原計畫的 `deps = [{ git = … }]` 放棄，
  因為目標是讀得懂真 Lake 套件的設定檔）：`name` ＋ `path`，或 `name` ＋ `git` ＋ `rev`（可略）＋ `subDir`（可略）。
  舊的 `deps = ["../lib"]` 照常可用。
- git 依賴下載到 `.lake/packages/<name>`；實際 commit 寫進 `lake-manifest.json`
  （欄位與 Lake 1.1.0 manifest 相同：`url`、`type`、`rev`、`inputRev`、`subDir`、`inherited`…）。
  有鎖定就用鎖定的 commit，上游更新不影響建置；`lake0 update [名稱]` 才升級。
- 依賴自己的 `[[require]]` 遞迴解析（下載到根專案的 `.lake/packages`，`inherited: true`）；
  名稱必須與依賴的 `lakefile.toml` 一致；依賴的 `csrc` 一起連結。
- `lake0 deps` 列出依賴；`lake0 new` 產生 `.gitignore`（`build/`、`.lake/`）。
- 逐模組增量快取在 v2.0 已完成（鍵＝模組原始碼＋依賴 `.i0`＋編譯器），這版不再另做。
- 驗收：`tools/lake_git_test.sh`（納入 CI）在暫存目錄建本地 git 套件，驗證下載、遞迴依賴、
  subDir、manifest 鎖定、刪掉 `.lake/` 重抓仍用鎖定 commit、`lake0 update` 升級、快取命中、
  錯誤 rev 與名稱不符的錯誤訊息。

**未做**：依賴自己的 `lake-manifest.json` 不讀（遞迴依賴一律照 `rev` 解析後鎖在根專案）；
Lake 的 `lakefile.lean` 設定檔不支援（v3.x 能直譯 Lean 後再說）。

### v2.8 ✅ — 編譯器效能（Speed）

先用 callgrind 量熱點，再逐項改，每一步都確認輸出的 C 與前一版逐位元相同：

| 步驟 | 自編譯 lean0 |
|---|---|
| v2.7 起點 | 0.88s |
| 全域宣告雜湊索引（`Decl.idxD`：ctorTag/fnArity/fieldIdx/globalTy/methodClassOf/classParamOf/instExists/funcPtysOf 直接查桶） | 0.57s |
| 名稱解析的名稱集合改雜湊（`Array SL`） | 0.57s |
| `layoutPos` 改 C 內建（記住上次位置，線性而非平方） | 0.40s |
| Nat 快速路徑 `always_inline`，慢路徑 noinline | 0.31s |
| `hsKey` 改 C 內建、除法／餘數快速路徑 | 0.24s |
| 字串繩：超過 256 位元組的串接只建節點，第一次讀內容時才攤平（就地改寫） | 0.20s |

- 新功能：`^` 運算子（Nat 平方求冪、`Int.pow`、Float；右結合）。
- 修正：小 Nat 相乘溢出 62 位元時回傳 0（`2^40 * 2^40`），改用 `__builtin_mul_overflow` 轉大整數。
- bench 門檻：編譯 lean0 由 1.50s 收緊到 0.60s。
- 驗收：三階段不動點；golden `io_nat_mul`、`io_pow`、`io_rope`（含 GC 壓力）與真 Lean 相同；負面測試 `pow_str`；`FULL=1 tools/ci.sh` 綠燈；`lean lean0.lean` 無錯誤。

**未做**：do 區塊 if 的 join point（目前語料沒有出現程式碼量爆炸，延到需要時再做）；
剩下的時間主要在配置與 GC（約 35%）和 codegen 的字串組裝，下一步若要再快，
要改成直接寫入輸出緩衝區，留給 v3.x 的新後端。

### v2.9 ✅ — 真實程式語料（Corpus I）

原本 v2.9 是 RC，但先拿 8 支「照真 Lean 慣用寫法寫、沒有為 lean0 調整」的小程式
（單字統計、結構與實例、二元樹、Array 篩法、型別類別、字串處理、Option/Except 單子、
mutual 遞迴與 zip）去跑，一開始只過 3 支，所以先補語料缺口，RC 移到 v2.10（之後再移到 v2.11）。

| 缺口 | 做法 |
|---|---|
| `Except`、`throw`、`pure`、do 裡的 `←` | prelude 加 `Except`（`toOption`／`isOk`／`map`／`mapError`／`bind`）；`←` 變成 `#bindM` 約束，依被綁定值的型別解成 Option 或 Except 的 match；`pure x` 依期望型別變成 `some`／`.ok`／原值；`throw` → `Except.error` |
| `deriving BEq` | 依型別宣告產生 `T.beq` 原始碼再解析（structure 逐欄、inductive 逐建構子）；`==` 對 List／Array／Option 元素走 `beqBy` |
| `instance : C T := ⟨f, g⟩`、使用者的 `Add`／`Append` 實例 | 位置形式依類別方法順序命名；算術與 `++` 找不到內建時改呼叫實例 |
| 型別類別方法 `Shape.area x`、`Shape.name α` | `C.m` 解成方法；方法型別不含類別參數時，第一個引數當型別 |
| do 區塊的 `match`、`if let`、`(a, b) := (b, a + b)` | 分支是語句串，可重新賦值 mut 變數、可 return；元組重新賦值變成 match |
| 方程式定義 `| 0 => true | n + 1 => …` 回傳非 Nat | 最後一個 `n+k` 樣式不再產生「找不到」的 `0` 分支 |
| 項層級 `let` 跨行、`{ x := 1 : T }` | `let` 值以縮排與括號深度切割；structure 字面值可帶型別標註 |
| `&&`／`||` 吃掉別人的運算子約束 | 舊 bug：它們不記約束，改寫時不再消耗 `#op:` |

- 驗收：語料 `tests/io_corpus1..8` 與 `tests/io_v29_features` 與真 Lean 輸出相同；負面測試
  `bind_list`（List 上的 `←`）、`except_mismatch`；三階段不動點；`lean lean0.lean` 無錯誤；
  `FULL=1 tools/ci.sh` 綠燈；自編譯約 0.17s。

**未做**：使用者程式的 `def main (args : List String)`；`StateM`／`ReaderT` 等其他單子與
`do` 裡的 `try … catch`；`Except` 以外的 `throw`（`IO` 例外）。

### v2.10 ✅ — 常用語法與 prelude 補齊（Lang III）

v2.9 語料之外，再補一批真 Lean 程式常見、lean0 還不能編的寫法；RC 移到 v2.11。

| 缺口 | 做法 |
|---|---|
| `let rec` | 解析前的記號改寫：把 `let rec go … :=` 的本體搬成頂層 `partial def outer.go <外層參數> …`，本體與後續的 `go` 換成 `(outer.go <外層參數名>)`，所以可以用外層參數 |
| `(f x) y`、`(fun x => …) 3` | 括號運算式後面接引數時套用（`let rec` 改寫也需要） |
| `abbrev` | 型別別名在記號層代換成 `( 右側 )`；其他 `abbrev` 當 `def` |
| `def main (args : List String) : IO UInt32` | 驅動程式把 argv 轉成 `List String`，回傳值當結束碼；其他參數形式報錯 |
| `for`／`while` 的 `break`、`continue` | 迴圈本體函式裡變成「返回」：`continue` 是下一輪的遞迴呼叫、`break` 是迴圈結束值；不進入巢狀迴圈，可與 `return` 並用 |
| `Id.run do` 在回傳 `Option` 的函式裡 | 原本整個 do 被當成 Option 單子；現在 `Id.run` 標記為純 do |
| 排序與極值 | `List.mergeSort`（穩定，可省略比較函式）、`Array.qsort`／`insertionSort`、`List.max?`／`min?`；省略比較函式時用內建的 `Ord` 字典（Nat、Int、Float、Char、String） |
| Lean 4.36 的字串 API | `trimAscii`／`trimAsciiStart`／`trimAsciiEnd`、`dropEnd`／`takeEnd`、`splitToList`、`.toString`／`.copy`（`String.Slice` 視為 `String`） |
| 其他 prelude | `xs[i]!`（List）、`head!`、`getLast!`、`findIdx?`、`span`、`insert`、`unzip`、`Array.contains`／`sum`／`zip`／`filterMap`／`erase`、`Option.get!`、`Nat.lcm`／`succ`／`pred`／`repr`、`IO.getEnv`、`IO.monoMsNow`／`monoNanosNow`；`toString` 可當函式值（`xs.map toString`） |
| 宣告被靜默丟掉 | 舊 bug：`namespace`／`open`／`end` 之後的語法錯誤不回報，後面的宣告全部消失；現在報 `#error syntax error (行 n)` |

- 除錯：`LEAN0_OPTS=--tokens lean0 x.lean` 印出 abbrev／let rec 改寫後的記號（行:欄 記號）。
- 驗收：`tests/io_let_rec`、`io_abbrev`、`io_main_args`、`io_break_continue`、`io_prelude210`
  與真 Lean 4.36 輸出相同；負面測試 `stray_paren_after_ns`、`break_outside_loop`、`main_bad_arg`；
  三階段不動點；`lean lean0.lean` 無錯誤；`FULL=1 tools/ci.sh` 綠燈。

**未做**：`try … catch`、`StateM`／`ReaderT`；使用者自訂 `Ord` 實例給省略比較函式的排序用；
`String.Pos` 相關 API（`get`、`find`、`extract`）；`<|>`。

### v2.11 — RC：盤點與凍結 ✅

- 盤點方式：照真 Lean 慣用寫法寫三支綜合程式（型別類別、structure 預設值、Except／Option do 裡的迴圈、
  字串處理、巢狀 match），以真 Lean 4.36 產生期望輸出，lean0 編不過或結果不同的地方逐一修正。
- 修正與補齊：欄位存取延後解析；`for (a, b) in`；字串字面量樣式；巢狀 match 依欄位歸屬；
  structure 欄位預設值；`(·.f)`；`max`／`min` 與帶字典的函式當值；Option／Except do 裡迴圈內的
  `←`／`return`／`throw`；`if c then return v` 之後還有語句；`_x` 樣式變數。
- 新的錯誤檢查：do 區塊裡無法解析的語句（以前悄悄丟掉）、重複定義的頂層名稱。
- `doc/lang.md` 覆蓋矩陣更新到 v2.11；README／roadmap 同步。之後 v2.11.x 只收 bug，新功能進 v3.x。
- 驗收：三階段不動點；`lean lean0.lean` 無錯誤；`FULL=1 tools/ci.sh` 綠燈。

---

## 4. 跨版本基礎工程（每一版都要）

- 三階段自舉不動點；`FULL=1` 差異測試；`tools/ci.sh` 綠燈；bench
  門檻（v1.7 制度延續）。
- 新表示（IR／分檔／RC）落地時，舊路徑以旗標保留一版（`--concat`、
  `LEAN0_RC=0`），供問題二分與回退。
- 每版：正面測試（與真 Lean 比對）+ 至少一項負面測試 + 文件同步。

## 5. 風險與對策

| 風險 | 影響 | 對策 |
|---|---|---|
| IR 改動觸碰全部 codegen | 自舉破壞 | 兩步走（先純降階再最佳化）；黃金檔逐位元保護 |
| GC 保守掃描誤留／漏根 | 記憶體偏高或懸空指標 | 內部指標支援；`LEAN0_GC` 壓力測試＋自舉逐位元比對；`LEAN0_GC=0` 退路 |
| 分檔後直譯器與編譯器語義漂移 | 假陽性 | 黃金檔機制不變；直譯器維持 AST 路徑 |
| unification 爆炸 | 編譯掛死 | 限 pattern fragment；逾時即拒絕 |
| Float 顯示格式與真 Lean 不一致 | 語料比對失敗 | 列為已知差異或延後支援（決策點 4） |
| 研究期投入大、回報慢 | 專案失焦 | 旗標保護 + 每版仍可發佈；工程期成果先落地 |

## 6. 決策點

1. v2.0 介面格式：文字 `.i0` 先行；何時升二進位 olean0（lake0 v0.3 視
   增量收益決定）。
2. v2.1 直譯器是否改走 IR（共用可除重複，但雙路徑互查價值高）。
3. ~~v2.2 閉包環：接受洩漏（先）vs 弱引用（後）。~~ 改用追蹤式 GC 後不存在此問題（v2.2）。
4. v2.3 Float：顯示格式對齊 shortest repr 的成本；UInt 包裝語義確認。
5. ~~研究期（v2.4+）是否搬獨立分支/repo~~ 研究項目併入 v3.x，直接對齊 Lean 4 的 `Expr`／kernel／`.olean`（v2.3 決定）。

## 7. 非目標（v2.x 範圍外）

- 與真 Lean 位元級 ABI 相容；完整 `lake`/`Lake` 功能面。
- 多執行緒、`Task` 語意；Windows 原生支援。
- 依值型別、kernel、tactic、巨集、`.olean`：移到 v3.x（`doc/roadmap3.x.md`）。
