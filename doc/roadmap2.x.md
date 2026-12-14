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
| 資料型別 | 無 Array/ByteArray/UInt*/Float | 表達力與語料相容性不足 |
| FFI | 無 | 無法繫結 C 函式庫；生態封閉 |
| 型別系統 | 單態推斷 + 單參數型別類 | 無依值型別/universe/kernel；研究目標未啟動 |
| 正確性債 | compileP 對 structure scrutinee 混用 pattern 缺 fallback | 靜默垃圾值（lean0 自身規避中，v1.3 發現） |

---

## 2. 版本總覽

| 版本 | 代號 | 主題 | 關鍵交付 | 粗估 |
|---|---|---|---|---|
| lean0 v2.0 ✅ | Modules III | 分檔編譯 | 每模組獨立 C + 文字介面 `.i0`；compileP fallback 修復；lake0 分檔建置 | L |
| lean0 v2.1 ✅ | IR | Typed IR 與降階 | 語句式 IR；自尾遞迴→迴圈；`rt_ap0..3` 特化；無 GNU 語句運算式 | L |
| lean0 v2.2 ✅ | Runtime III | 記憶體回收（改為保守式 GC） | 長跑堆積有界；`LEAN0_GC=0` 退回 arena；型別推斷 O(log n) 替換表 | L |
| lean0 v2.3 | Data & FFI | Array/UInt*/Float 與 `@[extern]` | 繫結 C 函式；語料與真 Lean 一致 | M |
| lake0 v0.3 | Packages | git 依賴、manifest、介面重用 | 依賴鎖定；分檔增量建置 | M |
| lean0 v2.4 | Elab I | universe + metavariable | 依值型別子集 elaborate；`--check` 獨立型別檢查 | XL |
| lean0 v2.5 | Kernel | 可信 kernel 與 `Init` 語料 | 非 tactic 宣告過檢；假證明全拒 | XL |
| lake0 v1.0 | Stdlib | 端到端建置 `Init`/`Std` | CI 從零建置成功 | L |
| lean0 v2.6 | Tactic | 最小 tactic 框架 | `exact`/`rw`/`simp` 子集於語料運作 | XL |
| lean0 v2.9 | RC | 盤點與凍結 | 覆蓋矩陣更新、文件同步、v2.9.x 凍結 | S |

（v2.2 起「引用計數」改為保守式 GC，理由見 v2.2 節。）

排序理由：分檔編譯（v2.0）解鎖介面檔與 lake0 套件化，且是編譯時間
規模化的前提，故居首；IR（v2.1）先於 RC（v2.2），因為釋放點的安插
需要 IR 的生命週期資訊，物件模型一次定好避免二次翻修；資料型別與
FFI（v2.3）依賴 IR 的表示層；研究期（v2.4–v2.6）不依賴 C runtime 的
演進，但需要穩定的地基與語料，置於工程期之後。lake0 v0.3 與
lean0 v2.1–v2.3 可並行。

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

### v2.3 — Array/UInt*/Float 與 FFI（Data & FFI）

**目標**：補齊常用資料型別，打開 C 生態。

- runtime：`Array`（動態陣列，push 攤銷 O(1)）、`ByteArray`、
  `UInt8/32/64`（wrapping 語義與真 Lean 一致）、`Float`（IEEE 754）。
- `@[extern "c_name"]`：宣告直接呼叫 C 函式；參數/回傳型別對應表
  （Nat→int63/bignum 規則須明確文件化）。
- 語料：新函式與真 Lean `#eval` 逐位元比對；Float 列印格式若與真
  Lean（shortest repr）對齊成本過高，先支援讀寫與運算、顯示列為
  已知差異（決策點 4）。
- 驗收：`tests/array_float.lean` 等新語料全綠；FFI 範例（繫結
  `strlen`/`getenv`）可建置執行；負面測試（extern 簽章不符）被拒。
- 風險：Float 語義邊角（NaN/−0/格式化）；先窄後寬。

### lake0 v0.3 — git 依賴、manifest 與介面重用

- `lakefile.toml` 支援 git 依賴（`deps = [{ git = "...", rev = "..." }]`）
  與 `lake0-resolve` 產生 manifest 鎖定；本地快取目錄優先。
- 以 `.i0` 介面做增量：模組原始碼未變 → 只重鏈結不重編（快取鍵從
  「串接全文」細化為「逐模組內容」）。
- 驗收：示範套件（含 git 依賴）從零建置；修改單一模組僅重建受影響
  產物；`lake0 test` 行為不變。

### v2.4 — Elab I：universe 與 metavariable（研究期開始）

**目標**：從「型別用來跳過與單態推斷」進到真正的依值型別檢查地基。

- 型別層引入 `Sort u`；universe 推斷與檢查為獨立 pass，不觸碰 codegen。
- metavariable 與簡單 pattern unification（一階為限）；依賴類型
  （`Vec n`、`Id a` 風格）可表達。
- 新 CLI `--check`：僅型別檢查不生成 C（kernel 前身，可獨立執行）。
- 研究旗標 `--elab`：elaboration pass 預設關閉，主線路徑零影響。
- 驗收：依值型別小語料 `#check` 結果與真 Lean 一致；`unit/neg` 補
  universe 違規、依值型別錯誤、instance 找不到等負面測試。
- 風險：unification 爆炸半徑；只接受 pattern fragment，錯誤即拒絕。

### v2.5 — Kernel 與 `Init` 語料

**目標**：可信的獨立型別檢查器。

- de Bruijn 表示、whnf、β/δ/ι/ζ 規約；kernel 與編譯器共用 AST 但
  獨立於 C 生成與 runtime。
- `Init` 非 tactic 宣告抽樣過檢（`Nat`/`List`/`Option`/`String` 層）。
- 驗收：構造的假證明（`False` 居住者）全部被拒；語料過檢清單入
  `doc/`；kernel 拒絕案例入 `unit/neg`。

### lake0 v1.0 — 端到端 `Init` 建置

- CI 從零（無快取）建置 `Init`/`Std` 非 tactic 部分；建置圖與並行度
  （先序列化）；失敗重試與日誌。
- 驗收：GitHub Actions 從零建置成功且時間有預算。

### v2.6 — 最小 tactic 框架

**目標**：證明互動的最小子集（研究級，旗標保護）。

- 目標/證明狀態、`exact`、`apply`、`rw`、`simp`（用 kernel 驗證結果）；
  組合子 `constructor`/`intro`/`refl`。
- 驗收：`Init` 語料中的簡單引理（`Nat.add_comm` 量級）可證；假證明
  被 kernel 拒絕。

### v2.9 — RC：盤點與凍結

- `doc/lang.md` 覆蓋矩陣更新（IR/FFI/依值型別旗標狀態）；README/
  roadmap 同步；版本凍結 v2.9.x，僅收 bug。
- 驗收：`tools/ci.sh` 完整模式綠燈；文件與實作一致抽查。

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
5. 研究期（v2.4+）是否搬獨立分支/repo（主線凍結於 v2.3）。

## 7. 非目標（v2.x 範圍外）

- 與真 Lean 位元級 ABI 相容；完整 `lake`/`Lake` 功能面。
- 多執行緒、`Task` 語意；Windows 原生支援。
- 完整 tactic/巨集體系（`elab`、`macro_rules`、自訂 conbinator 僅願景）。
- 完整 `Init` 含 tactic 部分的建置（lake0 v1.0 以非 tactic 為限）。
