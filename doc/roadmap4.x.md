# lean0 v4.x：Mathlib 與速度

> 寫於 v3.11（2026-12-15）。前提是 v3.16 完成：lean0 能 elaborate 並建置 `Init`、`Lean`、`Lake`，
> 產出的 `.olean` 與真 Lean 可互換，ruolean 能執行。v4.x 的目標是使用者的最終目標：
> lean0 能建置 Mathlib，速度和真 Lean 接近或更快，產出的 `.olean` 用 ruolean 執行。
> 計畫會隨實作修正，修正記錄在文末。

## 0. 規模與策略

- Mathlib 約 200 萬行、7000 多個檔案，依賴 Batteries、Aesop、Qq、Plausible、ImportGraph、LeanSearchClient 等套件。
  幾乎每個檔案都用 tactic（`simp`、`rw`、`exact?` 以外的自動化如 `ring`、`linarith`、`norm_num`、`positivity`、`aesop`、`omega`），
  大量使用 `variable`、`section`、型別類別階層（`extends` 很深的 structure、`outParam`）、`@[simps]`、`to_additive` 等巨集與屬性。
- 這些 tactic 與屬性多半是 Mathlib 自己用 Lean 寫的 metaprogram。所以 lean0 不逐一重寫它們，而是**執行它們**：
  v3.16 之後 lean0 能編譯 `Lean` 套件，tactic 與 elaborator 擴充（`@[tactic]`、`@[command_elab]`、`initialize`）只要能被
  lean0 編譯、再由 ruolean（JIT）或原生碼執行即可。v4.x 的工作重心因此是「執行使用者 metaprogram 的基礎設施」與「速度」。
- 每一版都以真 Lean 4.36 的產出當對照：同一份原始碼，lean0 產出的 `.olean` 要能被真 Lean 與 ruolean 使用，
  `leanchecker` 接受，常數與真 Lean 相同（證明項可不同，只要 kernel 接受）。

## 1. 版本總覽

| 版本 | 主題 | 關鍵交付 | 驗收 |
|---|---|---|---|
| v4.0 | 建置系統 | lake0：讀 `lakefile.lean`／`lake-manifest.json`、模組相依圖、增量建置（依原始碼與 import 的雜湊）、以模組為單位平行 elaborate | `Init`＋`Std`＋`Lean` 用 lake0 平行建置成功；第二次建置不重做；與真 `lake build` 的時間比較 |
| v4.1 | 執行 metaprogram | 使用者的 `@[tactic]`／`@[command_elab]`／`@[term_elab]`／`@[macro]`、`initialize`／`builtin_initialize`、環境擴充的註冊、syntax quotation 的編譯（`_aux_…_macroRules_…`／`_unexpand_…` 常數、`parserExtension`／`macroAttribute` 擴充項目，從 v3.13 移來）、一般的 `macro_rules`（`$[…]*`、`$x:ident`、其他語法類別），由 lean0 編譯後在 ruolean 或原生碼中執行（與 lean0 的 elaborator 共用 `Environment`） | 一個自訂 tactic 與一個自訂指令的測試套件在 lean0 上的結果與真 Lean 相同；`Init/Prelude.lean`、`Init/Core.lean` 的剖析與巨集展開與真 Lean 一致 |
| v4.2 | Batteries | `omega`（從 v3.15 移來，`Init` 用到的部分在 v3.21 先做；證明項要與 `Lean.Elab.Tactic.Omega` 相同，或改為執行 Lean 自己的實作）、simp 剩下的部分（非等式 `@[simp]` 的 `_simp_1` 輔助引理、遞迴與 `match` 定義的 `simp [f]`／`unfold`、自動 congruence、`simp_all`、`simp?`）；補齊 Batteries 用到的語言功能（`structure … extends` 的完整規則、預設值與 autoParam、`deriving` handler、`@[simp]`／`@[ext]` 等屬性、well-founded 遞迴與 `decreasing_by`） | Batteries 全部建置，`leanchecker` 接受；Batteries 的測試檔通過 |
| v4.3 | Aesop、Qq 與其他相依 | Aesop（規則集、`@[aesop]`）、Qq（quotation 的 elaborate）、Plausible、ImportGraph | Mathlib 的全部上游套件建置成功 |
| v4.4 | Mathlib 基礎層 | `Mathlib/Logic`、`Mathlib/Order`、`Mathlib/Data/Nat`、`Mathlib/Algebra/Group` 等底層目錄；`@[simps]`、`to_additive`、`norm_num`、`ring`、`linarith`、`positivity` 能執行 | 約 1000 個底層檔案建置成功，產出的 olean 可被真 Lean import |
| v4.5 | Mathlib 全量 | 剩下的目錄；記憶體與錯誤回報（失敗的檔案列出原因，不中斷其他檔案） | Mathlib 全部建置；`leanchecker` 抽樣檢查通過；真 Lean 與 ruolean 都能 import 結果 |
| v4.6 | 速度 I | profile 熱點：`whnf`／`isDefEq` 快取、DiscrTree 查詢、`simp` 的 rewriting、olean 以 mmap 載入（不複製）、共用常數的雜湊表 | Mathlib 建置時間 ≤ 真 Lean 的 1.5 倍 |
| v4.7 | 速度 II | 宣告層級的平行 elaborate（同一檔案內獨立的宣告與證明並行）、ruolean JIT 機器碼快取、lean0 自身改用原生編譯的熱點原語 | Mathlib 建置時間與真 Lean 持平或更快（同機器、同核心數） |
| v4.8 | 收尾與追版 | 追上新版 Lean（olean 格式與 `Init` 變動的轉接層）、文件、發行說明 | 在 Lean 新版上重跑 v4.5 與 v4.7 的驗收 |

## 2. 驗收的量測方式

- 每版記錄：建置的檔案數、成功率、總時間（牆鐘與 CPU）、峰值記憶體，並與真 Lean 4.36 在同一台機器上建置同一個 commit 比較。
- 正確性：`leanchecker` 重新檢查 lean0 產出的 olean；常數型別與真 Lean 逐項比對（`tools/olean_cmp.lean`）；
  真 Lean import lean0 的產出後跑 Mathlib 的測試目錄。
- ruolean：抽樣用 ruolean 執行 lean0 產出的 olean 中的程式（例如 Mathlib 的 `#eval` 與 tactic），確認與真 Lean 結果相同。

## 3. 風險

| 風險 | 對策 |
|---|---|
| Mathlib 的 metaprogram 依賴真 Lean 內部 API 的細節 | v4.1 讓 lean0 的 `Environment`／`MetaM` 狀態與真 Lean 的資料結構相同（直接用 `Lean` 套件的程式碼），不另做相似品 |
| 建置時間長，回歸測試慢 | 固定一組代表性檔案（各目錄抽樣）當快速測試，全量建置只在每版結尾跑 |
| 速度目標受 ruolean JIT 品質限制 | 熱點改由 lean0 輸出 C 原生編譯；與 ruolean 專案協同改進 |
| Lean／Mathlib 版本前進 | 固定 Lean 4.36 與對應的 Mathlib commit；v4.8 才追版 |

## 4. 修正紀錄

- 2026-12-15（v3.11）：建立本文件。
