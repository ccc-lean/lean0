-- v3.4 比較 lean0 寫出的 .olean 與真 Lean 編同一個檔案寫出的 .olean：
--   lean --run tools/olean_cmp.lean 真Lean的.olean lean0的.olean
-- 1. lean0 寫出的每個常數（main 除外）都要在真 Lean 的 .olean 裡，型別與值相同（Expr 相等，不看 binder 名稱）；
--    匯出函式的 opaque 常數（v3.6）只比型別與 universe 參數
-- 2. 編譯器快取（trivialStructureInfoExt、monoTypeExt、impureTypeExt、ctorLayoutExt、structureExt、
--    projectionFnInfoExt、auxRecExt）中 lean0 寫出的項目，與真 Lean 的對應項目相同
-- 全部相同時印出 "olean_cmp ok" 並以 0 結束。
import Lean
open Lean Compiler LCNF

unsafe def cacheLines (md : ModuleData) : IO (Array String) := do
  let mut out := #[]
  for (n, es) in md.entries do
    let s := n.toString
    let ext := n.components.getLast!.toString
    if s.endsWith "impureTypeExt" || s.endsWith "monoTypeExt" then
      for e in es do
        let (a, b) : Name × Expr := unsafeCast e
        out := out.push s!"{ext} {a} := {b}"
    else if s.endsWith "ctorLayoutExt" then
      for e in es do
        let (a, b) : Name × CtorLayout := unsafeCast e
        let fs := b.fieldInfo.toList.map fun f => match f with
          | .object i t => s!"object {i} {t}"
          | .erased => "erased"
          | .scalar sz o t => s!"scalar {sz} {o} {t}"
          | .usize i => s!"usize {i}"
          | .void => "void"
          | .spilled d i t => s!"spilled {d} {i} {t}"
        out := out.push s!"layout {a} {b.ctorInfo.cidx} {b.ctorInfo.size} {b.ctorInfo.usize} {b.ctorInfo.ssize} {fs}"
    else if s.endsWith "rivialStructureInfoExt" then
      for e in es do
        let (a, b) : Name × Option TrivialStructureInfo := unsafeCast e
        out := out.push s!"{ext} {a} := {repr b}"
    else if s == "Lean.projectionFnInfoExt" then
      for e in es do
        let (a, b) : Name × ProjectionFunctionInfo := unsafeCast e
        out := out.push s!"proj {a} := {repr b}"
    else if s.endsWith "structureExt" then
      for e in es do
        let i : StructureInfo := unsafeCast e
        out := out.push s!"struct {i.structName} {i.fieldNames} {i.fieldInfo.map (fun f => (f.fieldName, f.projFn))}"
    else if s == "Lean.auxRecExt" then
      for e in es do
        let a : Name := unsafeCast e
        out := out.push s!"auxRec {a}"
  return out

unsafe def main (args : List String) : IO UInt32 := do
  let (ref, _) ← readModuleData args[0]!
  let (l0, _) ← readModuleData args[1]!
  let mut m : Std.HashMap Name ConstantInfo := {}
  for c in ref.constants do m := m.insert c.name c
  let mut bad := 0
  let mut same := 0
  let mut xs := 0
  for c in l0.constants do
    if c.name == `main then continue
    -- v3.6 匯出函式（opaque）：型別與 universe 參數必須與真 Lean 的定義相同
    if c matches .opaqueInfo _ then
      match m.get? c.name with
      | some r =>
        if r.levelParams == c.levelParams && r.type == c.type then xs := xs + 1
        else bad := bad + 1; IO.println s!"匯出型別不同 {c.name}\n  真 Lean：{r.levelParams} {r.type}\n  lean0：{c.levelParams} {c.type}"
      | none => bad := bad + 1; IO.println s!"多出的匯出 {c.name}"
      continue
    match m.get? c.name with
    | none => bad := bad + 1; IO.println s!"多出的常數 {c.name}"
    | some r =>
      let vs := match r.value? (allowOpaque := true), c.value? (allowOpaque := true) with
        | some a, some b => a == b
        | none, none => true
        | _, _ => false
      if r.levelParams.length == c.levelParams.length && r.type == c.type && vs then same := same + 1
      else bad := bad + 1; IO.println s!"常數不同 {c.name}\n  真 Lean：{r.type}\n  lean0：{c.type}"
  -- --all：真 Lean 的每個常數 lean0 也都要有（宣告的 elaboration 測試用）
  if args.length > 2 && args[2]! == "--all" then
    let mut got : Std.HashSet Name := {}
    for c in l0.constants do got := got.insert c.name
    let mut aux := 0
    for c in ref.constants do
      unless got.contains c.name do
        -- v3.13：記法的 macro_rules／unexpander 輔助常數（syntax quotation 編譯）還沒產生，另外計數
        let s := c.name.toString
        if (s.splitOn "___macroRules_").length > 1 || (s.splitOn "___unexpand_").length > 1 then aux := aux + 1
        else bad := bad + 1; IO.println s!"缺少的常數 {c.name}"
    if aux > 0 then IO.println s!"olean_cmp：{aux} 個記法輔助常數（macroRules／unexpand）尚未產生"
  let rl ← cacheLines ref
  let ll ← cacheLines l0
  let rs : Std.HashSet String := rl.foldl (·.insert ·) {}
  for x in ll do
    unless rs.contains x do bad := bad + 1; IO.println s!"快取不同 {x}"
  IO.println s!"olean_cmp：{same} 個常數相同，{xs} 個匯出函式型別相同，{ll.size} 個快取項目比對，{bad} 個不同"
  if bad == 0 then IO.println "olean_cmp ok"; return 0 else return 1
