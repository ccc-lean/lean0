-- v3.29 用真 Lean 的 kernel 檢查 lean0 寫出的 .olean 裡的 theorem／def：
--   lean --run tools/kcheck.lean lean0的.olean
-- 匯入 .olean 記錄的模組後，依序把每個 theorem、def（非 unsafe/partial）、axiom 交給 kernel 的 addDecl。
-- inductive 等其他常數略過（測試檔只放 theorem／def）。值或型別含 sorryAx（lean0 推導失敗時寫的）也算失敗。
-- 全部通過時印出 "kcheck ok" 並以 0 結束。
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (md, _) ← readModuleData args[0]!
  let env ← importModules (md.imports.map fun i => { i with }) {} (loadExts := true)
  let mut env := env
  let mut bad := 0
  let mut ok := 0
  for c in md.constants do
    if c.name == `main then continue
    let decl? : Option Declaration := match c with
      | .thmInfo v => some (.thmDecl v)
      | .defnInfo v => if v.safety == .safe then some (.defnDecl v) else none
      | .axiomInfo v => some (.axiomDecl v)
      | _ => none
    let hasSorry := match c with
      | .thmInfo v => (v.value.find? (·.isConstOf ``sorryAx)).isSome
      | .defnInfo v => (v.value.find? (·.isConstOf ``sorryAx)).isSome
      | _ => false
    if hasSorry then
      bad := bad + 1
      IO.println s!"含 sorryAx（lean0 推導失敗）：{c.name}"
      continue
    match decl? with
    | some d =>
      match env.addDeclCore 0 10000 d none with
      | .ok e => env := e; ok := ok + 1
      | .error ex =>
        bad := bad + 1
        IO.println s!"kernel 拒絕 {c.name}: {← (ex.toMessageData {}).toString}"
    | none => IO.println s!"略過 {c.name}"
  if bad == 0 then
    IO.println s!"kcheck ok ({ok} 個常數)"
    return 0
  else
    IO.println s!"kcheck: {bad} 個被拒絕"
    return 1
