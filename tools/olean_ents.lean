-- 印出 .olean 裡 lean0 會寫的那些環境擴充的項目（每行一筆，排序後可與真 Lean 的比對）。
-- 用法：lean --run tools/olean_ents.lean X.olean | sort
import Lean
open Lean Meta

def kstr (k : DiscrTree.Key) : String :=
  match k with
  | .star => "*"
  | .other => "other"
  | .lit (.natVal n) => s!"lit {n}"
  | .lit (.strVal x) => s!"lit {repr x}"
  | .fvar _ _ => "fvar"
  | .const n a => s!"{n}/{a}"
  | .arrow => "->"
  | .proj n i a => s!"proj {n} {i} {a}"

unsafe def main (args : List String) : IO Unit := do
  let (md, _) ← readModuleData args[0]!
  for (n, es) in md.entries do
    let s := n.toString
    for e in es do
      if s == "reducibilityCore" then
        let (a, b) : Name × ReducibilityStatus := unsafeCast e
        IO.println s!"red {a} {repr b}"
      else if s == "Lean.protectedExt" || s == "Lean.auxRecExt" || s == "_private.Lean.Namespace.0.Lean.namespacesExt"
          || s == "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt" || s == "Lean.Meta.completionBlackListExt"
          || s == "Lean.defeqAttr" || s == "Lean.backwardDefeqAttr" then
        let a : Name := unsafeCast e
        IO.println s!"{s} {a}"
      else if s == "Lean.Compiler.implementedByAttr" then
        let (a, b) : Name × Name := unsafeCast e
        IO.println s!"{s} {a} {b}"
      else if s == "Lean.Compiler.inlineAttrs" then
        let (a, b) : Name × Compiler.InlineAttributeKind := unsafeCast e
        IO.println s!"inline {a} {b.ctorIdx}"
      else if s == "Lean.classExtension" then
        let a : ClassEntry := unsafeCast e
        IO.println s!"class {a.name} {a.outParams} {a.outLevelParams}"
      else if s == "Lean.projectionFnInfoExt" then
        let (a, b) : Name × ProjectionFunctionInfo := unsafeCast e
        IO.println s!"proj {a} {b.ctorName} {b.numParams} {b.i} {b.fromClass}"
      else if s == "Lean.Meta.simpExtension" then
        let a0 : ScopedEnvExtension.Entry SimpEntry := unsafeCast e
        let a := match a0 with
          | .global x => x
          | .scoped _ x => x
        match a with
        | .thm t => IO.println s!"simp thm keys={t.keys.map kstr} lps={t.levelParams} proof={t.proof} prio={t.priority} post={t.post} perm={t.perm} origin={t.origin.key} rfl={t.rfl} brfl={t.backwardRfl}"
        | .toUnfold n => IO.println s!"simp toUnfold {n}"
        | .toUnfoldThms n ts => IO.println s!"simp toUnfoldThms {n} {ts}"
      else if s == "Lean.Meta.instanceExtension" then
        let a : ScopedEnvExtension.Entry InstanceEntry := unsafeCast e
        match a with
        | .global i => IO.println s!"inst {i.globalName?} keys {i.keys.map kstr} val {i.val} prio {i.priority} so {i.synthOrder}"
        | _ => IO.println "inst scoped"
      else if s == "Lean.noConfusionExt" then
        let (a, b) : Name × NoConfusionInfo := unsafeCast e
        match b with
        | .regular ar l r => IO.println s!"nc {a} regular {ar} {l} {r}"
        | .perCtor ar f => IO.println s!"nc {a} perCtor {ar} {f}"
      else if s == "Lean.Meta.Match.Extension.extension" then
        let a : Match.Extension.Entry := unsafeCast e
        IO.println s!"match {a.name} {a.info.numParams} {a.info.numDiscrs} {a.info.altInfos.map (fun x => (x.numFields, x.numOverlaps, x.hasUnitThunk))} {a.info.uElimPos?} {a.info.discrInfos.map (fun d => d.hName?)}"
      else if s == "recExt" then
        let a : Name := unsafeCast e
        IO.println s!"recExt {a}"
      else if s == "Lean.Elab.Structural.eqnInfoExt" then
        let (a, b) : Name × Elab.Structural.EqnInfo := unsafeCast e
        IO.println s!"eqn {a} {b.declName} {b.levelParams} {b.declNames} recArgPos {b.recArgPos} fixed {b.fixedParamPerms.numFixed} {b.fixedParamPerms.perms} {b.fixedParamPerms.revDeps} type {hash b.type} value {hash b.value}"
