module
import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Environment
import Lean.Setup
open Lean

/-- Replay the entire thirteenth-pass delta at trust level zero on the
previously checked twelfth-pass environment. -/
public unsafe def main (args : List String) : IO Unit := do
  let [config] := args | throw <| IO.userError "expected import artifact manifest"
  initSearchPath (← findSysroot)
  let setup ← ModuleSetup.load config
  let names := #[`Scalar13, `Terms13, `Cuts13, `Regular13, `Partition13, `Packets13, `Affine13, `Lipschitz13, `Selector13, `Speed13, `Inverse13, `Curves13, `Fibres13, `Enumeration13, `Atlas13, `Slabs13, `Dilations13, `Carrier13, `Frontier13]
  let mut allImports : Array Import := #[]
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for n in names do
    let f ← findOLean n
    let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
      OLeanLevel.private.adjustFileName f]
    if h : parts.size = 3 then
      let publicData := parts[0].1
      let data := parts[2].1
      allImports := allImports ++ publicData.imports.filter (fun i => !names.contains i.module)
      IO.println s!"{n}: {data.constants.size} constants from {f}"
      unless data.constNames.size == data.constants.size do
        throw <| IO.userError "invalid constant table"
      for k in data.constNames, ci in data.constants do
        if newConstants.contains k then
          throw <| IO.userError s!"duplicate declaration {k}"
        newConstants := newConstants.insert k ci
    else throw <| IO.userError "missing private data"
  for (nm, ci) in newConstants do
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"unexpected project axiom {nm}"
    for dep in ci.getUsedConstantsAsSet do
      if newConstants.contains dep || dep.toString.startsWith "EAC." then
        IO.println s!"edge13 {nm} {dep}"
  IO.println "No delta axiom declarations"
  let (_, st) ← (importModulesCore allImports .exported setup.importArts).run
  let env ← finalizeImport st allImports {} 0 false false (level := .exported) (isModule := true)
  for n in names do
    if env.header.moduleNames.contains n then
      throw <| IO.userError s!"delta module in base {n}"
  IO.println s!"Base: {env.header.moduleNames.size} imports. Replaying {newConstants.size} constants"
  discard <| env.toKernelEnv.replay newConstants
  IO.println "Joint kernel replay passed"
