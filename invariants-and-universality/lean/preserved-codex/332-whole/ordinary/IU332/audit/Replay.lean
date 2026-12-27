import Lean.Replay
import Lean.Environment

/-! Replay exactly the new modules of §3.3.2 (direct comparability).
Only the direct outside dependencies are loaded into the starting environment.
The audit refuses empty batches, shadowed constants, project axioms, placeholder
proofs, and declarations which Lean.Replay would skip. -/
open Lean

def main (args : List String) : IO Unit := do
  let [rootsFile, orderFile] := args | throw (IO.userError "expected roots and order")
  initSearchPath (← findSysroot)
  let roots ← IO.FS.lines rootsFile
  let imports : Array Import := roots.map fun s => { module := s.toName }
  let base ← importModules imports {}
  let mut env := base.toKernelEnv
  let modules ← IO.FS.lines orderFile
  let mut checked := 0
  let mut thms := 0
  for m in modules do
    let parts ← readModuleDataParts #[System.FilePath.mk (m ++ ".olean")]
    let #[(data, _)] := parts | throw (IO.userError s!"unexpected module parts in {m}")
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut proofs := 0
    for ci in data.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throw (IO.userError s!"project axiom {n}")
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"would skip {n}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw (IO.userError s!"placeholder {n}")
      if (env.find? n).isSome || batch.contains n then throw (IO.userError s!"duplicate {n}")
      if let .thmInfo _ := ci then proofs := proofs + 1
      batch := batch.insert n ci
    if proofs == 0 || batch.size != data.constNames.size then
      throw (IO.userError s!"empty theorem list or incomplete batch in {m}")
    env ← env.replay batch
    for n in data.constNames do
      unless (env.find? n).isSome do throw (IO.userError s!"missing {n}")
    IO.println s!"{m}   constants {batch.size}   theorem entries {proofs}   replay OK"
    checked := checked + batch.size
    thms := thms + proofs
  for n in [`InvariantsUniversality.CountArity.rooted_iff, `InvariantsUniversality.CountArity.literal, `InvariantsUniversality.CountArity.countable_readout] do
    unless (env.find? n).isSome && (base.find? n).isNone do
      throw (IO.userError s!"target absent or already in base {n}")
    IO.println s!"new target checked   {n}"
  IO.println s!"{modules.size} modules   {checked} constants   {thms} theorem entries   skipped 0   project axioms 0"
