import Lean
import IU8101ADPrefix

open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  unless env.header.trustLevel == 0 do throwError "Nonzero trust level"
  let mods : List Name := [`IU8101Quotient, `IU8101PointCodes, `IU8101ADArray, `IU8101ADPrefix]
  for m in mods do
    unless env.header.moduleNames.contains m do throwError "Missing module {m}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains mod then
      for n in data.constNames do
        let some (.thmInfo v) := env.find? n | continue
        if v.value.hasSorry || v.type.hasSorry then throwError "Bad proof {n}"
        let checked := { v with name := n ++ `check8101 }
        match env.toKernelEnv.addDecl opts (.thmDecl checked) with
        | .error _ => throwError "Kernel rejected {n}"
        | .ok _ => IO.println s!"PASS\t{mod}\t{n}"
