import Lean
import IU8101Windows

open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  unless env.header.trustLevel == 0 do throwError "Nonzero trust level"
  let mods : List Name := [`IU8101ADEnumeration, `IU8101ArrayCode, `IU8101BlockCount, `IU8101BlockEdge, `IU8101Borel, `IU8101BorelDef, `IU8101ChartRange, `IU8101Forward, `IU8101Metric, `IU8101MetricSquare, `IU8101NamedGraphs, `IU8101ProductOpen, `IU8101Pull, `IU8101Reconstruct, `IU8101Saturation, `IU8101Total, `IU8101Uniform, `IU8101Windows]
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
