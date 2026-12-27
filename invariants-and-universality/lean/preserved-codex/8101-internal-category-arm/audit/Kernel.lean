import Lean
import IU8101CategoryDetection

open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  unless env.header.trustLevel == 0 do throwError "Nonzero trust level"
  let mods : List Name := [`IU8101ActualSections, `IU8101Approximation, `IU8101Baire, `IU8101BaireProperty, `IU8101Basis, `IU8101BasisOpen, `IU8101BlockInduction, `IU8101CategoryDetection, `IU8101CategoryHead, `IU8101Classifier, `IU8101ClosedFactors, `IU8101Conditional, `IU8101ContinuationLimit, `IU8101Continue, `IU8101Covers, `IU8101ErgodicJoin, `IU8101Factor, `IU8101FailedFamily, `IU8101Fresh, `IU8101Fusion, `IU8101GoodPrefix, `IU8101GoodStep, `IU8101KuratowskiUlam, `IU8101Local, `IU8101MissedBlocks, `IU8101OneCoordinate, `IU8101OpenRows, `IU8101Opposite, `IU8101Plan, `IU8101Relative, `IU8101RestrictIdeal, `IU8101SectionTests, `IU8101Small, `IU8101Split, `IU8101SplitFactor, `IU8101Subproduct, `IU8101SubproductEvent, `IU8101ThinSections, `IU8101Transition, `IU8101Unbounded, `IU8101Witness]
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
