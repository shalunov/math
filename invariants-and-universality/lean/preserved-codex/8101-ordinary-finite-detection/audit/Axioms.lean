import Lean
import Printed8101

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [`FD8101Category, `FD8101Measure, `FD8101Reindex, `Printed8101]
  IO.println s!"trust {env.header.trustLevel}"
  unless env.header.trustLevel == 0 do throwError "Nonzero trust level"
  for m in mods do
    unless env.header.moduleNames.contains m do throwError "Missing module {m}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains mod then
      for c in data.constNames do
        let some info := env.find? c | throwError "Missing {c}"
        if info.isUnsafe then throwError "Unsafe declaration {c}"
        if let .axiomInfo _ := info then throwError "Added axiom {c}"
        let deps ← collectAxioms c
        if !deps.all (allowed.contains ·) then throwError "Unexpected dependencies {c} {deps}"
        IO.println s!"checked\t{mod}\t{c}\t{String.intercalate "," (deps.toList.map toString)}"
        IO.println s!"direct\t{c}\t{String.intercalate "," (info.getUsedConstantsAsSet.toList.map toString)}"

#print FD.Part
#print FD.CBE
#print FD.Q
#print FD.q
#print FD.proj
#print FD.law
#print FD.qComplete
#print FD.qBorel
#print FD.CategoryTail
#print FD.MeasureTail
#print FD.Cyl
#print FD.Cover
#print FD.catSmall
#print FD.msSmall
#print FD.FiniteDetection.category_witness
#print FD.FiniteDetection.measure_witness
#print FD.printed_finite_detection_8_10_1
#print axioms FD.printed_finite_detection_8_10_1
