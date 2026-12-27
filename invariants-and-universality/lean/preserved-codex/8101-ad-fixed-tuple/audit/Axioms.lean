import Lean
import IU8101ADPrefix

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [`IU8101Quotient, `IU8101PointCodes, `IU8101ADArray, `IU8101ADPrefix]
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

#check IU641.FO.countable_choice_reals
#print axioms IU641.FO.countable_choice_reals
open IU8101.FO
#print IU8101.FO.Part
#print IU8101.FO.Q
#print IU8101.FO.q
#print IU8101.FO.Family
#print IU8101.FO.Presented
#print IU8101.FO.DenseMetric
#print IU8101.FO.code
#print IU8101.FO.row
#print IU8101.FO.decode
#print IU8101.FO.patch
#check IU8101.FO.fixed_tuple_array
#check IU8101.FO.q_onto
#check IU8101.FO.projection_onto
#print axioms IU8101.FO.fixed_tuple_array
#print axioms IU8101.FO.q_onto
#print axioms IU8101.FO.projection_onto
