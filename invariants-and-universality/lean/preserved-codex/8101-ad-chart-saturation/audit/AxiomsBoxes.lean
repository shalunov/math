import Lean
import IU8101Boxes

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [`IU8101FrozenHead, `IU8101Continuation, `IU8101Boxes]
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


#print IU8101.FO.hold
#print IU8101.FO.Pass
#print IU8101.FO.Within
#check IU8101.FO.CBER.holdHead
#check IU8101.FO.hold_eq
#check IU8101.FO.failure_cylinder
#print axioms IU8101.FO.failure_cylinder
#check IU8101.FO.boxes_table
#print axioms IU8101.FO.boxes_table
