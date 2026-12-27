import Lean
import IU8101Sections

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [`IU8101Sections]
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


#print IU8101.FO.piChart
#check IU8101.FO.bounded_chart
#check IU8101.FO.finite_cylinder
#check IU8101.FO.join_quotient
#check IU8101.FO.section_table
#print axioms IU8101.FO.section_table
