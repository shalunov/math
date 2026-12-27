import Lean
import IU8101Windows

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [`IU8101ADEnumeration, `IU8101ArrayCode, `IU8101BlockCount, `IU8101BlockEdge, `IU8101Borel, `IU8101BorelDef, `IU8101ChartRange, `IU8101Forward, `IU8101Metric, `IU8101MetricSquare, `IU8101NamedGraphs, `IU8101ProductOpen, `IU8101Pull, `IU8101Reconstruct, `IU8101Saturation, `IU8101Total, `IU8101Uniform, `IU8101Windows]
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


#check IU8111DC.LN.lusin_novikov
#check IU8111.ad_choice
#check IU8111.dc_choice
#check IU821FO.real_choice
#print IU8101.FO.Metric
#print IU8101.FO.Polish
#print IU8101.FO.CBER
#print IU8101.FO.CountableAt
#print IU8101.FO.RangeTest
#print IU8101.FO.Edge
#print IU8101.FO.BlockEdge
#print IU8101.FO.Joint
#print IU8101.FO.Enumerates
#print IU8101.FO.Names
#check IU8101.FO.ad_enumeration
#print axioms IU8101.FO.ad_enumeration
#check IU8101.FO.reconstruct
#print axioms IU8101.FO.reconstruct
#check IU8101.FO.image_borel
#print axioms IU8101.FO.image_borel
#check IU8101.FO.inverse_open
#print axioms IU8101.FO.inverse_open
#check IU8101.FO.edge_test
#print axioms IU8101.FO.edge_test
#check IU8101.FO.array_image
#print axioms IU8101.FO.array_image
#check IU8101.FO.block_read
#print axioms IU8101.FO.block_read
#check IU8101.FO.block_countable
#print axioms IU8101.FO.block_countable
#check IU8101.FO.joint_iff
#print axioms IU8101.FO.joint_iff
#check IU8101.FO.finite_graphs
#print axioms IU8101.FO.finite_graphs
#check IU8101.FO.graph_coverage
#print axioms IU8101.FO.graph_coverage
#check IU8101.FO.slot_test
#print axioms IU8101.FO.slot_test
#check IU8101.FO.finite_saturation
#print axioms IU8101.FO.finite_saturation
#check IU8101.FO.total_graphs
#print axioms IU8101.FO.total_graphs
#check IU8101.FO.uniform_enumerations
#print axioms IU8101.FO.uniform_enumerations
#check IU8101.FO.all_windows
#print axioms IU8101.FO.all_windows
#check IU8101.FO.fixed_tuple_windows
#print axioms IU8101.FO.fixed_tuple_windows
