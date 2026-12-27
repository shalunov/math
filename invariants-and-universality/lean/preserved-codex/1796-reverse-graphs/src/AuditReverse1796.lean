import DenseReceiver1796

#check IU1796.ReverseGraphs.value_inside
#print axioms IU1796.ReverseGraphs.value_inside
#check IU1796.ReverseGraphs.graph_list
#print axioms IU1796.ReverseGraphs.graph_list
#check IU1796.ReverseGraphs.graph_readback
#print axioms IU1796.ReverseGraphs.graph_readback
#check IU1796.ReverseGraphs.graph_closure
#print axioms IU1796.ReverseGraphs.graph_closure
#check IU1796.ReverseGraphs.color_domain
#print axioms IU1796.ReverseGraphs.color_domain
#check IU1796.ReverseGraphs.dense_graph
#print axioms IU1796.ReverseGraphs.dense_graph
#check IU1796.ReverseGraphs.neighborhood_graph
#print axioms IU1796.ReverseGraphs.neighborhood_graph
#check IU1796.ReverseGraphs.reverse_graphs
#print axioms IU1796.ReverseGraphs.reverse_graphs
#check IU1796.ReverseGraphs.product_graph
#print axioms IU1796.ReverseGraphs.product_graph
#check IU1796.ReverseGraphs.same_filter_readback
#print axioms IU1796.ReverseGraphs.same_filter_readback

open Lean in
run_cmd do
  let env ← getEnv
  let mods := #[`GraphRecovery1796, `DenseGraph1796, `DenseReceiver1796]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let names := env.header.moduleNames
  logInfo m!"Environment trust level {env.header.trustLevel}"
  for (decl, _) in env.constants do
    let some i := env.getModuleIdxFor? decl | continue
    let mod := names[i.toNat]!
    unless mods.contains mod do continue
    let axioms ← collectAxioms decl
    for a in axioms do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"Checked declaration {mod} {decl} {axioms}"
    seen := seen.insert mod
    count := count + 1
  for mod in mods do
    unless seen.contains mod do throwError "Missing proof module {mod}"
  logInfo m!"Standard axiom audit passed on {count} declarations in {mods.size} new proof modules."
  for mod in names, entry in env.header.moduleData do
    let deps := String.intercalate "," (entry.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable module {mod} imports {deps}"
