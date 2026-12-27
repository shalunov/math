import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`DouchaAmbientSpliceBudget16410, `DouchaRunAugmentedPivot16410]
  let modules := #[`Price16410, `PairAppend16410, `PairInduct16410, `PairCompose16410, `MixedFlatten16410]
  let named := #[`IU16410.DouchaMixed.price_refl, `IU16410.DouchaMixed.price_three, `IU16410.DouchaMixed.price_add, `IU16410.DouchaMixed.price_mono_left, `IU16410.DouchaMixed.price_mono_right, `IU16410.DouchaMixed.price_assoc, `IU16410.DouchaMixed.extend_map_read, `IU16410.DouchaMixed.append_word_value, `IU16410.DouchaMixed.append_budget, `IU16410.DouchaMixed.PairGraph.upper, `IU16410.DouchaMixed.charged_step, `IU16410.DouchaMixed.PairGraph.append, `IU16410.DouchaMixed.budget_step_pos, `IU16410.DouchaMixed.paired_induction, `IU16410.DouchaMixed.dRawTranslated, `IU16410.DouchaMixed.translated_graph, `IU16410.DouchaMixed.PairGraph.compose, `IU16410.DouchaMixed.PairGraph.identity, `IU16410.DouchaMixed.PairGraph.compare, `IU16410.DouchaMixed.PairGraph.left, `IU16410.DouchaMixed.PairGraph.right, `IU16410.DouchaMixed.PairGraph.split_both, `IU16410.DouchaMixed.decode_embedded, `IU16410.DouchaMixed.no_empty_edge, `IU16410.DouchaMixed.flatten_paired_tests, `IU16410.DouchaMixed.flatten_graphs]
  IO.println s!"Public roots {base}"
  let env ← importModules (base.map fun m => {module := m}) {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    let path ← findOLean m
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing {m}"
    IO.println s!"{m} with {data.constants.size} constants"
    for ci in data.constants do
      if env.contains ci.name || decls.contains ci.name || ci.isUnsafe then
        throw <| IO.userError s!"Nonfresh or unsafe {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"New axiom {ci.name}"
      decls := decls.insert ci.name ci
  IO.println s!"Replaying {decls.size} new declarations at trust level zero"
  let checked ← env.toKernelEnv.replay decls
  for n in named do
    let some (.thmInfo t) := decls[n]? | throw <| IO.userError s!"Missing input theorem {n}"
    let some (.thmInfo c) := checked.find? n | throw <| IO.userError s!"Missing output theorem {n}"
    unless c.type == t.type && c.value == t.value do
      throw <| IO.userError s!"Type or proof changed for {n}"
    IO.println s!"PASS Lean.Kernel.Environment.replay {n} with unchanged type and proof"
