import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`MixedFlatten16410]
  let modules := #[`SignedClosure16410, `RoundedPair16410, `PairReach16410, `SignedGraevCuts16410]
  let named := #[`IU16410.DouchaMixed.signed_closure, `IU16410.DouchaMixed.signed_split_singleton, `IU16410.DouchaMixed.price_strict_left, `IU16410.DouchaMixed.price_swap, `IU16410.DouchaMixed.dInnerCut, `IU16410.DouchaMixed.inner_cut_graph, `IU16410.DouchaMixed.unmix_row, `IU16410.DouchaMixed.PairGraph.rounded, `IU16410.DouchaMixed.PairGraph.symm, `IU16410.DouchaMixed.reach_set, `IU16410.DouchaMixed.PairGraph.reach_left, `IU16410.DouchaMixed.PairGraph.reach_right, `IU16410.DouchaMixed.PairGraph.reach_mul, `IU16410.DouchaMixed.signed_pair_reach, `IU16410.DouchaMixed.word_cancel_left, `IU16410.DouchaMixed.word_cancel_right, `IU16410.DouchaMixed.word_cancel_inverse, `IU16410.DouchaMixed.PairGraph.metric_cuts, `IU16410.DouchaMixed.metric_cuts_congr, `IU16410.DouchaMixed.signed_graev_cut]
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
