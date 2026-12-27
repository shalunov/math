import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`BranchProjection16410]
  let modules := #[`InternalChain16410, `PartialCuts16410, `ExtendPartial16410]
  let named := #[`IU16410.DouchaMixed.dInitialRule, `IU16410.DouchaMixed.dFits, `IU16410.DouchaMixed.before_iff, `IU16410.DouchaMixed.first_index, `IU16410.DouchaMixed.rule_unique, `IU16410.DouchaMixed.internal_maximal_chain, `IU16410.DouchaMixed.change_table, `IU16410.DouchaMixed.dRawChart, `IU16410.DouchaMixed.raw_chart_iff, `IU16410.DouchaMixed.dRawBranch, `IU16410.DouchaMixed.raw_branch_iff, `IU16410.DouchaMixed.dRawClosed, `IU16410.DouchaMixed.raw_closed_iff, `IU16410.DouchaMixed.dRawMatch, `IU16410.DouchaMixed.raw_match_iff, `IU16410.DouchaMixed.partial_set, `IU16410.DouchaMixed.slice_of_agree, `IU16410.DouchaMixed.Projection.branch_partial, `IU16410.DouchaMixed.union_two, `IU16410.DouchaMixed.extend_by_branch]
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
