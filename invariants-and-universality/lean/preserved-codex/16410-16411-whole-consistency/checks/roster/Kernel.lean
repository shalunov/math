import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`SignedAmalgam16410]
  let modules := #[`WordCard16410, `DiagramBound16410, `ChartPrefix16410, `PrefixRoster16410]
  let named := #[`IU16410.DouchaMixed.omega_sub, `IU16410.DouchaMixed.prod_small, `IU16410.DouchaMixed.finite_functions_small, `IU16410.DouchaMixed.signed_size, `IU16410.DouchaMixed.raw_of_cuts, `IU16410.DouchaMixed.dRawDomain, `IU16410.DouchaMixed.domain_iff, `IU16410.DouchaMixed.cut_space, `IU16410.DouchaMixed.all_diagrams, `IU16410.DouchaMixed.small_level, `IU16410.DouchaMixed.sublevel_cut_bound, `IU16410.DouchaMixed.dOver, `IU16410.DouchaMixed.over_iff, `IU16410.DouchaMixed.dTestOver, `IU16410.DouchaMixed.test_over_iff, `IU16410.DouchaMixed.dSlice, `IU16410.DouchaMixed.slice_exists, `IU16410.DouchaMixed.slice_domain, `IU16410.DouchaMixed.slice_metric, `IU16410.DouchaMixed.over_mono, `IU16410.DouchaMixed.slice_nested, `IU16410.DouchaMixed.slice_unique, `IU16410.DouchaMixed.dLabelAt, `IU16410.DouchaMixed.prefix_nodes, `IU16410.DouchaMixed.succ_scope, `IU16410.DouchaMixed.prefix_count, `IU16410.DouchaMixed.branch_exists, `IU16410.DouchaMixed.Branch.index_eq, `IU16410.DouchaMixed.Branch.inj, `IU16410.DouchaMixed.Branch.agree_earlier, `IU16410.DouchaMixed.Branch.agree_diagram, `IU16410.DouchaMixed.prefix_roster]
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
