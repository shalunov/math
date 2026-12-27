import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`SignedGraevCuts16410]
  let modules := #[`PivotAway16410, `FactorReturn16410, `ReducibleTape16410]
  let named := #[`IU16410.DouchaMixed.literal_unit, `IU16410.DouchaMixed.nat_first, `IU16410.DouchaMixed.alternate_pivot, `IU16410.DouchaMixed.pivot_away_in_factor, `IU16410.DouchaMixed.pivot_away, `IU16410.DouchaMixed.crossed_letter, `IU16410.DouchaMixed.prefix_in_factor, `IU16410.DouchaMixed.long_alternation, `IU16410.DouchaMixed.factor_tags, `IU16410.DouchaMixed.both_base_neighbors, `IU16410.DouchaMixed.reducible_or_base, `IU16410.DouchaMixed.simple_tape_neighbors]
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
