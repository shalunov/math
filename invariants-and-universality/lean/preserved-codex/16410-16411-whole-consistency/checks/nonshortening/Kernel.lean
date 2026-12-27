import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`TapeNormalize16410]
  let modules := #[`JoinRows16410, `JoinBudget16410, `TapeShorten16410, `TapeMinimum16410, `Nonshortening16410]
  let named := #[`IU16410.DouchaMixed.join_rows, `IU16410.DouchaMixed.join_scan, `IU16410.DouchaMixed.join_product, `IU16410.DouchaMixed.rc_inj, `IU16410.DouchaMixed.rc_pos, `IU16410.DouchaMixed.dRawCodeLE, `IU16410.DouchaMixed.code_le_iff, `IU16410.DouchaMixed.step_charge, `IU16410.DouchaMixed.step_after, `IU16410.DouchaMixed.copy_charge, `IU16410.DouchaMixed.price_next, `IU16410.DouchaMixed.price_double, `IU16410.DouchaMixed.budget_compare, `IU16410.DouchaMixed.join_budget, `IU16410.DouchaMixed.positive_tape, `IU16410.DouchaMixed.shorten_neighbors, `IU16410.DouchaMixed.middle_price, `IU16410.DouchaMixed.dRawAdmits, `IU16410.DouchaMixed.raw_admits_iff, `IU16410.DouchaMixed.min_tape_length, `IU16410.DouchaMixed.tape_admits_of_cut, `IU16410.DouchaMixed.scan_one, `IU16410.DouchaMixed.minimum_one, `IU16410.DouchaMixed.signed_nonshortening_unit, `IU16410.DouchaMixed.signed_nonshortening]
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
