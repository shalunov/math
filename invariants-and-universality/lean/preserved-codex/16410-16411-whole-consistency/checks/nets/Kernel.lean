import Lean.Replay

/- Verification driver for the new §16.4.10 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`UniversalSigned16410]
  let modules := #[`CauchyControl16410, `CauchyCodes16410, `CauchyOps16410, `CauchyGroup16410]
  let named := #[`IU16410.DouchaMixed.tiny, `IU16410.DouchaMixed.rmin, `IU16410.DouchaMixed.pad_price, `IU16410.DouchaMixed.mul_control, `IU16410.DouchaMixed.inv_control, `IU16410.DouchaMixed.EventuallyR.and, `IU16410.DouchaMixed.EventuallyR.imp, `IU16410.DouchaMixed.EventuallyR.hit, `IU16410.DouchaMixed.rc_mem, `IU16410.DouchaMixed.CauchyR.val, `IU16410.DouchaMixed.dRawCauchyR, `IU16410.DouchaMixed.val_test, `IU16410.DouchaMixed.cauchy_space, `IU16410.DouchaMixed.dRawLim, `IU16410.DouchaMixed.lim_graph, `IU16410.DouchaMixed.pointwise_prod, `IU16410.DouchaMixed.net_prod, `IU16410.DouchaMixed.net_inv, `IU16410.DouchaMixed.net_const, `IU16410.DouchaMixed.net_group]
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
