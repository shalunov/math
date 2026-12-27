import Lean.Replay

/- Verification driver for the new §16.4.11 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`Corollary16411,
    `CohenConcreteExtension16410,
    `SINMetrization16410]
  let modules := #[`LargePower16411,
    `MetricFamily16411,
    `UniversalPower16411,
    `SameFilter16411,
    `ConcreteCorollary16411]
  let named := #[`IU16411.Top.second_point,
    `IU16411.Top.boolean_cube,
    `IU16411.Top.large_power,
    `IU16411.Top.power_nonmetric,
    `IU16411.Top.metric_family,
    `IU16411.Top.separating_metric_family,
    `IU16411.no_metrizable_host,
    `IU16411.universal_nonmetric,
    `IU16411.power_from_metric,
    `IU16411.UniversalPower.universal,
    `IU16411.small_separating_family,
    `IU16411.central_test,
    `IU16411.CentralTest.negative,
    `IU16411.metric_inputs_iff,
    `IU16411.on_extension,
    `IU16411.same_filter,
    `IU16411.prepared_comparison,
    `IU16411.concrete_comparison
,
    `IU16411.beyond_metrizable_concrete_conditional]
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
