import Lean.Replay

/- Verification driver for the new §16.4.11 modules over their imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[`BeyondMetrizableJoin, `FixedResult16410]
  let modules := #[`Core16411,
    `Basis16411,
    `Pointwise16411,
    `Grid16411,
    `Product16411,
    `Scale16411,
    `Relation16411,
    `Quotient16411,
    `Uniform16411,
    `Metric16411,
    `Density16411,
    `Roster16411,
    `Pseudometric16411,
    `InternalTopology16411,
    `Transfer16411,
    `Corollary16411]
  let named := #[`IU16411.Top.meet,
    `IU16411.Top.empty_sub,
    `IU16411.Top.eq_sub,
    `IU16411.Top.meet_open,
    `IU16411.Top.locally_open,
    `IU16411.Top.rdom,
    `IU16411.Top.rat,
    `IU16411.Top.indexed,
    `IU16411.Top.basic_section,
    `IU16411.Top.generate,
    `IU16411.Top.Base.ind,
    `IU16411.Top.span,
    `IU16411.Top.Span.opened,
    `IU16411.Top.Span.closed,
    `IU16411.Top.Span.unions,
    `IU16411.Top.Base.small,
    `IU16411.Top.Pointwise.ev,
    `IU16411.Top.const_map,
    `IU16411.Top.pointwise,
    `IU16411.Top.cyl,
    `IU16411.Top.grid,
    `IU16411.Top.Grid.full,
    `IU16411.Top.Grid.sub,
    `IU16411.Top.Grid.meet,
    `IU16411.Top.Grid.initial,
    `IU16411.Top.Grid.group,
    `IU16411.Top.stable,
    `IU16411.Top.Grid.sin,
    `IU16411.Top.Grid.weight,
    `IU16411.Top.powers,
    `IU16411.Top.zero,
    `IU16411.Top.nextN,
    `IU16411.Top.Scale.opened,
    `IU16411.Top.Scale.desc,
    `IU16411.Top.Scale.anti,
    `IU16411.Top.Scale.common,
    `IU16411.Top.Near.mono,
    `IU16411.Top.Near.symm,
    `IU16411.Top.Near.left,
    `IU16411.Top.Scale.refl,
    `IU16411.Top.Scale.tri,
    `IU16411.Top.Scale.right,
    `IU16411.Top.Scale.flip,
    `IU16411.Top.Scale.neighborhood,
    `IU16411.Top.half,
    `IU16411.Top.close_iff,
    `IU16411.Top.Scale.kernel,
    `IU16411.Top.Scale.classes,
    `IU16411.Top.Raw.lift,
    `IU16411.Top.Raw.hom,
    `IU16411.Top.Scale.prod,
    `IU16411.Top.Scale.quotient,
    `IU16411.Top.records,
    `IU16411.Top.Scale.deep_in,
    `IU16411.Top.Scale.deep_nhds,
    `IU16411.Top.Scale.deep_same,
    `IU16411.Top.Raw.ball,
    `IU16411.Top.Raw.window,
    `IU16411.Top.window_sub,
    `IU16411.Top.uniform,
    `IU16411.Top.Uniform.win_open,
    `IU16411.Top.Uniform.win,
    `IU16411.Top.Uniform.cont,
    `IU16411.Top.Uniform.group,
    `IU16411.Top.Uniform.first,
    `IU16411.Top.Uniform.metric,
    `IU16411.Top.centers,
    `IU16411.Top.Uniform.weight,
    `IU16411.Top.Uniform.refine,
    `IU16411.Top.steps,
    `IU16411.Top.Steps.scale,
    `IU16411.Top.bounded_codes,
    `IU16411.Top.records_D,
    `IU16411.Top.entry_D,
    `IU16411.Top.Steps.roster,
    `IU16411.Top.factors,
    `IU16411.Top.pullback,
    `IU16411.Top.pseudometric_refinement,
    `IU16411.internal_topology,
    `IU16411.internal_comparison,
    `IU16411.model_transfer,
    `IU16411.beyond_metrizable_hosts_16411]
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
