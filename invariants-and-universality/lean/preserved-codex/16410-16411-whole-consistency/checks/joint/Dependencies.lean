import Lean
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def closureOf (env : Kernel.Environment) (root : Name) : IO (Std.HashSet Name) := do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut ax : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe then throw <| IO.userError s!"Unsafe {n}"
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ =>
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"New axiom {n}"
      ax := ax.insert n
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  IO.println s!"{root}: {seen.size} declarations, stock axioms {ax.toArray}"
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `BeyondMetrizableComplete16411}] {} 0
  let mixed := #[`IU16410.DouchaMixed.isometric_host, `IU16410.DouchaMixed.signed_generator_hom,
    `IU16410.DouchaMixed.signed_nonshortening,`IU16410.DouchaMixed.signed_amalgam_full,
    `IU16410.DouchaMixed.flagged_descending, `IU16410.DouchaMixed.normalize_factor_tape,
    `IU16410.DouchaMixed.prefix_roster, `IU16410.DouchaMixed.universal_dense_signed,
    `IU16411.DenseHull.exists_dense_hull, `IU16411.weight_of_dense_centers,
    `IU16410.DouchaMixed.completion_weight, `IU16410.DouchaMixed.extend_dense_pair,
    `IU16410.DouchaMixed.section_zero, `IU16410.DouchaMixed.net_metric,
    `IU16410.SINMetric.original_sin_metrization]
  let shared := mixed ++ #[`IU16410.DouchaMixed.metric_inputs, `IU16410.internal_central_omission,
    `IU16410.CohenRealization.concrete_extension_realization]
  let fixed := `IU16410.fixed_cardinal_consistency_16410
  let whole := `IU16411.beyond_metrizable_complete_16411
  let joint := `IU16411.joint_consistency_contrast
  let comparison := #[`IU16410.CohenRealization.concrete_same_filter_preserved_continuum, `IU16411.power_from_metric, `IU16411.central_test, `IU16411.same_filter]
  for (n, names) in #[(`IU16410.DouchaMixed.metric_inputs,mixed),
    (fixed,shared ++ #[`IU16410.conZFC_to_consistent_gch,`IU16410.realized_contrast_16410]),
    (joint,shared ++ comparison ++ #[`IU16410.conZFC_to_consistent_gch]),
    (whole,shared ++ comparison ++ #[`IU16410.conZFC_to_consistent_gch, `IU16411.concrete_comparison,
      `IU16411.beyond_metrizable_concrete_conditional,
      `InvariantsUniversality.OmittedGroup.Metric.central_involution_nonseparation])] do
    let seen ← closureOf env.toKernelEnv n
    for name in names do
      unless seen.contains name do throw <| IO.userError s!"Missing {name} from {n}"
      IO.println s!"PASS {n} consumes {name}"
  IO.println "PASS dependency and stock-axiom checks"
