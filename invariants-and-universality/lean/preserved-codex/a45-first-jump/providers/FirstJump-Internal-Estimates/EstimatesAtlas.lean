import Lean.Replay

/-! Adapted from the A.4.3 KernelAtlas.lean tool. This file is a stand-alone
checker, never imported by the proof. It replays the transitive closure
of the named results and all local theorems into an empty kernel environment. -/
open Lean
namespace Atlas

def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def localModule (m : Name) : Bool := (`FirstJump.Internal.Estimates).isPrefixOf m

def uses (c : ConstantInfo) : NameSet := Id.run do
  let mut ds := c.getUsedConstantsAsSet
  match c with
  | .inductInfo v => for n in v.all do ds := ds.insert n
  | .quotInfo _ => ds := ds.insert `Quot |>.insert `Eq
  | _ => pure ()
  return ds

def roots := [`FirstJump.Internal.Estimates.for_receiver,
  `FirstJump.Internal.Estimates.coded_receiver,
  `FirstJump.Internal.Estimates.key_lower,
  `FirstJump.Internal.Estimates.key_separation,
  `FirstJump.Internal.Estimates.key_outside,
  `FirstJump.Internal.Estimates.key_open,
  `FirstJump.Internal.Estimates.key_def,
  `FirstJump.Internal.Estimates.covered_target,
  `FirstJump.Internal.Estimates.observation_cover,
  `FirstJump.Internal.Estimates.live_match,
  `FirstJump.Internal.Estimates.live_hit,
  `FirstJump.Internal.Estimates.has_table,
  `FirstJump.Internal.Estimates.repack,
  `FirstJump.Internal.Estimates.partial_price,
  `FirstJump.Internal.Estimates.remap_price,
  `FirstJump.Internal.Estimates.separated_claim,
  `FirstJump.Internal.Estimates.true_price,
  `FirstJump.Internal.Estimates.finite_paid,
  `FirstJump.Internal.Estimates.transfer_face,
  `FirstJump.Internal.Estimates.paid,
  `FirstJump.Internal.Estimates.trial_charge,
  `FirstJump.Internal.Estimates.reduced,
  `FirstJump.Internal.Estimates.sample_finish,
  `FirstJump.Internal.Estimates.budget_finish,
  `FirstJump.Internal.Estimates.area_bound,
  `FirstJump.Internal.Estimates.padded,
  `FirstJump.Internal.Estimates.four_lanes,
  `FirstJump.Internal.Estimates.draw_le,
  `FirstJump.Internal.Estimates.code_cuts,
  `FirstJump.Internal.Estimates.cut_outside,
  `FirstJump.Internal.Estimates.cut_open,
  `FirstJump.Internal.Estimates.cutD,
  `FirstJump.Internal.Estimates.reaches,
  `FirstJump.Internal.Estimates.claimD,
  `FirstJump.Internal.Estimates.finite_formula,
  `FirstJump.Internal.Estimates.fiber_bound,
  `FirstJump.Internal.Estimates.word_address,
  `FirstJump.Internal.Estimates.separated_grid,
  `FirstJump.Internal.Estimates.local_joint,
  `FirstJump.Internal.Estimates.direct_separation,
  `FirstJump.Internal.Estimates.grid_tail,
  `FirstJump.Internal.Estimates.segment_bound,
  `FirstJump.Internal.Estimates.Frame.mean_internal,
  `FirstJump.Internal.Estimates.Frame.mean_initial,
  `FirstJump.Internal.Estimates.Frame.mean_change,
  `FirstJump.Internal.Estimates.Frame.post_score,
  `FirstJump.Internal.Estimates.Frame.pre_score,
  `FirstJump.Internal.Estimates.late_prefix,
  `FirstJump.Internal.Estimates.early_prefix,
  `FirstJump.Internal.Estimates.block_mass,
  `FirstJump.Internal.Estimates.canonical_layout,
  `FirstJump.Internal.Estimates.joined_null,
  `FirstJump.Internal.Estimates.all_matching,
  `FirstJump.Internal.Estimates.SelectorV.matches,
  `FirstJump.Internal.Estimates.receive_joined,
  `FirstJump.Internal.Estimates.reject_events,
  `FirstJump.Internal.Estimates.receive,
  `FirstJump.Internal.Estimates.separate_codes,
  `FirstJump.Internal.Estimates.separate,
  `FirstJump.Internal.Estimates.estimates,
  `FirstJump.Internal.Estimates.cauchy_on_strip,
  `FirstJump.Internal.Estimates.continuous_on_strip,
  `FirstJump.Internal.Estimates.ordered_limit,
  `FirstJump.Internal.Estimates.lower,
  `FirstJump.Internal.Estimates.slice_ae,
  `FirstJump.Internal.Estimates.selected_lower,
  `FirstJump.Internal.Estimates.model_fatou,
  `FirstJump.Internal.Estimates.fatou,
  `FirstJump.Internal.Estimates.on_compact,
  `FirstJump.Internal.Estimates.nested_price,
  `FirstJump.Internal.Estimates.pull_null,
  `FirstJump.Internal.Estimates.pull_open,
  `FirstJump.Internal.Estimates.pull_cylinder,
  `FirstJump.Internal.Estimates.Decoder.realize,
  `FirstJump.Internal.Estimates.readings.mass,
  `FirstJump.Internal.Estimates.scalar_regular,
  `FirstJump.Internal.Estimates.scalar_marginal,
  `FirstJump.Internal.Estimates.scalar_joint,
  `FirstJump.Internal.Estimates.scalar_local,
  `FirstJump.Internal.Estimates.steady_uniform,
  `FirstJump.Internal.Estimates.Layout.legal,
  `FirstJump.Internal.Estimates.Layout.loss,
  `FirstJump.Internal.Estimates.Layout.price_local,
  `FirstJump.Internal.Estimates.Compatible.grids,
  `FirstJump.Internal.Estimates.Grids.finite,
  `FirstJump.Internal.Estimates.StepGrid.change,
  `FirstJump.Internal.Estimates.StartGrid.initial,
  `FirstJump.Internal.Estimates.DropGrid.restrict,
  `FirstJump.Internal.Estimates.prefix_cost,
  `FirstJump.Internal.Estimates.front_fixed,
  `FirstJump.Internal.Estimates.envelope_point,
  `FirstJump.Internal.Estimates.envelope_mass,
  `FirstJump.Internal.Estimates.envelope_bound,
  `FirstJump.Internal.Estimates.start_point,
  `FirstJump.Internal.Estimates.start_bound,
  `FirstJump.Internal.Estimates.Frame.Legal.table,
  `FirstJump.Internal.Estimates.Frame.Legal.credit,
  `FirstJump.Internal.Estimates.Address.bound_sum,
  `FirstJump.Internal.Estimates.joint_average,
  `FirstJump.Internal.Estimates.marginal_average,
  `FirstJump.Internal.Estimates.joint_price,
  `FirstJump.Internal.Estimates.marginal_price,
  `FirstJump.Internal.Estimates.sample_drift,
  `FirstJump.Internal.Estimates.separate_uniform,
  `FirstJump.Internal.Estimates.reject_all,
  `FirstJump.Internal.Estimates.continuous_limit,
  `FirstJump.Internal.Estimates.underD,
  `FirstJump.Internal.Estimates.overD,
  `FirstJump.Internal.Estimates.cuts_ordered,
  `FirstJump.Internal.Estimates.located,
  `FirstJump.Internal.Estimates.under_iff,
  `FirstJump.Internal.Estimates.uniform_cauchy,
  `FirstJump.Internal.Estimates.telescope,
  `FirstJump.Internal.Estimates.Selector.tabulate,
  `FirstJump.Internal.Estimates.Selector.full,
  `FirstJump.Internal.Estimates.Selector.blank,
  `FirstJump.Internal.Estimates.Selector.Matches.cell,
  `FirstJump.Internal.Estimates.cap_ae,
  `FirstJump.Internal.Estimates.interchange,
  `FirstJump.Internal.Estimates.weighted_bound]

def run (env : Environment) (out : String) (replay : Bool) : IO Unit := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut named : Array Name := #[]
  let mut axs : NameSet := {}
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if localModule m then
      count := count + 1
      for c in data.constants do
        if c.isTheorem then todo := c.name :: todo
  IO.println s!"{count} local modules in the receiving environment"
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some c := env.toKernelEnv.find? n | throw (IO.userError s!"unknown {n}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsafe or partial {n}")
    if let .axiomInfo _ := c then axs := axs.insert n
    if localModule (owner env n) then named := named.push n
    seen := seen.insert n c
    for d in uses c do unless seen.contains d do todo := d :: todo
  IO.println s!"{seen.size} declarations in the transitive closure including {named.size} local"
  IO.println s!"Axioms in the closure: {axs.toList}"
  for a in axs do unless [`propext,`Classical.choice,`Quot.sound].contains a do
    throw (IO.userError s!"extra axiom {a}")
  let file ← IO.FS.Handle.mk (out ++ "/terms.tsv") .write
  file.putStrLn "module\tname\tkind\tdirect local dependencies"
  for n in named.qsort Name.lt do
    let c := seen[n]!
    let ds := (uses c).toList.filter fun k => localModule (owner env k)
    let k := if c.isTheorem then "theorem" else "constant"
    file.putStrLn s!"{owner env n}\t{n}\t{k}\t{String.intercalate " " (ds.map toString)}"
  file.flush
  if replay then
    IO.println "Starting Kernel.Environment.replay with an empty environment"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay seen
    for n in seen.keys do
      let some info := checked.find? n | throw (IO.userError s!"no declaration {n}")
      unless info.type == seen[n]!.type do throw (IO.userError s!"type mismatch {n}")
    for n in roots do
      unless (checked.find? n).any (·.isTheorem) do throw (IO.userError s!"missing target {n}")
      IO.println s!"Checked {n}"
    IO.println "Fresh kernel replay and type comparison exit 0"

end Atlas

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `FirstJump.Internal.Estimates}] {} fun env =>
    Atlas.run env (args.headD ".") (args.contains "--replay")
