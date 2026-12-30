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

def localModule (m : Name) : Bool := (`FirstJump.Estimates).isPrefixOf m

def uses (c : ConstantInfo) : NameSet := Id.run do
  let mut ds := c.getUsedConstantsAsSet
  match c with
  | .inductInfo v => for n in v.all do ds := ds.insert n
  | .quotInfo _ => ds := ds.insert `Quot |>.insert `Eq
  | _ => pure ()
  return ds

def roots := [`FirstJump.Estimates.receive,
  `FirstJump.Estimates.selected_estimates,
  `FirstJump.Estimates.estimates_for,
  `FirstJump.Estimates.selected_bounds,
  `FirstJump.Estimates.estimate_at,
  `FirstJump.Estimates.finite_continuous,
  `FirstJump.Estimates.upper_continuous,
  `FirstJump.Estimates.separate_uniform,
  `FirstJump.Estimates.separate_at,
  `FirstJump.Estimates.bound_at,
  `FirstJump.Estimates.sup_bound_at,
  `FirstJump.Estimates.average_at,
  `FirstJump.Estimates.density_real,
  `FirstJump.Estimates.strip_marginal,
  `FirstJump.Estimates.coded_representatives,
  `FirstJump.Estimates.coded_estimate,
  `FirstJump.Estimates.coding_rows,
  `FirstJump.Estimates.coding_history,
  `FirstJump.Estimates.coding_change,
  `FirstJump.Estimates.level_stage,
  `FirstJump.Estimates.expectation_eq,
  `FirstJump.Estimates.tapeMean_eq,
  `FirstJump.Estimates.prefixPair_mass,
  `FirstJump.Estimates.prefixPair_pos,
  `FirstJump.Estimates.estimate_tape,
  `FirstJump.Estimates.separate_tape,
  `FirstJump.Estimates.estimate,
  `FirstJump.Estimates.separate,
  `FirstJump.Estimates.separate_all,
  `FirstJump.Estimates.separation_bound,
  `FirstJump.Estimates.conditional_lower,
  `FirstJump.Estimates.finiteMean_eq,
  `FirstJump.Estimates.mean_eq_conditional,
  `FirstJump.Estimates.Selector.integrable_A,
  `FirstJump.Estimates.Selector.integral_abs_A,
  `FirstJump.Estimates.Selector.joint,
  `FirstJump.Estimates.Selector.marginal,
  `FirstJump.Estimates.Selector.average,
  `FirstJump.Estimates.Selector.chosen,
  `FirstJump.Estimates.Selector.blank,
  `FirstJump.Estimates.Stage.representatives,
  `FirstJump.Estimates.Stage.raw_continuous,
  `FirstJump.Estimates.raw_step,
  `FirstJump.Estimates.fatou_lower,
  `FirstJump.Estimates.lower,
  `FirstJump.Estimates.eventually_settled,
  `FirstJump.Estimates.uniform_limit,
  `FirstJump.Estimates.prefix_mass]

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
  Lean.withImportModules #[{module := `FirstJump.Estimates}] {} fun env =>
    Atlas.run env (args.headD ".") (args.contains "--replay")
