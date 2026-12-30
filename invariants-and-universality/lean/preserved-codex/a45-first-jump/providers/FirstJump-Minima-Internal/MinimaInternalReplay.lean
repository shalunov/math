import Lean.Replay

/-! Offline verification tool. This file is never imported by any proof.
Load the checked client modules, collect transitive dependencies from
kernel declaration types and bodies, and send the resulting declarations
to the same empty-environment kernel replay routine as leanchecker --fresh.
Include the other inductives of each mutual block and their constructors. -/
open Lean
namespace MinimaInternalReplay

def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def localModule (m : Name) : Bool :=
  (`FirstJump.Minima.Internal).isPrefixOf m || m == `MinimaInternalCheck

def uses (c : ConstantInfo) : NameSet := Id.run do
  let mut ds := c.getUsedConstantsAsSet
  match c with
  | .inductInfo v => for n in v.all do ds := ds.insert n
  | .quotInfo _ => ds := ds.insert `Quot |>.insert `Eq
  | _ => pure ()
  return ds

def roots := [
  `FirstJump.Minima.Internal.null_iff, `FirstJump.Minima.Internal.twoTests_iff_fairNull,
  `FirstJump.Minima.InternalCheck.producer,
  `FirstJump.Minima.InternalCheck.both_orders,
  `FirstJump.Minima.InternalCheck.forward,
  `FirstJump.Minima.Internal.universal,
  `FirstJump.Minima.Internal.effectivelyClosed_iff,
  `FirstJump.Minima.Internal.least_closed,
  `FirstJump.Minima.Internal.exists_randomMinimum,
  `FirstJump.Minima.Internal.UniformOpen.normalize,
  `FirstJump.Minima.Internal.GridAt.markov,
  `FirstJump.Minima.Internal.PairRandom.swap,
  `FirstJump.Minima.Internal.pair_of_random,
  `FirstJump.Minima.Internal.vanLambalgen,
  `FirstJump.Minima.Internal.vanLambalgen_rev,
  `FirstJump.Minima.Internal.ae_random,
  `FirstJump.Minima.Internal.random_not_le,
  `FirstJump.Minima.Internal.RandomMinimum.approx,
  `FirstJump.Minima.Internal.Approx.stable,
  `FirstJump.Minima.Internal.Approx.persistence,
  `FirstJump.Minima.Internal.Approx.jumpCheck,
  `FirstJump.Minima.Internal.RandomMinimum.leftCE,
  `FirstJump.Minima.Internal.LeftCE.name,
  `FirstJump.Minima.Internal.RandomMinimum.rational,
  `FirstJump.Minima.Internal.RandomMinimum.jump_le,
  `FirstJump.Minima.Internal.RandomMinimum.le_jump,
  `FirstJump.Minima.Internal.RandomMinimum.jump,
  `FirstJump.Minima.Internal.NonBase.same_enumeration,
  `FirstJump.Minima.Internal.i_to_ii,
  `FirstJump.Minima.Internal.ii_to_iii,
  `FirstJump.Minima.Internal.iii_to_iv,
  `FirstJump.Minima.Internal.forward,
  `FirstJump.Minima.Internal.ad_forward]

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

end MinimaInternalReplay

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `MinimaInternalCheck}] {} fun env =>
    MinimaInternalReplay.run env (args.headD ".") (args.contains "--replay")
