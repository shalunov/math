import IU1636Successive
import Lean.Util.CollectAxioms
open Lean IU.Model1636 IU.Model1636.Steps
#check @IU1635.uni_locked_block_complete
#check @IU.Model1636.receive_locked
#check @IU.Model1636.receive_realization
#check @IU.Model1636.receive_hosts
#check @Steps.pull_iff
#check @Steps.adjoint
#check @Steps.narrow
#check @Steps.realization
#check @Steps.continue_graph
#check @Steps.successive
#check @Steps.ordinary_hosts
#print Steps.GroundGCH
#print Steps.Pair
#print Steps.Wins
#print Steps.ModelData
#print IU1633.Names.NamedContinuum
#print FinalPower
#print Steps.Streams
#print NamedOne
#print GuessTruth
#print Steps.NamedDecoder
#print NamedBits
#print RealTargets
#print Steps.RealHost
#print Steps.Bijection
#print Steps.LabeledSquare
#print axioms Steps.bijection
#print axioms Steps.relabel
#print Coexistence
#print Varieties
#print BorelHosts
#print FixedOutputHosts
#print axioms IU1635.uni_locked_block_complete
#print axioms Steps.realization
#print axioms Steps.same_ladders
#print axioms Steps.preserve
#print axioms Steps.lift_power
#print axioms Steps.final_square
#print axioms Steps.continue_graph
#print axioms Steps.successive
#print axioms Steps.ordinary_hosts

run_cmd do
  let names := #[`IU1636Iteration,`IU1636Projection,`IU1636Trace,`IU1636Narrow,
    `IU1636Reading,`IU1636Bind,`IU1636Restriction,`IU1636LiftGuess,`IU1636LiftPower,
    `IU1636RealList,`IU1636RealHost,`IU1636Bijection,`IU1636Relabel,`IU1636Successive]
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless names.contains m do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == names.size do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
