import IU1077Boundary
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Printed
#print IU1077.MonsterExists
#print IU1077.KazhdanExists
#print IU1077.Monster
#print IU1077.Kazhdan
#print IU1077.Witness
#print IU1077.FreeCentre
#print IU1077.Cover.Multiplier
#print IU1077.admissible
#print IU1077.Untwists
#check @InvariantsUniversality.RankCut.BorelRel
#print axioms InvariantsUniversality.RankCut.BorelRel
#check @InvariantsUniversality.RankCut.BorelReduction
#print axioms InvariantsUniversality.RankCut.BorelReduction
#check @IU1077FiniteKernelCountability.no_common_countable_host
#print axioms IU1077FiniteKernelCountability.no_common_countable_host
#check @LusinNovikov.exists_total_borel_enumerator
#print axioms LusinNovikov.exists_total_borel_enumerator
#check @IU1077.Cover.universal
#print axioms IU1077.Cover.universal
#check @IU1077.Cover.perfect
#print axioms IU1077.Cover.perfect
#check @IU1077.Cover.fg
#print axioms IU1077.Cover.fg
#check @IU1077.Cover.hopf
#print axioms IU1077.Cover.hopf
#check @IU1077.Monster.simple
#print axioms IU1077.Monster.simple
#check @IU1077.Monster.fg
#print axioms IU1077.Monster.fg
#check @IU1077.kazhdan_fg
#print axioms IU1077.kazhdan_fg
#check @IU1077.witness_fg
#print axioms IU1077.witness_fg
#check @IU1077.witness_countable
#print axioms IU1077.witness_countable
#check @IU1077.witness_base
#print axioms IU1077.witness_base
#check @IU1077.fullCenter
#print axioms IU1077.fullCenter
#check @IU1077.layer_noFiniteNormal
#print axioms IU1077.layer_noFiniteNormal
#check @IU1077.separate
#print axioms IU1077.separate
#check @IU1077.Wr.shift_reduction
#print axioms IU1077.Wr.shift_reduction
#check @IU1077.subgroup_standard
#print axioms IU1077.subgroup_standard
#check @IU1077.sigma_cber
#print axioms IU1077.sigma_cber
#check @IU1077.ergodic_shift
#print axioms IU1077.ergodic_shift
#check @IU1077.countable_factor
#print axioms IU1077.countable_factor
#check @IU1077.extend_untwisting
#print axioms IU1077.extend_untwisting
#check @IU1077.bridge_untwists
#print axioms IU1077.bridge_untwists
#check @IU1077.close_pair
#print axioms IU1077.close_pair
#check @IU1077.close_invariant
#print axioms IU1077.close_invariant
#check @IU1077.displacement
#print axioms IU1077.displacement
#check @IU1077.invariant_graph
#print axioms IU1077.invariant_graph
#check @IU1077.kazhdan_bridge
#print axioms IU1077.kazhdan_bridge
#check @IU1077.bernoulli_rigidity
#print axioms IU1077.bernoulli_rigidity
#check @IU1077.finite_kernel
#print axioms IU1077.finite_kernel
#check @IU1077.kernel_averages
#print axioms IU1077.kernel_averages
#check @IU1077.no_averaged_target
#print axioms IU1077.no_averaged_target
#check @IU1077.action_obstruction
#print axioms IU1077.action_obstruction
#check @IU1077.no_probe
#print axioms IU1077.no_probe
#check @IU1077.missed_layer
#print axioms IU1077.missed_layer
#check @IU1077.layer_embedding
#print axioms IU1077.layer_embedding
#check @IU1077.no_free_target
#print axioms IU1077.no_free_target
#check @IU1077.properties
#print axioms IU1077.properties

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mods := #[`RankCut, `IU1077FiniteKernelCountability, `LNInjectiveCover, `LNGraphs, `LNEnumerate, `IU1077Wreath, `IU1077Lamps, `IU1077Borel, `IU1077Primes, `IU1077Centre, `IU1077Algebra, `IU1077Cover, `IU1077Multiplier, `IU1077Bernoulli, `IU1077Cocycle, `IU1077Witness, `IU1077Probe, `IU1077Normalizer, `IU1077Adjustment, `IU1077Powers, `IU1077Free, `IU1077Selector, `IU1077Mean, `IU1077Kernel, `IU1077Paradox, `IU1077Action, `IU1077Monster, `IU1077Kazhdan, `IU1077Discrete, `IU1077Extension, `IU1077Four, `IU1077Rectangle, `IU1077Bridge, `IU1077Mix, `IU1077Approx, `IU1077Chain, `IU1077Gap, `IU1077Koopman, `IU1077Skew, `IU1077Graph, `IU1077Displacement, `IU1077Peak, `IU1077Equivariance, `IU1077Rigidity, `IU1077Consequences, `IU1077Boundary]
  let targets : NameSet := mods.foldl (fun s n => s.insert n) {}
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (decl,_) in env.constants do
    let some mid := env.getModuleIdxFor? decl | continue
    let mn := env.header.moduleNames[mid.toNat]!
    if targets.contains mn then
      found := found.insert mn
      count := count + 1
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError "unexpected axiom {dep} on {decl}"
      IO.println s!"AXIOMS {mn} {decl} {deps}"
  for mn in mods do
    unless found.contains mn do throwError "missing module {mn}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {mods.size} modules."
