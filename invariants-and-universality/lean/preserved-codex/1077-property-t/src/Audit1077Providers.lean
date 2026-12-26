import IU1077VertexKernel
import IU1077PairWords
import IU1077Boundary
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.MonsterExists
#print IU1077.KazhdanExists
#print IU1077.Cap.words
#print IU1077.Cap.Seed
#print IU1077.Kazhdan
#check @IU1077.Cap.seed_index
#print axioms IU1077.Cap.seed_index
#check @IU1077.Cap.seed_fg
#print axioms IU1077.Cap.seed_fg
#check @IU1077.Cap.no_local_kernel
#print axioms IU1077.Cap.no_local_kernel
#check @IU1077.Cap.quad_table
#print axioms IU1077.Cap.quad_table
#check @IU1077.Cap.diff_table
#print axioms IU1077.Cap.diff_table
#check @IU1077.Cap.mixed
#print axioms IU1077.Cap.mixed
#check @IU1077.Cap.angle
#print axioms IU1077.Cap.angle
#check @IU1077.Cap.converge
#print axioms IU1077.Cap.converge
#check @IU1077.Cap.property
#print axioms IU1077.Cap.property
#check @IU1077.Cap.kernel_property
#print axioms IU1077.Cap.kernel_property
#check @IU1077.Cap.seed_quotient_property
#print axioms IU1077.Cap.seed_quotient_property
#check @IU1077.kazhdan_ker
#print axioms IU1077.kazhdan_ker
#check @IU1077.kazhdan_quotient
#print axioms IU1077.kazhdan_quotient
#check @IU1077.Tower.universal
#print axioms IU1077.Tower.universal
#check @IU1077.Tower.finish_eq
#print axioms IU1077.Tower.finish_eq
#check @IU1077.Alphabet.radii
#print axioms IU1077.Alphabet.radii
#check @IU1077.Tower.limit_icc
#print axioms IU1077.Tower.limit_icc
#check @IU1077.Tower.limit_infinite
#print axioms IU1077.Tower.limit_infinite
#check @IU1077.Tower.lift_finite
#print axioms IU1077.Tower.lift_finite
#check @IU1077.Tower.finite_proper
#print axioms IU1077.Tower.finite_proper
#check @IU1077.Choices.all_torsion
#print axioms IU1077.Choices.all_torsion
#check @IU1077.Choices.forced
#print axioms IU1077.Choices.forced
#check @IU1077.Choices.fg_proper
#print axioms IU1077.Choices.fg_proper
#check @IU1077.icc_simple
#print axioms IU1077.icc_simple
#check @IU1077.Presentation.quotient_N
#print axioms IU1077.Presentation.quotient_N
#check @IU1077.Presentation.exponent_disks
#print axioms IU1077.Presentation.exponent_disks
#check @IU1077.Presentation.proper_iff
#print axioms IU1077.Presentation.proper_iff
#check @IU1077.Presentation.unbounded_relators
#print axioms IU1077.Presentation.unbounded_relators
#check @IU1077.Presentation.column
#print axioms IU1077.Presentation.column
#check @IU1077.Presentation.sphere_iff
#print axioms IU1077.Presentation.sphere_iff
#check @IU1077.Presentation.graded_obstruction
#print axioms IU1077.Presentation.graded_obstruction
#check @IU1077.Presentation.compare
#print axioms IU1077.Presentation.compare
#check @IU1077.Integral.kernel_equiv
#print axioms IU1077.Integral.kernel_equiv
#check @IU1077.Presentation.rank_obstruction
#print axioms IU1077.Presentation.rank_obstruction

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mods := #[`IU1077IntegralKernel, `IU1077RankOmega, `IU1077Exponent, `IU1077Comparison, `IU1077SignedCells, `IU1077RelatorBasis, `IU1077Dipoles, `IU1077Caprace, `IU1077CapIndex, `IU1077Induction, `IU1077Transport, `IU1077Tower, `IU1077Protect, `IU1077Words, `IU1077RankBridge, `IU1077Relations, `IU1077Alternating, `IU1077LocallyFinite, `IU1077LiftFinite, `IU1077LinkCounts, `IU1077LinkWords, `IU1077ListAverage, `IU1077CyclicAverage, `IU1077Vertex, `IU1077LinkBounds, `IU1077Angle, `IU1077Contraction, `IU1077CapProperty, `IU1077VertexKernel, `IU1077GradedPaths, `IU1077PairWords]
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
