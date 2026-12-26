import IU1077GradedAlternatives
import IU1077KazhdanObstruction
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.MonsterExists
#print IU1077.KazhdanExists
#print IU1077.Graded.Parameters.sphere_failure
#print IU1077.Graded.Parameters.disk_failure
#print IU1077.Graded.Parameters.compression_failure
#print IU1077.Choices.missed_power
#print IU1077.Choices.missed_list
#print IU1077.Choices.stage_failure
#print IU1077.Choices.ShortRelation
#print IU1077.Choices.composite_growth
#check @IU1077.Graded.Parameters.graded_alternatives
#print axioms IU1077.Graded.Parameters.graded_alternatives
#check @IU1077.Graded.Parameters.missing_monster
#print axioms IU1077.Graded.Parameters.missing_monster
#check @IU1077.Graded.Parameters.separated
#print axioms IU1077.Graded.Parameters.separated
#check @IU1077.Graded.Parameters.survives
#print axioms IU1077.Graded.Parameters.survives
#check @IU1077.Graded.Parameters.infinite_of_independent
#print axioms IU1077.Graded.Parameters.infinite_of_independent
#check @IU1077.Graded.Parameters.generator_independent
#print axioms IU1077.Graded.Parameters.generator_independent
#check @IU1077.Graded.Parameters.crossing_multiple
#print axioms IU1077.Graded.Parameters.crossing_multiple
#check @IU1077.Graded.Parameters.collapsed_sphere
#print axioms IU1077.Graded.Parameters.collapsed_sphere
#check @IU1077.Graded.Parameters.perfect
#print axioms IU1077.Graded.Parameters.perfect
#check @IU1077.Graded.Parameters.no_finite_quotient
#print axioms IU1077.Graded.Parameters.no_finite_quotient
#check @IU1077.Graded.Parameters.short_displaces
#print axioms IU1077.Graded.Parameters.short_displaces
#check @IU1077.Graded.Parameters.simple
#print axioms IU1077.Graded.Parameters.simple
#check @IU1077.Graded.Parameters.one_step
#print axioms IU1077.Graded.Parameters.one_step
#check @IU1077.Graded.Parameters.subgroup_gap
#print axioms IU1077.Graded.Parameters.subgroup_gap
#check @IU1077.Graded.Parameters.short_generates
#print axioms IU1077.Graded.Parameters.short_generates
#check @IU1077.Graded.Parameters.letter_ratio
#print axioms IU1077.Graded.Parameters.letter_ratio
#check @IU1077.Graded.Parameters.negs_transversal
#print axioms IU1077.Graded.Parameters.negs_transversal
#check @IU1077.Graded.Parameters.pure_contact
#print axioms IU1077.Graded.Parameters.pure_contact
#check @IU1077.Graded.Parameters.second_contact
#print axioms IU1077.Graded.Parameters.second_contact
#check @IU1077.Graded.Parameters.no_initial_cross
#print axioms IU1077.Graded.Parameters.no_initial_cross
#check @IU1077.Graded.Parameters.connector_match
#print axioms IU1077.Graded.Parameters.connector_match
#check @IU1077.Graded.Parameters.across
#print axioms IU1077.Graded.Parameters.across
#check @IU1077.Graded.Parameters.finite_disk
#print axioms IU1077.Graded.Parameters.finite_disk
#check @IU1077.Graded.Parameters.periodic_obstruction
#print axioms IU1077.Graded.Parameters.periodic_obstruction
#check @IU1077.Graded.Parameters.exponent
#print axioms IU1077.Graded.Parameters.exponent
#check @IU1077.Graded.Parameters.represent
#print axioms IU1077.Graded.Parameters.represent
#check @IU1077.Graded.Parameters.power_disks
#print axioms IU1077.Graded.Parameters.power_disks
#check @IU1077.Graded.Parameters.stage_closure
#print axioms IU1077.Graded.Parameters.stage_closure
#check @IU1077.Graded.Parameters.before
#print axioms IU1077.Graded.Parameters.before
#check @IU1077.Graded.Parameters.kernel_union
#print axioms IU1077.Graded.Parameters.kernel_union
#check @IU1077.Graded.move_across
#print axioms IU1077.Graded.move_across
#check @IU1077.Graded.no_periodic_infix
#print axioms IU1077.Graded.no_periodic_infix
#check @IU1077.Cap.Development.exact_seed
#print axioms IU1077.Cap.Development.exact_seed
#check @IU1077.Cap.Development.exact_index
#print axioms IU1077.Cap.Development.exact_index
#check @IU1077.Cap.Development.onto_model
#print axioms IU1077.Cap.Development.onto_model
#check @IU1077.Cap.Development.link_bounds
#print axioms IU1077.Cap.Development.link_bounds
#check @IU1077.Cap.Development.local_girth
#print axioms IU1077.Cap.Development.local_girth
#check @IU1077.Cap.Development.relative
#print axioms IU1077.Cap.Development.relative
#check @IU1077.Cap.Development.realize
#print axioms IU1077.Cap.Development.realize
#check @IU1077.Cap.Development.disjoint
#print axioms IU1077.Cap.Development.disjoint
#check @IU1077.Cap.Development.c_subdivision
#print axioms IU1077.Cap.Development.c_subdivision
#check @IU1077.Cap.Development.free_on_space
#print axioms IU1077.Cap.Development.free_on_space
#check @IU1077.Cap.Development.stabilizer_local
#print axioms IU1077.Cap.Development.stabilizer_local
#check @IU1077.Cap.Development.finite_into_vertex
#print axioms IU1077.Cap.Development.finite_into_vertex
#check @IU1077.Cap.Development.remove_torsion
#print axioms IU1077.Cap.Development.remove_torsion
#check @IU1077.Cap.Development.fixed
#print axioms IU1077.Cap.Development.fixed
#check @IU1077.Alphabet.project_ball
#print axioms IU1077.Alphabet.project_ball
#check @IU1077.Alphabet.geodesic
#print axioms IU1077.Alphabet.geodesic
#check @IU1077.Alphabet.midpoint
#print axioms IU1077.Alphabet.midpoint
#check @IU1077.Alphabet.center_diameter
#print axioms IU1077.Alphabet.center_diameter
#check @IU1077.Alphabet.conjugate_finite
#print axioms IU1077.Alphabet.conjugate_finite
#check @IU1077.Alphabet.finite_bound
#print axioms IU1077.Alphabet.finite_bound
#check @IU1077.Alphabet.finite_catalog
#print axioms IU1077.Alphabet.finite_catalog
#check @IU1077.Tower.first_large
#print axioms IU1077.Tower.first_large
#check @IU1077.Tower.large_births
#print axioms IU1077.Tower.large_births
#check @IU1077.Tower.short_relation
#print axioms IU1077.Tower.short_relation
#check @IU1077.Choices.explicit_loss
#print axioms IU1077.Choices.explicit_loss
#check @IU1077.Choices.missing_kazhdan
#print axioms IU1077.Choices.missing_kazhdan

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mods := #[`IU1077Representatives, `IU1077StageWords, `IU1077CanonicalLimit, `IU1077PeriodDescent, `IU1077SecondKind, `IU1077Morse, `IU1077StageStability, `IU1077SubgroupGap, `IU1077HeisenbergModel, `IU1077ExactSeed, `IU1077LinkSegments, `IU1077DihedralLink, `IU1077HeisenbergLink, `IU1077CosetGirth, `IU1077LocalGirth, `IU1077WordMetric, `IU1077FiniteConjugacy, `IU1077QuotientObstruction, `IU1077TriangleSpace, `IU1077Energy, `IU1077MoveAcross, `IU1077PowerContact, `IU1077ConnectorMatch, `IU1077SecondContact, `IU1077FirstRank, `IU1077LetterWeight, `IU1077NegativeConnectors, `IU1077GradedPerfect, `IU1077PeriodCoordinates, `IU1077ShortDisplacement, `IU1077PeriodSeparation, `IU1077WordObstruction, `IU1077GradedAlternatives, `IU1077ShortRelations, `IU1077KazhdanObstruction]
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
