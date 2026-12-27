import IU1084Scoped
set_option pp.proofs false
#print IU1084.Ground
#print IU1084.One
#print IU1084.Ground.stage
#print IU1084.One.ground
#print IU1084.CohenOver
#print IU1084.oldGroundPoset
#print IU1084.OldProduct
#print IU1084.UpdatedNullSections
#print IU1084.MeasureTables
#print IU1084.StageOrdinals
#print IU1084.Forcing.ZF.OrdinalWitnesses
#print IU1084.SymmetryInput
#print IU1084.FiniteInput
#print IU1084.CylinderTables
#print IU1084.LawInputs
#print IU1084.Calibration
#print IU1084.Disintegration
#print IU1082.Weak
#print IU1082.RandomModel.E
#print IU1082.RandomModel.ext
set_option pp.proofs true in
#check @IU1082.read_source
set_option pp.proofs true in
#check @IU1082.SourceInclusion.witness
set_option pp.proofs true in
#check @IU1082.RandomModel.boolean_values
set_option pp.proofs true in
#check @IU1082.RandomModel.realization
set_option pp.proofs true in
#check @IU1084.Forcing.truth
set_option pp.proofs true in
#check @IU1084.Forcing.zf
set_option pp.proofs true in
#check @IU1084.reverse_inclusion_over_one_random_ground_scoped
#print IU1084.reverse_inclusion_over_one_random_ground_scoped
#print axioms IU1082.read_source
#print axioms IU1082.SourceInclusion.witness
#print axioms IU1082.RandomModel.boolean_values
#print axioms IU1082.RandomModel.realization
#print axioms IU1084.ext_transitive
#print axioms IU1084.old_order
#print axioms IU1084.old_generic_restrict
#print axioms IU1084.weave_random
#print axioms IU1084.push_map
#print axioms IU1084.realize_iso
#print axioms IU1084.Ground.sep
#print axioms IU1084.Ground.replace
#print axioms IU1084.Ground.empty
#print axioms IU1084.Ground.upair
#print axioms IU1084.Ground.union
#print axioms IU1084.Ground.power
#print axioms IU1084.extension_count
#print axioms IU1084.D.congr
#print axioms IU1084.D.eq
#print axioms IU1084.D.mem
#print axioms IU1084.D.imp
#print axioms IU1084.D.neg
#print axioms IU1084.D.conj
#print axioms IU1084.D.disj
#print axioms IU1084.D.iff
#print axioms IU1084.D.all
#print axioms IU1084.D.ex
#print axioms IU1084.D.upair
#print axioms IU1084.D.prod
#print axioms IU1084.TermD.var
#print axioms IU1084.TermD.lift
#print axioms IU1084.TermD.pairD
#print axioms IU1084.TermD.rel
#print axioms IU1084.TermD.eq
#print axioms IU1084.TermD.mem
#print axioms IU1084.TermD.ball
#print axioms IU1084.TermD.bex
#print axioms IU1084.Ground.separate
#print axioms IU1084.Ground.replacement
#print axioms IU1084.Ground.baseFragment
#print axioms IU1084.Ground.chk
#print axioms IU1084.Ground.table
#print axioms IU1084.Ground.models
#print axioms IU1084.Ground.truth
#print axioms IU1084.next_iff
#print axioms IU1084.nat_succ
#print axioms IU1084.nat_zero
#print axioms IU1084.Ground.infinity
#print axioms IU1084.Ground.num
#print axioms IU1084.Ground.insertMem
#print axioms IU1084.Ground.cut
#print axioms IU1084.right_mem
#print axioms IU1084.Value.child_iff
#print axioms IU1084.Value.val_iff
#print axioms IU1084.Value.down
#print axioms IU1084.Value.sound
#print axioms IU1084.Value.correct
#print axioms IU1084.Value.entry
#print axioms IU1084.Value.valid
#print axioms IU1084.Value.graph_replace
#print axioms IU1084.Value.least
#print axioms IU1084.Value.closed
#print axioms IU1084.Value.extension_subset
#print axioms IU1084.Forcing.sound
#print axioms IU1084.Forcing.name_iff
#print axioms IU1084.Forcing.pushed
#print axioms IU1084.Forcing.denyD
#print axioms IU1084.Forcing.namesD
#print axioms IU1084.Forcing.forceD
#print axioms IU1084.Forcing.anti
#print axioms IU1084.Forcing.hits_and
#print axioms IU1084.Forcing.stable
#print axioms IU1084.Forcing.decide
#print axioms IU1084.Forcing.cut
#print axioms IU1084.Forcing.imp_cut
#print axioms IU1084.Forcing.all_cut
#print axioms IU1084.Forcing.negative
#print axioms IU1084.Forcing.eval_push
#print axioms IU1084.Forcing.truth
#print axioms IU1084.Forcing.collect
#print axioms IU1084.Forcing.liftEnv
#print axioms IU1084.Forcing.separation
#print axioms IU1084.Forcing.doubleD
#print axioms IU1084.Forcing.replacement
#print axioms IU1084.Levels.entry
#print axioms IU1084.Levels.level_iff
#print axioms IU1084.Levels.sound
#print axioms IU1084.Levels.correct
#print axioms IU1084.Levels.valid
#print axioms IU1084.Levels.assemble
#print axioms IU1084.Levels.least
#print axioms IU1084.Levels.recognized
#print axioms IU1084.Levels.unique
#print axioms IU1084.D.allSub
#print axioms IU1084.D.exSub
#print axioms IU1084.D.holds
#print axioms IU1084.D.two
#print axioms IU1084.Levels.eligibleD
#print axioms IU1084.Levels.minimalD
#print axioms IU1084.Levels.bounded
#print axioms IU1084.Levels.minimize
#print axioms IU1084.Levels.collection
#print axioms IU1084.Ground.replacement_extension
#print axioms IU1084.Ground.right
#print axioms IU1084.omega_iff
#print axioms IU1084.Raw.mono
#print axioms IU1084.Raw.fixed
#print axioms IU1084.Raw.table
#print axioms IU1084.Ground.genericSet
#print axioms IU1084.Ground.contains
#print axioms IU1084.Ground.buildReal
#print axioms IU1084.Ground.evaluate
#print axioms IU1084.Ground.xor
#print axioms IU1084.Ground.zeroReal
#print axioms IU1084.next_num
#print axioms IU1084.double_entry
#print axioms IU1084.double_exists
#print axioms IU1084.Ground.double
#print axioms IU1084.weave_even
#print axioms IU1084.weave_odd
#print axioms IU1084.continuous_weave
#print axioms IU1084.Ground.unweave
#print axioms IU1084.Ground.weave_mem
#print axioms IU1084.Ground.formGraph
#print axioms IU1084.Ground.identity
#print axioms IU1084.Ground.step
#print axioms IU1084.Ground.tag
#print axioms IU1084.Ground.restrict
#print axioms IU1084.Ground.fragment
#print axioms IU1084.Ground.extension
#print axioms IU1084.One.ground
#print axioms IU1084.One.sub
#print axioms IU1084.One.generator
#print axioms IU1084.red_refl
#print axioms IU1084.Reduction.weak
#print axioms IU1084.weak_comp
#print axioms IU1084.generated_weave
#print axioms IU1084.interleave_reduces
#print axioms IU1084.One.iterate
#print axioms IU1084.One.reduction
#print axioms IU1084.Reads.mem
#print axioms IU1084.from_bits
#print axioms IU1084.push_avoids
#print axioms IU1084.calibrate
#print axioms IU1084.conditional_avoids
#print axioms IU1084.factor_below
#print axioms IU1084.factor_above
#print axioms IU1084.intermediate
#print axioms IU1084.cone_prefix
#print axioms IU1084.code_prefix
#print axioms IU1084.spur_disjoint
#print axioms IU1084.small_cone
#print axioms IU1084.budget_pos
#print axioms IU1084.small_rows_null
#print axioms IU1084.Narrow.column
#print axioms IU1084.Narrow.proj_iff
#print axioms IU1084.Narrow.matrix
#print axioms IU1084.Narrow.internal
#print axioms IU1084.Narrow.dense
#print axioms IU1084.Narrow.avoids
#print axioms IU1084.Narrow.in_random
#print axioms IU1084.Narrow.in_one
#print axioms IU1084.Forcing.sub
#print axioms IU1084.Forcing.envelope
#print axioms IU1084.Forcing.pairing
#print axioms IU1084.Forcing.separateSet
#print axioms IU1084.Forcing.unions
#print axioms IU1084.Forcing.smallName
#print axioms IU1084.Forcing.powers
#print axioms IU1084.Forcing.zf
#print axioms IU1084.Forcing.ZF.ord_pair
#print axioms IU1084.Forcing.ZF.succ
#print axioms IU1084.Forcing.ZF.isModel
#print axioms IU1084.preservation
#print axioms IU1084.Choice.upair_iso
#print axioms IU1084.Choice.index
#print axioms IU1084.Choice.select
#print axioms IU1084.Choice.choice
#print axioms IU1084.Canonical.step_iff
#print axioms IU1084.Canonical.cmp_iff
#print axioms IU1084.Canonical.order
#print axioms IU1084.Canonical.test_iff
#print axioms IU1084.Canonical.pools
#print axioms IU1084.measureTables
#print axioms IU1084.pull_codes
#print axioms IU1084.common_extension
#print axioms IU1084.One.above
#print axioms IU1084.One.factor
#print axioms IU1084.weak_subset
#print axioms IU1084.reverse_inclusion_over_one_random_ground_scoped
