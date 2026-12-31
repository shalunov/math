import CohenCut.Theorem
open CohenCut
#check CohenCut.cheapPC
#check CohenCut.intersection
#check CohenCut.Arith.congr
#check CohenCut.Arith.imp
#check CohenCut.Arith.iff
#check CohenCut.Arith.either
#check CohenCut.Arith.allN
#check CohenCut.Letters.fixed
#check CohenCut.Letters.input
#check CohenCut.Letters.pre
#check CohenCut.Letters.equal
#check CohenCut.Letters.join
#check CohenCut.Letters.cylinder
#check CohenCut.Letters.verify
#check CohenCut.Letters.evaluation
#check CohenCut.read_one
#check CohenCut.Letters.read
#check CohenCut.Letters.halts
#check CohenCut.Letters.jumped
#check CohenCut.Letters.runs
#check CohenCut.of_runs
#check CohenCut.Letters.le
#check CohenCut.Letters.joint
#check CohenCut.Letters.random
#check CohenCut.arithmetic_failures
#check CohenCut.exceptional_arithmetic
#check CohenCut.exceptional_iff
#check CohenCut.ar_recovers
#check CohenCut.joins
#check CohenCut.liftjoin
#check CohenCut.dj_equiv
#check CohenCut.double_jump_eq
#check CohenCut.last_tape
#check CohenCut.recovered_input
#check CohenCut.replacement
#check CohenCut.forceD
#check CohenCut.advance_step
#check CohenCut.advance_into
#check CohenCut.dense_point
#check CohenCut.point_at
#check CohenCut.continuous_piece
#check CohenCut.spliceD
#check CohenCut.splice_self
#check CohenCut.splice_over
#check CohenCut.splice_agree
#check CohenCut.agree_col
#check CohenCut.pr_def
#check CohenCut.pr_open
#check CohenCut.pr_dense
#check CohenCut.dense_sections
#check CohenCut.residual_columns
#check CohenCut.marks
#check CohenCut.padPC
#check CohenCut.pad_open
#check CohenCut.generic_iff
#check CohenCut.generic_proper
#check CohenCut.generic_residual
#check CohenCut.genericD
#check CohenCut.conullD
#check CohenCut.baseD
#check CohenCut.goodD
#check CohenCut.good_array
#check CohenCut.column_le
#check CohenCut.splice_le
#check CohenCut.base_le
#check CohenCut.rebuild
#check CohenCut.together
#check CohenCut.bases_coded
#check CohenCut.proper_name
#check CohenCut.cofinal_many
#check CohenCut.cutD
#check CohenCut.manyD
#check CohenCut.many_invariant
#check CohenCut.many_cuts
#check CohenCut.sameD
#check CohenCut.towerD
#check CohenCut.update_entry
#check CohenCut.tower_exists
#check CohenCut.tower_unique
#check CohenCut.level_exact
#check CohenCut.levelD
#check CohenCut.arithD
#check CohenCut.set_of_arith
#check CohenCut.fair_of_small
#check CohenCut.small_of_fair
#check CohenCut.random_to_AR
#check CohenCut.random_iff_AR
#check CohenCut.double_random
#check CohenCut.conull_iff
#check CohenCut.arithmetic_random_names
#check CohenCut.simultaneous
#check CohenCut.theorem_8_11_5
#check CohenCut.same_tape
#print axioms CohenCut.cheapPC
#print axioms CohenCut.intersection
#print axioms CohenCut.Arith.congr
#print axioms CohenCut.Arith.imp
#print axioms CohenCut.Arith.iff
#print axioms CohenCut.Arith.either
#print axioms CohenCut.Arith.allN
#print axioms CohenCut.Letters.fixed
#print axioms CohenCut.Letters.input
#print axioms CohenCut.Letters.pre
#print axioms CohenCut.Letters.equal
#print axioms CohenCut.Letters.join
#print axioms CohenCut.Letters.cylinder
#print axioms CohenCut.Letters.verify
#print axioms CohenCut.Letters.evaluation
#print axioms CohenCut.read_one
#print axioms CohenCut.Letters.read
#print axioms CohenCut.Letters.halts
#print axioms CohenCut.Letters.jumped
#print axioms CohenCut.Letters.runs
#print axioms CohenCut.of_runs
#print axioms CohenCut.Letters.le
#print axioms CohenCut.Letters.joint
#print axioms CohenCut.Letters.random
#print axioms CohenCut.arithmetic_failures
#print axioms CohenCut.exceptional_arithmetic
#print axioms CohenCut.exceptional_iff
#print axioms CohenCut.ar_recovers
#print axioms CohenCut.joins
#print axioms CohenCut.liftjoin
#print axioms CohenCut.dj_equiv
#print axioms CohenCut.double_jump_eq
#print axioms CohenCut.last_tape
#print axioms CohenCut.recovered_input
#print axioms CohenCut.replacement
#print axioms CohenCut.forceD
#print axioms CohenCut.advance_step
#print axioms CohenCut.advance_into
#print axioms CohenCut.dense_point
#print axioms CohenCut.point_at
#print axioms CohenCut.continuous_piece
#print axioms CohenCut.spliceD
#print axioms CohenCut.splice_self
#print axioms CohenCut.splice_over
#print axioms CohenCut.splice_agree
#print axioms CohenCut.agree_col
#print axioms CohenCut.pr_def
#print axioms CohenCut.pr_open
#print axioms CohenCut.pr_dense
#print axioms CohenCut.dense_sections
#print axioms CohenCut.residual_columns
#print axioms CohenCut.marks
#print axioms CohenCut.padPC
#print axioms CohenCut.pad_open
#print axioms CohenCut.generic_iff
#print axioms CohenCut.generic_proper
#print axioms CohenCut.generic_residual
#print axioms CohenCut.genericD
#print axioms CohenCut.conullD
#print axioms CohenCut.baseD
#print axioms CohenCut.goodD
#print axioms CohenCut.good_array
#print axioms CohenCut.column_le
#print axioms CohenCut.splice_le
#print axioms CohenCut.base_le
#print axioms CohenCut.rebuild
#print axioms CohenCut.together
#print axioms CohenCut.bases_coded
#print axioms CohenCut.proper_name
#print axioms CohenCut.cofinal_many
#print axioms CohenCut.cutD
#print axioms CohenCut.manyD
#print axioms CohenCut.many_invariant
#print axioms CohenCut.many_cuts
#print axioms CohenCut.sameD
#print axioms CohenCut.towerD
#print axioms CohenCut.update_entry
#print axioms CohenCut.tower_exists
#print axioms CohenCut.tower_unique
#print axioms CohenCut.level_exact
#print axioms CohenCut.levelD
#print axioms CohenCut.arithD
#print axioms CohenCut.set_of_arith
#print axioms CohenCut.fair_of_small
#print axioms CohenCut.small_of_fair
#print axioms CohenCut.random_to_AR
#print axioms CohenCut.random_iff_AR
#print axioms CohenCut.double_random
#print axioms CohenCut.conull_iff
#print axioms CohenCut.arithmetic_random_names
#print axioms CohenCut.simultaneous
#print axioms CohenCut.theorem_8_11_5
#print axioms CohenCut.same_tape
