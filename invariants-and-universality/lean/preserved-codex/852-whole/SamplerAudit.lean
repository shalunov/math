import S852Sampler
open IU16410 IU823FO IU852FO IU852FO.Sampler
universe u
#check (IU852FO.Sampler.internal_sampler.{u} :
    ∀ (M : Model.{u}) (μ coin : M.obj), IU851.BorelProb M μ → IU851.Fair M coin →
      ∃ s : M.obj, IU851.Into M (IU851.C M) (IU851.C M) s ∧
        ∀ U, IU851.Borel M U → IU851.Borel M (IU851.pre M s U) ∧
          read M coin (IU851.pre M s U) = read M μ U)
#check IU852FO.Sampler.sampler_graph
#check IU852FO.Sampler.end_null
#check IU852FO.Sampler.last_singleton
#check IU852FO.Sampler.match_limit
#check IU852FO.Sampler.gen_borel
#print IU852FO.Sampler.Test
#print IU852FO.Sampler.cut
#print IU852FO.Sampler.low
#print IU852FO.Sampler.stop
#print IU852FO.Sampler.digit
#print IU852FO.Sampler.Match
#print IU852FO.Samples
#print axioms IU852FO.Sampler.blD
#print axioms IU852FO.Sampler.down
#print axioms IU852FO.Sampler.weak
#print axioms IU852FO.Sampler.upNot
#print axioms IU852FO.Sampler.exact_cut
#print axioms IU852FO.Sampler.no_lower
#print axioms IU852FO.Sampler.grid
#print axioms IU852FO.Sampler.add_low
#print axioms IU852FO.Sampler.cancel_side
#print axioms IU852FO.Sampler.cancel_right
#print axioms IU852FO.Sampler.num
#print axioms IU852FO.Sampler.numD
#print axioms IU852FO.Sampler.stNum
#print axioms IU852FO.Sampler.num0
#print axioms IU852FO.Sampler.numS
#print axioms IU852FO.Sampler.powS
#print axioms IU852FO.Sampler.pow0
#print axioms IU852FO.Sampler.bounds
#print axioms IU852FO.Sampler.ev_mono
#print axioms IU852FO.Sampler.less_even
#print axioms IU852FO.Sampler.num_lt
#print axioms IU852FO.Sampler.num_eq
#print axioms IU852FO.Sampler.num_cyl
#print axioms IU852FO.Sampler.num_child
#print axioms IU852FO.Sampler.num_onto
#print axioms IU852FO.Sampler.segment
#print axioms IU852FO.Sampler.segR
#print axioms IU852FO.Sampler.segL
#print axioms IU852FO.Sampler.segB
#print axioms IU852FO.Sampler.seg_count
#print axioms IU852FO.Sampler.pNZ
#print axioms IU852FO.Sampler.scale
#print axioms IU852FO.Sampler.top_bound
#print axioms IU852FO.Sampler.seg_upper
#print axioms IU852FO.Sampler.seg_lower
#print axioms IU852FO.Sampler.between
#print axioms IU852FO.Sampler.lower_mono
#print axioms IU852FO.Sampler.stop
#print axioms IU852FO.Sampler.low
#print axioms IU852FO.Sampler.cut
#print axioms IU852FO.Sampler.stopD
#print axioms IU852FO.Sampler.lowD
#print axioms IU852FO.Sampler.cutD
#print axioms IU852FO.Sampler.stopR
#print axioms IU852FO.Sampler.lowR
#print axioms IU852FO.Sampler.cutR
#print axioms IU852FO.Sampler.stopB
#print axioms IU852FO.Sampler.lowB
#print axioms IU852FO.Sampler.later
#print axioms IU852FO.Sampler.persists
#print axioms IU852FO.Sampler.stopped_cut
#print axioms IU852FO.Sampler.low_mass
#print axioms IU852FO.Sampler.full_cut
#print axioms IU852FO.Sampler.cut_mass
#print axioms IU852FO.Sampler.end_null
#print axioms IU852FO.Sampler.endpoint
#print axioms IU852FO.Sampler.endD
#print axioms IU852FO.Sampler.end_unit
#print axioms IU852FO.Sampler.end_even
#print axioms IU852FO.Sampler.end_zero
#print axioms IU852FO.Sampler.end_top
#print axioms IU852FO.Sampler.Test
#print axioms IU852FO.Sampler.nested
#print axioms IU852FO.Sampler.digit
#print axioms IU852FO.Sampler.step
#print axioms IU852FO.Sampler.state
#print axioms IU852FO.Sampler.bits
#print axioms IU852FO.Sampler.output
#print axioms IU852FO.Sampler.digitD
#print axioms IU852FO.Sampler.stepD
#print axioms IU852FO.Sampler.stateD
#print axioms IU852FO.Sampler.bitsD
#print axioms IU852FO.Sampler.outputD
#print axioms IU852FO.Sampler.output_bit
#print axioms IU852FO.Sampler.trajectory
#print axioms IU852FO.Sampler.Realizes
#print axioms IU852FO.Sampler.graph
#print axioms IU852FO.Sampler.testEven
#print axioms IU852FO.Sampler.odd_case
#print axioms IU852FO.Sampler.intervals
#print axioms IU852FO.Sampler.atom_interval
#print axioms IU852FO.Sampler.segment_pre
#print axioms IU852FO.Sampler.atom_diff
#print axioms IU852FO.Sampler.sequence
#print axioms IU852FO.Sampler.meetV
#print axioms IU852FO.Sampler.diffV
#print axioms IU852FO.Sampler.preV
#print axioms IU852FO.Sampler.atomV
#print axioms IU852FO.Sampler.meet_comm
#print axioms IU852FO.Sampler.meet_sub
#print axioms IU852FO.Sampler.meet_right
#print axioms IU852FO.Sampler.Within
#print axioms IU852FO.Sampler.Basic
#print axioms IU852FO.Sampler.Difference
#print axioms IU852FO.Sampler.Limit
#print axioms IU852FO.Sampler.System
#print axioms IU852FO.Sampler.holdsSet
#print axioms IU852FO.Sampler.systemD
#print axioms IU852FO.Sampler.Gen
#print axioms IU852FO.Sampler.genD
#print axioms IU852FO.Sampler.gen_elim
#print axioms IU852FO.Sampler.gen_system
#print axioms IU852FO.Sampler.zero_atom
#print axioms IU852FO.Sampler.gen_top
#print axioms IU852FO.Sampler.gen_neg
#print axioms IU852FO.Sampler.gen_empty
#print axioms IU852FO.Sampler.meet_of_sub
#print axioms IU852FO.Sampler.atom_down
#print axioms IU852FO.Sampler.atom_inter
#print axioms IU852FO.Sampler.TestMeet
#print axioms IU852FO.Sampler.meet_elim
#print axioms IU852FO.Sampler.gen_inter
#print axioms IU852FO.Sampler.gen_union
#print axioms IU852FO.Sampler.accum
#print axioms IU852FO.Sampler.mem_accum
#print axioms IU852FO.Sampler.accumV
#print axioms IU852FO.Sampler.gen_accum
#print axioms IU852FO.Sampler.gen_countable
#print axioms IU852FO.Sampler.gen_cylinder
#print axioms IU852FO.Sampler.gen_borel
#print axioms IU852FO.Sampler.Match
#print axioms IU852FO.Sampler.domain
#print axioms IU852FO.Sampler.matchD
#print axioms IU852FO.Sampler.diff_pre
#print axioms IU852FO.Sampler.diff_match
#print axioms IU852FO.Sampler.match_seg
#print axioms IU852FO.Sampler.match_atom
#print axioms IU852FO.Sampler.united
#print axioms IU852FO.Sampler.match_limit
#print axioms IU852FO.Sampler.matching_system
#print axioms IU852FO.Sampler.sample
#print axioms IU852FO.Sampler.internal_sampler
#print axioms IU852FO.Sampler.ones
#print axioms IU852FO.Sampler.ones_num
#print axioms IU852FO.Sampler.last_singleton
#print axioms IU852FO.Sampler.sampler_graph
