import IU863InverseComplete
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

#print IU823FO.AD
#print IU863.Printed
#print IU863.AE
#print IU863.Fiber
#print IU863.DMap
#print IU863.FiniteSet
#print IU863.Success
#print IU863.Labels.Undecoded
#print IU863.Labels.Vote.Rule
#print IU863.Labels.Vote.Out
#print IU863.Labels.Vote.Accept
#print IU863.Labels.Vote.Miss
#print IU863.Labels.Vote.Excess
#check IU863.Labels.finite_excess_of_undecoded
#check IU863.Labels.finite_excess_of_selector
#check IU863.Labels.finite_excess_of_counterexample
#check IU863.noncomputation
#check IU863.inverse_fibers_nonempty
#print IU863.Labels.Walsh.half
#print IU863.Labels.Walsh.acc
#check IU863.Labels.Walsh.equivariant
#check IU863.Labels.Walsh.twist_size
#check IU863.Labels.Walsh.right_enlargement
#check IU863.Labels.Walsh.orthogonal
#check IU863.Labels.Walsh.expand
#check IU863.Labels.Walsh.parseval
#check IU863.Labels.Walsh.peak_exists
#check IU863.Labels.Walsh.distinct_good
#check IU863.Labels.Walsh.schwarz64
#check IU863.Labels.Walsh.centered_bound
#check IU863.Labels.Walsh.variance_score
#check IU863.Labels.Walsh.majority_loss
#check IU863.Labels.Walsh.levels
#check IU863.Labels.Walsh.combined
#check IU863.Labels.Walsh.no_excess
#check IU863.Labels.no_undecoded
#check IU863.Labels.listed_computes
#check IU863.inverse_fibers_no_finite_selection
#check IU863.printed_inverse_fibers_8_6_3
universe u
#check (IU863.printed_inverse_fibers_8_6_3 : ∀ M : IU823FO.Model.{u}, IU863.Printed M)
#print IU863.printed_inverse_fibers_8_6_3

#print axioms IU863.Labels.Walsh.times
#print axioms IU863.Labels.Walsh.timesD
#print axioms IU863.Labels.Walsh.tm0
#print axioms IU863.Labels.Walsh.tms
#print axioms IU863.Labels.Walsh.tmz
#print axioms IU863.Labels.Walsh.tma
#print axioms IU863.Labels.Walsh.tml
#print axioms IU863.Labels.Walsh.tmc
#print axioms IU863.Labels.Walsh.tm_assoc
#print axioms IU863.Labels.Walsh.tm_lt
#print axioms IU863.Labels.Walsh.numeral
#print axioms IU863.Labels.Walsh.powers
#print axioms IU863.Labels.Walsh.natRing
#print axioms IU863.Labels.Walsh.natCancel
#print axioms IU863.Labels.Walsh.natOrder
#print axioms IU863.Labels.Walsh.natLaw
#print axioms IU863.Labels.Walsh.natOrdRing
#print axioms IU863.Labels.Walsh.natApart
#print axioms IU863.Labels.Walsh.Z
#print axioms IU863.Labels.Walsh.zRing
#print axioms IU863.Labels.Walsh.zLE
#print axioms IU863.Labels.Walsh.zLT
#print axioms IU863.Labels.Walsh.zPre
#print axioms IU863.Labels.Walsh.zInd
#print axioms IU863.Labels.Walsh.num
#print axioms IU863.Labels.Walsh.dif
#print axioms IU863.Labels.Walsh.difLe
#print axioms IU863.Labels.Walsh.difEq
#print axioms IU863.Labels.Walsh.zLaw
#print axioms IU863.Labels.Walsh.zLin
#print axioms IU863.Labels.Walsh.zOrdered
#print axioms IU863.Labels.Walsh.nle
#print axioms IU863.Labels.Walsh.nltZ
#print axioms IU863.Labels.Walsh.neqZ
#print axioms IU863.Labels.Walsh.n0
#print axioms IU863.Labels.Walsh.n1
#print axioms IU863.Labels.Walsh.nn
#print axioms IU863.Labels.Walsh.nadd
#print axioms IU863.Labels.Walsh.nmul
#print axioms IU863.Labels.Walsh.ns
#print axioms IU863.Labels.Walsh.ndif
#print axioms IU863.Labels.Walsh.square
#print axioms IU863.Labels.Walsh.poly
#print axioms IU863.Labels.Walsh.pos
#print axioms IU863.Labels.Walsh.reprN
#print axioms IU863.Labels.Walsh.pos_value
#print axioms IU863.Labels.Walsh.rebuild
#print axioms IU863.Labels.Walsh.ZV
#print axioms IU863.Labels.Walsh.ZV.const
#print axioms IU863.Labels.Walsh.ZV.nat
#print axioms IU863.Labels.Walsh.ZV.up
#print axioms IU863.Labels.Walsh.ZV.add
#print axioms IU863.Labels.Walsh.ZV.neg
#print axioms IU863.Labels.Walsh.ZV.sub
#print axioms IU863.Labels.Walsh.ZV.mul
#print axioms IU863.Labels.Walsh.ZV.eq
#print axioms IU863.Labels.Walsh.ZV.le
#print axioms IU863.Labels.Walsh.ZV.cond
#print axioms IU863.Labels.Walsh.ZV.posN
#print axioms IU863.Labels.Walsh.ZI
#print axioms IU863.Labels.Walsh.ZI.of_base
#print axioms IU863.Labels.Walsh.num_stretch
#print axioms IU863.Labels.Walsh.tot
#print axioms IU863.Labels.Walsh.sum
#print axioms IU863.Labels.Walsh.totD
#print axioms IU863.Labels.Walsh.sumD
#print axioms IU863.Labels.Walsh.totStep
#print axioms IU863.Labels.Walsh.tot0
#print axioms IU863.Labels.Walsh.tots
#print axioms IU863.Labels.Walsh.ZI.posI
#print axioms IU863.Labels.Walsh.ZI.negI
#print axioms IU863.Labels.Walsh.ZI.atSum
#print axioms IU863.Labels.Walsh.sum0
#print axioms IU863.Labels.Walsh.sums
#print axioms IU863.Labels.Walsh.sumLe
#print axioms IU863.Labels.Walsh.sumEq
#print axioms IU863.Labels.Walsh.ziC
#print axioms IU863.Labels.Walsh.ZI.add
#print axioms IU863.Labels.Walsh.ZI.sub
#print axioms IU863.Labels.Walsh.ZI.mul
#print axioms IU863.Labels.Walsh.sumC
#print axioms IU863.Labels.Walsh.sumAdd
#print axioms IU863.Labels.Walsh.sumMul
#print axioms IU863.Labels.Walsh.ZII
#print axioms IU863.Labels.Walsh.ZII.row
#print axioms IU863.Labels.Walsh.ZII.col
#print axioms IU863.Labels.Walsh.ZII.across
#print axioms IU863.Labels.Walsh.exchange
#print axioms IU863.Labels.Walsh.oneAt
#print axioms IU863.Labels.Walsh.oneD
#print axioms IU863.Labels.Walsh.one_yes
#print axioms IU863.Labels.Walsh.one_no
#print axioms IU863.Labels.Walsh.sumPoint
#print axioms IU863.Labels.Walsh.sumSingle
#print axioms IU863.Labels.Walsh.words
#print axioms IU863.Labels.Walsh.sample
#print axioms IU863.Labels.Walsh.volume
#print axioms IU863.Labels.Walsh.mass
#print axioms IU863.Labels.Walsh.ZR
#print axioms IU863.Labels.Walsh.ZRR
#print axioms IU863.Labels.Walsh.vol_pos
#print axioms IU863.Labels.Walsh.vol_sq
#print axioms IU863.Labels.Walsh.sampleD
#print axioms IU863.Labels.Walsh.word_list
#print axioms IU863.Labels.Walsh.sample_word
#print axioms IU863.Labels.Walsh.sample_inj
#print axioms IU863.Labels.Walsh.sample_exists
#print axioms IU863.Labels.Walsh.agrees
#print axioms IU863.Labels.Walsh.chain
#print axioms IU863.Labels.Walsh.ZR.array
#print axioms IU863.Labels.Walsh.ZR.add
#print axioms IU863.Labels.Walsh.ZR.sub
#print axioms IU863.Labels.Walsh.ZR.mul
#print axioms IU863.Labels.Walsh.zrC
#print axioms IU863.Labels.Walsh.massD
#print axioms IU863.Labels.Walsh.massEq
#print axioms IU863.Labels.Walsh.massLe
#print axioms IU863.Labels.Walsh.massC
#print axioms IU863.Labels.Walsh.massAdd
#print axioms IU863.Labels.Walsh.massMul
#print axioms IU863.Labels.Walsh.massRight
#print axioms IU863.Labels.Walsh.massSwap
#print axioms IU863.Labels.Walsh.restricted
#print axioms IU863.Labels.Walsh.weight
#print axioms IU863.Labels.Walsh.weightR
#print axioms IU863.Labels.Walsh.massSize
#print axioms IU863.Labels.Walsh.scaleMass
#print axioms IU863.Labels.Walsh.Flat
#print axioms IU863.Labels.Walsh.MapR
#print axioms IU863.Labels.Walsh.massSingle
#print axioms IU863.Labels.Walsh.massPoint
#print axioms IU863.Labels.Walsh.massPerm
#print axioms IU863.Labels.Walsh.weightFlat
#print axioms IU863.Labels.Walsh.joint
#print axioms IU863.Labels.Walsh.jointPoint
#print axioms IU863.Labels.Walsh.splitMass
#print axioms IU863.Labels.Walsh.slide
#print axioms IU863.Labels.Walsh.phase
#print axioms IU863.Labels.Walsh.twist
#print axioms IU863.Labels.Walsh.slideD
#print axioms IU863.Labels.Walsh.phaseD
#print axioms IU863.Labels.Walsh.incStep
#print axioms IU863.Labels.Walsh.slide_zero
#print axioms IU863.Labels.Walsh.slide_s
#print axioms IU863.Labels.Walsh.twistD
#print axioms IU863.Labels.Walsh.twist_bit
#print axioms IU863.Labels.Walsh.twist_twice
#print axioms IU863.Labels.Walsh.twist_agree
#print axioms IU863.Labels.Walsh.original
#print axioms IU863.Labels.Walsh.equivariant
#print axioms IU863.Labels.Walsh.twistMass
#print axioms IU863.Labels.Walsh.excluded
#print axioms IU863.Labels.Walsh.lose
#print axioms IU863.Labels.Walsh.excludedD
#print axioms IU863.Labels.Walsh.loseD
#print axioms IU863.Labels.Walsh.excludedR
#print axioms IU863.Labels.Walsh.loseR
#print axioms IU863.Labels.Walsh.excludedL
#print axioms IU863.Labels.Walsh.loseL
#print axioms IU863.Labels.Walsh.outR
#print axioms IU863.Labels.Walsh.outL
#print axioms IU863.Labels.Walsh.missR
#print axioms IU863.Labels.Walsh.missL
#print axioms IU863.Labels.Walsh.costOut
#print axioms IU863.Labels.Walsh.costMiss
#print axioms IU863.Labels.Walsh.costOutD
#print axioms IU863.Labels.Walsh.costMissD
#print axioms IU863.Labels.Walsh.out_total
#print axioms IU863.Labels.Walsh.miss_total
#print axioms IU863.Labels.Walsh.twist_size
#print axioms IU863.Labels.Walsh.half
#print axioms IU863.Labels.Walsh.acc
#print axioms IU863.Labels.Walsh.nhalf
#print axioms IU863.Labels.Walsh.nfull
#print axioms IU863.Labels.Walsh.vol0
#print axioms IU863.Labels.Walsh.volS
#print axioms IU863.Labels.Walsh.vol10
#print axioms IU863.Labels.Walsh.vol3
#print axioms IU863.Labels.Walsh.mass_bounds
#print axioms IU863.Labels.Walsh.combined
#print axioms IU863.Labels.Walsh.negbit
#print axioms IU863.Labels.Walsh.paritySum
#print axioms IU863.Labels.Walsh.chi
#print axioms IU863.Labels.Walsh.parityD
#print axioms IU863.Labels.Walsh.chiD
#print axioms IU863.Labels.Walsh.chiR
#print axioms IU863.Labels.Walsh.parity_step
#print axioms IU863.Labels.Walsh.chi0
#print axioms IU863.Labels.Walsh.chiS
#print axioms IU863.Labels.Walsh.chi_comm
#print axioms IU863.Labels.Walsh.chi_sq
#print axioms IU863.Labels.Walsh.chi_flat
#print axioms IU863.Labels.Walsh.Empty
#print axioms IU863.Labels.Walsh.emptyD
#print axioms IU863.Labels.Walsh.chi_empty
#print axioms IU863.Labels.Walsh.toggleBit
#print axioms IU863.Labels.Walsh.toggleD
#print axioms IU863.Labels.Walsh.toggled
#print axioms IU863.Labels.Walsh.toggle_inv
#print axioms IU863.Labels.Walsh.toggle_flat
#print axioms IU863.Labels.Walsh.cancelPair
#print axioms IU863.Labels.Walsh.member
#print axioms IU863.Labels.Walsh.change
#print axioms IU863.Labels.Walsh.memberD
#print axioms IU863.Labels.Walsh.member_s
#print axioms IU863.Labels.Walsh.change_sign
#print axioms IU863.Labels.Walsh.Different
#print axioms IU863.Labels.Walsh.Wires
#print axioms IU863.Labels.Walsh.Wires.sign
#print axioms IU863.Labels.Walsh.Wires.zr
#print axioms IU863.Labels.Walsh.orthogonal
#print axioms IU863.Labels.Walsh.different_same
#print axioms IU863.Labels.Walsh.orth_same
#print axioms IU863.Labels.Walsh.idWire
#print axioms IU863.Labels.Walsh.rollD
#print axioms IU863.Labels.Walsh.up_inj
#print axioms IU863.Labels.Walsh.rollWire
#print axioms IU863.Labels.Walsh.coeff
#print axioms IU863.Labels.Walsh.synth
#print axioms IU863.Labels.Walsh.coeffR
#print axioms IU863.Labels.Walsh.coeffFlat
#print axioms IU863.Labels.Walsh.synthR
#print axioms IU863.Labels.Walsh.expand
#print axioms IU863.Labels.Walsh.synth_swap
#print axioms IU863.Labels.Walsh.pairing
#print axioms IU863.Labels.Walsh.energy
#print axioms IU863.Labels.Walsh.positive_energy
#print axioms IU863.Labels.Walsh.synth_energy
#print axioms IU863.Labels.Walsh.parseval
#print axioms IU863.Labels.Walsh.coeff_empty
#print axioms IU863.Labels.Walsh.Peak
#print axioms IU863.Labels.Walsh.Tagged
#print axioms IU863.Labels.Walsh.tagD
#print axioms IU863.Labels.Walsh.tag_move
#print axioms IU863.Labels.Walsh.Peak.le
#print axioms IU863.Labels.Walsh.tag_unique
#print axioms IU863.Labels.Walsh.hi_bound
#print axioms IU863.Labels.Walsh.peak_exists
#print axioms IU863.Labels.Walsh.col_le
#print axioms IU863.Labels.Walsh.leading
#print axioms IU863.Labels.Walsh.distinct_good
#print axioms IU863.Labels.Walsh.Family
#print axioms IU863.Labels.Walsh.total
#print axioms IU863.Labels.Walsh.Family.atReal
#print axioms IU863.Labels.Walsh.Family.atNat
#print axioms IU863.Labels.Walsh.Family.mul
#print axioms IU863.Labels.Walsh.Family.sum
#print axioms IU863.Labels.Walsh.Family.integral
#print axioms IU863.Labels.Walsh.Family.norm
#print axioms IU863.Labels.Walsh.switch
#print axioms IU863.Labels.Walsh.total_mul
#print axioms IU863.Labels.Walsh.disjoint_energy
#print axioms IU863.Labels.Walsh.schwarz64
#print axioms IU863.Labels.Walsh.energy64
#print axioms IU863.Labels.Walsh.good
#print axioms IU863.Labels.Walsh.bad
#print axioms IU863.Labels.Walsh.projected
#print axioms IU863.Labels.Walsh.goodD
#print axioms IU863.Labels.Walsh.badD
#print axioms IU863.Labels.Walsh.goodL
#print axioms IU863.Labels.Walsh.badL
#print axioms IU863.Labels.Walsh.projectedD
#print axioms IU863.Labels.Walsh.good_energy
#print axioms IU863.Labels.Walsh.bad_energy
#print axioms IU863.Labels.Walsh.cross_good
#print axioms IU863.Labels.Walsh.split_synth
#print axioms IU863.Labels.Walsh.good_total
#print axioms IU863.Labels.Walsh.bad_total
#print axioms IU863.Labels.Walsh.norm_pair
#print axioms IU863.Labels.Walsh.neighbors
#print axioms IU863.Labels.Walsh.score
#print axioms IU863.Labels.Walsh.neighborD
#print axioms IU863.Labels.Walsh.scoreR
#print axioms IU863.Labels.Walsh.normalize
#print axioms IU863.Labels.Walsh.cancel_le
#print axioms IU863.Labels.Walsh.centered_bound
#print axioms IU863.Labels.Walsh.centered
#print axioms IU863.Labels.Walsh.centerR
#print axioms IU863.Labels.Walsh.centerL
#print axioms IU863.Labels.Walsh.center0
#print axioms IU863.Labels.Walsh.variance
#print axioms IU863.Labels.Walsh.variance_score
#print axioms IU863.Labels.Walsh.hit
#print axioms IU863.Labels.Walsh.hitR
#print axioms IU863.Labels.Walsh.score_hit
#print axioms IU863.Labels.Walsh.centered_hit
#print axioms IU863.Labels.Walsh.majority_loss
#print axioms IU863.Labels.Walsh.step_event
#print axioms IU863.Labels.Walsh.step_weight
#print axioms IU863.Labels.Walsh.start
#print axioms IU863.Labels.Walsh.zero_cost
#print axioms IU863.Labels.Walsh.next_cost
#print axioms IU863.Labels.Walsh.levels
#print axioms IU863.Labels.Walsh.no_excess
#print axioms IU863.Labels.Walsh.right_enlargement
#print axioms IU863.Labels.no_undecoded
#print axioms IU863.Labels.listed_computes
#print axioms IU863.inverse_fibers_no_finite_selection
#print axioms IU863.printed_inverse_fibers_8_6_3

open Lean in
run_cmd do
  let env ← getEnv
  let names : List (Name × Name) := [
    (`IU863.Labels.Walsh.times,`IU863Products),
    (`IU863.Labels.Walsh.timesD,`IU863Products),
    (`IU863.Labels.Walsh.tm0,`IU863Products),
    (`IU863.Labels.Walsh.tms,`IU863Products),
    (`IU863.Labels.Walsh.tmz,`IU863Products),
    (`IU863.Labels.Walsh.tma,`IU863Products),
    (`IU863.Labels.Walsh.tml,`IU863Products),
    (`IU863.Labels.Walsh.tmc,`IU863Products),
    (`IU863.Labels.Walsh.tm_assoc,`IU863Products),
    (`IU863.Labels.Walsh.tm_lt,`IU863Products),
    (`IU863.Labels.Walsh.numeral,`IU863Products),
    (`IU863.Labels.Walsh.powers,`IU863Products),
    (`IU863.Labels.Walsh.natRing,`IU863Products),
    (`IU863.Labels.Walsh.natCancel,`IU863Products),
    (`IU863.Labels.Walsh.natOrder,`IU863Products),
    (`IU863.Labels.Walsh.natLaw,`IU863Products),
    (`IU863.Labels.Walsh.natOrdRing,`IU863Products),
    (`IU863.Labels.Walsh.natApart,`IU863Products),
    (`IU863.Labels.Walsh.Z,`IU863Signed),
    (`IU863.Labels.Walsh.zRing,`IU863Signed),
    (`IU863.Labels.Walsh.zLE,`IU863Signed),
    (`IU863.Labels.Walsh.zLT,`IU863Signed),
    (`IU863.Labels.Walsh.zPre,`IU863Signed),
    (`IU863.Labels.Walsh.zInd,`IU863Signed),
    (`IU863.Labels.Walsh.num,`IU863Signed),
    (`IU863.Labels.Walsh.dif,`IU863Signed),
    (`IU863.Labels.Walsh.difLe,`IU863Signed),
    (`IU863.Labels.Walsh.difEq,`IU863Signed),
    (`IU863.Labels.Walsh.zLaw,`IU863Signed),
    (`IU863.Labels.Walsh.zLin,`IU863Signed),
    (`IU863.Labels.Walsh.zOrdered,`IU863Signed),
    (`IU863.Labels.Walsh.nle,`IU863Signed),
    (`IU863.Labels.Walsh.nltZ,`IU863Signed),
    (`IU863.Labels.Walsh.neqZ,`IU863Signed),
    (`IU863.Labels.Walsh.n0,`IU863Signed),
    (`IU863.Labels.Walsh.n1,`IU863Signed),
    (`IU863.Labels.Walsh.nn,`IU863Signed),
    (`IU863.Labels.Walsh.nadd,`IU863Signed),
    (`IU863.Labels.Walsh.nmul,`IU863Signed),
    (`IU863.Labels.Walsh.ns,`IU863Signed),
    (`IU863.Labels.Walsh.ndif,`IU863Signed),
    (`IU863.Labels.Walsh.square,`IU863Signed),
    (`IU863.Labels.Walsh.poly,`IU863Signed),
    (`IU863.Labels.Walsh.pos,`IU863IntegerDef),
    (`IU863.Labels.Walsh.reprN,`IU863IntegerDef),
    (`IU863.Labels.Walsh.pos_value,`IU863IntegerDef),
    (`IU863.Labels.Walsh.rebuild,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.const,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.nat,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.up,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.add,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.neg,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.sub,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.mul,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.eq,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.le,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.cond,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZV.posN,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZI,`IU863IntegerDef),
    (`IU863.Labels.Walsh.ZI.of_base,`IU863IntegerDef),
    (`IU863.Labels.Walsh.num_stretch,`IU863IntegerDef),
    (`IU863.Labels.Walsh.tot,`IU863Sum),
    (`IU863.Labels.Walsh.sum,`IU863Sum),
    (`IU863.Labels.Walsh.totD,`IU863Sum),
    (`IU863.Labels.Walsh.sumD,`IU863Sum),
    (`IU863.Labels.Walsh.totStep,`IU863Sum),
    (`IU863.Labels.Walsh.tot0,`IU863Sum),
    (`IU863.Labels.Walsh.tots,`IU863Sum),
    (`IU863.Labels.Walsh.ZI.posI,`IU863Sum),
    (`IU863.Labels.Walsh.ZI.negI,`IU863Sum),
    (`IU863.Labels.Walsh.ZI.atSum,`IU863Sum),
    (`IU863.Labels.Walsh.sum0,`IU863Sum),
    (`IU863.Labels.Walsh.sums,`IU863Sum),
    (`IU863.Labels.Walsh.sumLe,`IU863Sum),
    (`IU863.Labels.Walsh.sumEq,`IU863Sum),
    (`IU863.Labels.Walsh.ziC,`IU863Sum),
    (`IU863.Labels.Walsh.ZI.add,`IU863Sum),
    (`IU863.Labels.Walsh.ZI.sub,`IU863Sum),
    (`IU863.Labels.Walsh.ZI.mul,`IU863Sum),
    (`IU863.Labels.Walsh.sumC,`IU863Sum),
    (`IU863.Labels.Walsh.sumAdd,`IU863Sum),
    (`IU863.Labels.Walsh.sumMul,`IU863Sum),
    (`IU863.Labels.Walsh.ZII,`IU863Exchange),
    (`IU863.Labels.Walsh.ZII.row,`IU863Exchange),
    (`IU863.Labels.Walsh.ZII.col,`IU863Exchange),
    (`IU863.Labels.Walsh.ZII.across,`IU863Exchange),
    (`IU863.Labels.Walsh.exchange,`IU863Exchange),
    (`IU863.Labels.Walsh.oneAt,`IU863Exchange),
    (`IU863.Labels.Walsh.oneD,`IU863Exchange),
    (`IU863.Labels.Walsh.one_yes,`IU863Exchange),
    (`IU863.Labels.Walsh.one_no,`IU863Exchange),
    (`IU863.Labels.Walsh.sumPoint,`IU863Exchange),
    (`IU863.Labels.Walsh.sumSingle,`IU863Exchange),
    (`IU863.Labels.Walsh.words,`IU863Mass),
    (`IU863.Labels.Walsh.sample,`IU863Mass),
    (`IU863.Labels.Walsh.volume,`IU863Mass),
    (`IU863.Labels.Walsh.mass,`IU863Mass),
    (`IU863.Labels.Walsh.ZR,`IU863Mass),
    (`IU863.Labels.Walsh.ZRR,`IU863Mass),
    (`IU863.Labels.Walsh.vol_pos,`IU863Mass),
    (`IU863.Labels.Walsh.vol_sq,`IU863Mass),
    (`IU863.Labels.Walsh.sampleD,`IU863Mass),
    (`IU863.Labels.Walsh.word_list,`IU863Mass),
    (`IU863.Labels.Walsh.sample_word,`IU863Mass),
    (`IU863.Labels.Walsh.sample_inj,`IU863Mass),
    (`IU863.Labels.Walsh.sample_exists,`IU863Mass),
    (`IU863.Labels.Walsh.agrees,`IU863Mass),
    (`IU863.Labels.Walsh.chain,`IU863Mass),
    (`IU863.Labels.Walsh.ZR.array,`IU863Mass),
    (`IU863.Labels.Walsh.ZR.add,`IU863Mass),
    (`IU863.Labels.Walsh.ZR.sub,`IU863Mass),
    (`IU863.Labels.Walsh.ZR.mul,`IU863Mass),
    (`IU863.Labels.Walsh.zrC,`IU863Mass),
    (`IU863.Labels.Walsh.massD,`IU863Mass),
    (`IU863.Labels.Walsh.massEq,`IU863Mass),
    (`IU863.Labels.Walsh.massLe,`IU863Mass),
    (`IU863.Labels.Walsh.massC,`IU863Mass),
    (`IU863.Labels.Walsh.massAdd,`IU863Mass),
    (`IU863.Labels.Walsh.massMul,`IU863Mass),
    (`IU863.Labels.Walsh.massRight,`IU863Mass),
    (`IU863.Labels.Walsh.massSwap,`IU863Mass),
    (`IU863.Labels.Walsh.restricted,`IU863Count),
    (`IU863.Labels.Walsh.weight,`IU863Count),
    (`IU863.Labels.Walsh.weightR,`IU863Count),
    (`IU863.Labels.Walsh.massSize,`IU863Count),
    (`IU863.Labels.Walsh.scaleMass,`IU863Count),
    (`IU863.Labels.Walsh.Flat,`IU863Reindex),
    (`IU863.Labels.Walsh.MapR,`IU863Reindex),
    (`IU863.Labels.Walsh.massSingle,`IU863Reindex),
    (`IU863.Labels.Walsh.massPoint,`IU863Reindex),
    (`IU863.Labels.Walsh.massPerm,`IU863Reindex),
    (`IU863.Labels.Walsh.weightFlat,`IU863Reindex),
    (`IU863.Labels.Walsh.joint,`IU863Reindex),
    (`IU863.Labels.Walsh.jointPoint,`IU863Reindex),
    (`IU863.Labels.Walsh.splitMass,`IU863Reindex),
    (`IU863.Labels.Walsh.slide,`IU863Offsets),
    (`IU863.Labels.Walsh.phase,`IU863Offsets),
    (`IU863.Labels.Walsh.twist,`IU863Offsets),
    (`IU863.Labels.Walsh.slideD,`IU863Offsets),
    (`IU863.Labels.Walsh.phaseD,`IU863Offsets),
    (`IU863.Labels.Walsh.incStep,`IU863Offsets),
    (`IU863.Labels.Walsh.slide_zero,`IU863Offsets),
    (`IU863.Labels.Walsh.slide_s,`IU863Offsets),
    (`IU863.Labels.Walsh.twistD,`IU863Offsets),
    (`IU863.Labels.Walsh.twist_bit,`IU863Offsets),
    (`IU863.Labels.Walsh.twist_twice,`IU863Offsets),
    (`IU863.Labels.Walsh.twist_agree,`IU863Offsets),
    (`IU863.Labels.Walsh.original,`IU863Offsets),
    (`IU863.Labels.Walsh.equivariant,`IU863Offsets),
    (`IU863.Labels.Walsh.twistMass,`IU863Offsets),
    (`IU863.Labels.Walsh.excluded,`IU863Sections),
    (`IU863.Labels.Walsh.lose,`IU863Sections),
    (`IU863.Labels.Walsh.excludedD,`IU863Sections),
    (`IU863.Labels.Walsh.loseD,`IU863Sections),
    (`IU863.Labels.Walsh.excludedR,`IU863Sections),
    (`IU863.Labels.Walsh.loseR,`IU863Sections),
    (`IU863.Labels.Walsh.excludedL,`IU863Sections),
    (`IU863.Labels.Walsh.loseL,`IU863Sections),
    (`IU863.Labels.Walsh.outR,`IU863Sections),
    (`IU863.Labels.Walsh.outL,`IU863Sections),
    (`IU863.Labels.Walsh.missR,`IU863Sections),
    (`IU863.Labels.Walsh.missL,`IU863Sections),
    (`IU863.Labels.Walsh.costOut,`IU863Sections),
    (`IU863.Labels.Walsh.costMiss,`IU863Sections),
    (`IU863.Labels.Walsh.costOutD,`IU863Sections),
    (`IU863.Labels.Walsh.costMissD,`IU863Sections),
    (`IU863.Labels.Walsh.out_total,`IU863Sections),
    (`IU863.Labels.Walsh.miss_total,`IU863Sections),
    (`IU863.Labels.Walsh.twist_size,`IU863Sections),
    (`IU863.Labels.Walsh.half,`IU863Budgets),
    (`IU863.Labels.Walsh.acc,`IU863Budgets),
    (`IU863.Labels.Walsh.nhalf,`IU863Budgets),
    (`IU863.Labels.Walsh.nfull,`IU863Budgets),
    (`IU863.Labels.Walsh.vol0,`IU863Budgets),
    (`IU863.Labels.Walsh.volS,`IU863Budgets),
    (`IU863.Labels.Walsh.vol10,`IU863Budgets),
    (`IU863.Labels.Walsh.vol3,`IU863Budgets),
    (`IU863.Labels.Walsh.mass_bounds,`IU863Budgets),
    (`IU863.Labels.Walsh.combined,`IU863Budgets),
    (`IU863.Labels.Walsh.negbit,`IU863Characters),
    (`IU863.Labels.Walsh.paritySum,`IU863Characters),
    (`IU863.Labels.Walsh.chi,`IU863Characters),
    (`IU863.Labels.Walsh.parityD,`IU863Characters),
    (`IU863.Labels.Walsh.chiD,`IU863Characters),
    (`IU863.Labels.Walsh.chiR,`IU863Characters),
    (`IU863.Labels.Walsh.parity_step,`IU863Characters),
    (`IU863.Labels.Walsh.chi0,`IU863Characters),
    (`IU863.Labels.Walsh.chiS,`IU863Characters),
    (`IU863.Labels.Walsh.chi_comm,`IU863Characters),
    (`IU863.Labels.Walsh.chi_sq,`IU863Characters),
    (`IU863.Labels.Walsh.chi_flat,`IU863Characters),
    (`IU863.Labels.Walsh.Empty,`IU863Characters),
    (`IU863.Labels.Walsh.emptyD,`IU863Characters),
    (`IU863.Labels.Walsh.chi_empty,`IU863Characters),
    (`IU863.Labels.Walsh.toggleBit,`IU863FlipBit),
    (`IU863.Labels.Walsh.toggleD,`IU863FlipBit),
    (`IU863.Labels.Walsh.toggled,`IU863FlipBit),
    (`IU863.Labels.Walsh.toggle_inv,`IU863FlipBit),
    (`IU863.Labels.Walsh.toggle_flat,`IU863FlipBit),
    (`IU863.Labels.Walsh.cancelPair,`IU863FlipBit),
    (`IU863.Labels.Walsh.member,`IU863FlipBit),
    (`IU863.Labels.Walsh.change,`IU863FlipBit),
    (`IU863.Labels.Walsh.memberD,`IU863FlipBit),
    (`IU863.Labels.Walsh.member_s,`IU863FlipBit),
    (`IU863.Labels.Walsh.change_sign,`IU863FlipBit),
    (`IU863.Labels.Walsh.Different,`IU863Orthogonal),
    (`IU863.Labels.Walsh.Wires,`IU863Orthogonal),
    (`IU863.Labels.Walsh.Wires.sign,`IU863Orthogonal),
    (`IU863.Labels.Walsh.Wires.zr,`IU863Orthogonal),
    (`IU863.Labels.Walsh.orthogonal,`IU863Orthogonal),
    (`IU863.Labels.Walsh.different_same,`IU863Orthogonal),
    (`IU863.Labels.Walsh.orth_same,`IU863Orthogonal),
    (`IU863.Labels.Walsh.idWire,`IU863Orthogonal),
    (`IU863.Labels.Walsh.rollD,`IU863Orthogonal),
    (`IU863.Labels.Walsh.up_inj,`IU863Orthogonal),
    (`IU863.Labels.Walsh.rollWire,`IU863Orthogonal),
    (`IU863.Labels.Walsh.coeff,`IU863Expansion),
    (`IU863.Labels.Walsh.synth,`IU863Expansion),
    (`IU863.Labels.Walsh.coeffR,`IU863Expansion),
    (`IU863.Labels.Walsh.coeffFlat,`IU863Expansion),
    (`IU863.Labels.Walsh.synthR,`IU863Expansion),
    (`IU863.Labels.Walsh.expand,`IU863Expansion),
    (`IU863.Labels.Walsh.synth_swap,`IU863Expansion),
    (`IU863.Labels.Walsh.pairing,`IU863Expansion),
    (`IU863.Labels.Walsh.energy,`IU863Plancherel),
    (`IU863.Labels.Walsh.positive_energy,`IU863Plancherel),
    (`IU863.Labels.Walsh.synth_energy,`IU863Plancherel),
    (`IU863.Labels.Walsh.parseval,`IU863Plancherel),
    (`IU863.Labels.Walsh.coeff_empty,`IU863Plancherel),
    (`IU863.Labels.Walsh.Peak,`IU863Peaks),
    (`IU863.Labels.Walsh.Tagged,`IU863Peaks),
    (`IU863.Labels.Walsh.tagD,`IU863Peaks),
    (`IU863.Labels.Walsh.tag_move,`IU863Peaks),
    (`IU863.Labels.Walsh.Peak.le,`IU863Peaks),
    (`IU863.Labels.Walsh.tag_unique,`IU863Peaks),
    (`IU863.Labels.Walsh.hi_bound,`IU863Peaks),
    (`IU863.Labels.Walsh.peak_exists,`IU863Peaks),
    (`IU863.Labels.Walsh.col_le,`IU863Peaks),
    (`IU863.Labels.Walsh.leading,`IU863Peaks),
    (`IU863.Labels.Walsh.distinct_good,`IU863Peaks),
    (`IU863.Labels.Walsh.Family,`IU863Families),
    (`IU863.Labels.Walsh.total,`IU863Families),
    (`IU863.Labels.Walsh.Family.atReal,`IU863Families),
    (`IU863.Labels.Walsh.Family.atNat,`IU863Families),
    (`IU863.Labels.Walsh.Family.mul,`IU863Families),
    (`IU863.Labels.Walsh.Family.sum,`IU863Families),
    (`IU863.Labels.Walsh.Family.integral,`IU863Families),
    (`IU863.Labels.Walsh.Family.norm,`IU863Families),
    (`IU863.Labels.Walsh.switch,`IU863Families),
    (`IU863.Labels.Walsh.total_mul,`IU863Families),
    (`IU863.Labels.Walsh.disjoint_energy,`IU863Families),
    (`IU863.Labels.Walsh.schwarz64,`IU863Families),
    (`IU863.Labels.Walsh.energy64,`IU863Families),
    (`IU863.Labels.Walsh.good,`IU863Splitting),
    (`IU863.Labels.Walsh.bad,`IU863Splitting),
    (`IU863.Labels.Walsh.projected,`IU863Splitting),
    (`IU863.Labels.Walsh.goodD,`IU863Splitting),
    (`IU863.Labels.Walsh.badD,`IU863Splitting),
    (`IU863.Labels.Walsh.goodL,`IU863Splitting),
    (`IU863.Labels.Walsh.badL,`IU863Splitting),
    (`IU863.Labels.Walsh.projectedD,`IU863Splitting),
    (`IU863.Labels.Walsh.good_energy,`IU863Splitting),
    (`IU863.Labels.Walsh.bad_energy,`IU863Splitting),
    (`IU863.Labels.Walsh.cross_good,`IU863Splitting),
    (`IU863.Labels.Walsh.split_synth,`IU863Splitting),
    (`IU863.Labels.Walsh.good_total,`IU863Spectral),
    (`IU863.Labels.Walsh.bad_total,`IU863Spectral),
    (`IU863.Labels.Walsh.norm_pair,`IU863Spectral),
    (`IU863.Labels.Walsh.neighbors,`IU863Spectral),
    (`IU863.Labels.Walsh.score,`IU863Spectral),
    (`IU863.Labels.Walsh.neighborD,`IU863Spectral),
    (`IU863.Labels.Walsh.scoreR,`IU863Spectral),
    (`IU863.Labels.Walsh.normalize,`IU863Spectral),
    (`IU863.Labels.Walsh.cancel_le,`IU863Spectral),
    (`IU863.Labels.Walsh.centered_bound,`IU863Spectral),
    (`IU863.Labels.Walsh.centered,`IU863Center),
    (`IU863.Labels.Walsh.centerR,`IU863Center),
    (`IU863.Labels.Walsh.centerL,`IU863Center),
    (`IU863.Labels.Walsh.center0,`IU863Center),
    (`IU863.Labels.Walsh.variance,`IU863Center),
    (`IU863.Labels.Walsh.variance_score,`IU863Center),
    (`IU863.Labels.Walsh.hit,`IU863Center),
    (`IU863.Labels.Walsh.hitR,`IU863Center),
    (`IU863.Labels.Walsh.score_hit,`IU863Center),
    (`IU863.Labels.Walsh.centered_hit,`IU863Majority),
    (`IU863.Labels.Walsh.majority_loss,`IU863Majority),
    (`IU863.Labels.Walsh.step_event,`IU863Majority),
    (`IU863.Labels.Walsh.step_weight,`IU863Majority),
    (`IU863.Labels.Walsh.start,`IU863BoardBound),
    (`IU863.Labels.Walsh.zero_cost,`IU863BoardBound),
    (`IU863.Labels.Walsh.next_cost,`IU863BoardBound),
    (`IU863.Labels.Walsh.levels,`IU863BoardBound),
    (`IU863.Labels.Walsh.no_excess,`IU863BoardBound),
    (`IU863.Labels.Walsh.right_enlargement,`IU863BoardBound),
    (`IU863.Labels.no_undecoded,`IU863InverseComplete),
    (`IU863.Labels.listed_computes,`IU863InverseComplete),
    (`IU863.inverse_fibers_no_finite_selection,`IU863InverseComplete),
    (`IU863.printed_inverse_fibers_8_6_3,`IU863InverseComplete)]
  for (name, expected) in names do
    let some idx := env.getModuleIdxFor? name | throwError "missing declaration {name}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == expected do throwError "wrong owner for {name}"
    logInfo m!"{name} owned by {owner}"
