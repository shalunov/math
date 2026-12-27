import K852Final
open IU16410 IU823FO IU821FO IU852FO
universe u
#check (IU852FO.all_fibres_on_fair_tapes.{u} : ∀
    (M : Model.{u}) (_ad : AD M) (Y q g s coin : M.obj)
    (_onto : IU851.Surjection M Y q) (_small : IU851.CountableFibres M Y q)
    (_assign : Assignment M g)
    (_map : IU851.Into M (IU851.C M) (IU851.C M) s)
    (_law : IU851.Fair M coin),
    ∃ H : M.obj, Graph (val M H) H ∧
      Evidence M coin q g s (val M H) ∧
      IU851.CompletedAt M coin
        (IU851.pre M s (IU851.pre M q (good M Y q g (val M H)))) M.one ∧
      (∃ D, IU851.Borel M D ∧ read M coin D = M.empty ∧
        ∀ a : Real M, ¬M.mem a.v D → ∀ t, M.mem t (IU851.C M) →
          read M q t = read M q (read M s a.v) →
          Graph (val M (read M g t)) (read M g t) ∧
          ∃ k, ∀ n, k ≤ n → val M (read M g t) n ≤ val M H n) ∧
      ∀ W μ, RepresentsBy M Y q W μ → Samples M coin μ s →
        M.mem (good M Y q g (val M H)) W ∧
        IU851.Often M W (fun y => ∀ t, M.mem t (IU851.fibre M q y) →
          ∃ k, ∀ n, k ≤ n → val M (read M g t) n ≤ val M H n))
#check IU821FO.printed_local_selection_measure_821
#check IU852FO.diagonal
#check IU852FO.all_fibres
#check IU852FO.law_least
#check IU852FO.law_series
#check IU852FO.small_null
#check IU852FO.law_exception
#check IU852FO.induced_often
#check IU852FO.push_completed
#print IU852FO.Assignment
#print IU852FO.Dominates
#print IU852FO.Evidence
#print IU852FO.LawQuantiles
#print IU852FO.LawThreshold
#print IU852FO.Upper
#print IU852FO.RepresentsBy
#print IU852FO.Samples
#print IU851.Represents
#print IU851.Commutes
#print axioms IU821FO.printed_local_selection_measure_821
#print axioms IU851.completed_unique
#print axioms IU852FO.Assignment
#print axioms IU852FO.EventuallyLE
#print axioms IU852FO.eventual_trans
#print axioms IU852FO.Dominates
#print axioms IU852FO.dominatesD
#print axioms IU852FO.FinBound
#print axioms IU852FO.finD
#print axioms IU852FO.finite_max
#print axioms IU852FO.diagonal
#print axioms IU852FO.decode
#print axioms IU852FO.decodeD
#print axioms IU852FO.decode_in
#print axioms IU852FO.encode
#print axioms IU852FO.internalize
#print axioms IU852FO.thin_lower
#print axioms IU852FO.Numeric
#print axioms IU852FO.BoundedOff
#print axioms IU852FO.offD
#print axioms IU852FO.small_loss
#print axioms IU852FO.one_hot
#print axioms IU852FO.prod
#print axioms IU852FO.productD
#print axioms IU852FO.mul0
#print axioms IU852FO.mulS
#print axioms IU852FO.zmul
#print axioms IU852FO.mul1
#print axioms IU852FO.Smul
#print axioms IU852FO.mulC
#print axioms IU852FO.oneMul
#print axioms IU852FO.mulP
#print axioms IU852FO.Pmul
#print axioms IU852FO.mulA
#print axioms IU852FO.mulSwap
#print axioms IU852FO.nzPos
#print axioms IU852FO.mulLe
#print axioms IU852FO.mulLt
#print axioms IU852FO.mulDrop
#print axioms IU852FO.mulPos
#print axioms IU852FO.sumLt
#print axioms IU852FO.mulPow
#print axioms IU852FO.pow_grows
#print axioms IU852FO.Upper
#print axioms IU852FO.upperD
#print axioms IU852FO.below_lt
#print axioms IU852FO.rise
#print axioms IU852FO.below_pos
#print axioms IU852FO.below_mono
#print axioms IU852FO.upper_sub
#print axioms IU852FO.upper_half
#print axioms IU852FO.upper_add
#print axioms IU852FO.event
#print axioms IU852FO.mem_event
#print axioms IU852FO.mem_real
#print axioms IU852FO.eventD
#print axioms IU852FO.event_seq
#print axioms IU852FO.region_ex
#print axioms IU852FO.unites
#print axioms IU852FO.measurable_union
#print axioms IU852FO.measurable_neg
#print axioms IU852FO.atom
#print axioms IU852FO.atomD
#print axioms IU852FO.atomR
#print axioms IU852FO.cylinder
#print axioms IU852FO.atom_measurable
#print axioms IU852FO.local_measurable
#print axioms IU852FO.event_add
#print axioms IU852FO.same_atom
#print axioms IU852FO.split_atom
#print axioms IU852FO.atom_upper
#print axioms IU852FO.initial
#print axioms IU852FO.initialD
#print axioms IU852FO.initialL
#print axioms IU852FO.local_upper
#print axioms IU852FO.open_measurable
#print axioms IU852FO.measurable_all
#print axioms IU852FO.open_upper
#print axioms IU852FO.below_cover
#print axioms IU852FO.small_null
#print axioms IU852FO.thin_in_law
#print axioms IU852FO.vanishing
#print axioms IU852FO.small_tail
#print axioms IU852FO.Observable
#print axioms IU852FO.Threshold
#print axioms IU852FO.Quantiles
#print axioms IU852FO.thresholdD
#print axioms IU852FO.least_quantiles
#print axioms IU852FO.exceedance_sum
#print axioms IU852FO.bad_thin
#print axioms IU852FO.null_code
#print axioms IU852FO.eventualD
#print axioms IU852FO.point
#print axioms IU852FO.FibreRelation
#print axioms IU852FO.relation_exists
#print axioms IU852FO.reads_value
#print axioms IU852FO.chosen
#print axioms IU852FO.chosen_rel
#print axioms IU852FO.coordinate
#print axioms IU852FO.coordinateD
#print axioms IU852FO.coordinate_graph
#print axioms IU852FO.Miss
#print axioms IU852FO.common_null
#print axioms IU852FO.good
#print axioms IU852FO.good_iff
#print axioms IU852FO.Data
#print axioms IU852FO.all_fibres
#print axioms IU852FO.BSet
#print axioms IU852FO.empty_event
#print axioms IU852FO.restrict_const
#print axioms IU852FO.measurable_inter
#print axioms IU852FO.measurable_allN
#print axioms IU852FO.measurable_bits
#print axioms IU852FO.Marked
#print axioms IU852FO.markedD
#print axioms IU852FO.measurable_mark
#print axioms IU852FO.Above
#print axioms IU852FO.aboveD
#print axioms IU852FO.measurable_above
#print axioms IU852FO.LawThreshold
#print axioms IU852FO.LawQuantiles
#print axioms IU852FO.lawThresholdD
#print axioms IU852FO.upper_thin
#print axioms IU852FO.law_least
#print axioms IU852FO.upper_either
#print axioms IU852FO.Over
#print axioms IU852FO.Window
#print axioms IU852FO.Later
#print axioms IU852FO.overD
#print axioms IU852FO.windowD
#print axioms IU852FO.winR
#print axioms IU852FO.laterD
#print axioms IU852FO.window_borel
#print axioms IU852FO.windowV
#print axioms IU852FO.window_upper
#print axioms IU852FO.law_series
#print axioms IU852FO.UnboundedAt
#print axioms IU852FO.failR
#print axioms IU852FO.law_exception
#print axioms IU852FO.Samples
#print axioms IU852FO.RepresentsBy
#print axioms IU852FO.OnFibre
#print axioms IU852FO.ConullOnFibres
#print axioms IU852FO.null_union
#print axioms IU852FO.push_completed
#print axioms IU852FO.conull_of_selection
#print axioms IU852FO.Evidence
#print axioms IU852FO.full_preimage
#print axioms IU852FO.induced_often
#print axioms IU852FO.all_fibres_on_fair_tapes
