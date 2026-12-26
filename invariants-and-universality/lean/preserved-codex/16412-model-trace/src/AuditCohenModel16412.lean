import SpectrumFromModel

/-! Re-import the final object, print the exact interfaces, and inspect
the transitive axioms of every new named theorem and definition. -/
set_option autoImplicit false
set_option warningAsError true
set_option format.width 180
open IU16410 IU16410.ModelTrace InvariantsUniversality.CohenSpectrum

#print IU16410.OrdinarySubsetNames
#print IU16410.ForcingConstruction
#print IU16410.ModelTrace.represented
#print IU16410.ModelTrace.Full
#print InvariantsUniversality.CohenSpectrum.HostCount
#print InvariantsUniversality.CohenSpectrum.primeGuests
#check IU16410.ordinarySubsetNames_of_model
#check IU16410.ModelTrace.internal_count
#check IU16410.ModelTrace.printed_16412_from_model
#check IU16410.ModelTrace.provider_boundary
#check IU16410.ModelTrace.prepared_boundary
#check fun (E : IU16410.CohenExtension) (R : TraceRealization E) =>
  printed_16412_exact_spectrum (originalReceiver R)


-- ModelSeparation
#print axioms IU16410.NameProof.FO
#print axioms IU16410.NameProof.dand
#print axioms IU16410.NameProof.dor
#print axioms IU16410.NameProof.dimp
#print axioms IU16410.NameProof.diff
#print axioms IU16410.NameProof.dnot
#print axioms IU16410.NameProof.dall
#print axioms IU16410.NameProof.dex
#print axioms IU16410.NameProof.deq
#print axioms IU16410.NameProof.dmem
#print axioms IU16410.NameProof.dsub
#print axioms IU16410.NameProof.dord
#print axioms IU16410.NameProof.dent
#print axioms IU16410.NameProof.separate
#print axioms IU16410.NameProof.replaceSet
#print axioms IU16410.NameProof.insert_spec
#print axioms IU16410.NameProof.succ_spec
#print axioms IU16410.NameProof.succ_eq
#print axioms IU16410.NameProof.union_eq
#print axioms IU16410.NameProof.fo_equiv
#print axioms IU16410.NameProof.dsuc
#print axioms IU16410.NameProof.duni
#print axioms IU16410.NameProof.noCycle

-- GroundClosure
#print axioms IU16410.NameProof.Run
#print axioms IU16410.NameProof.Stage
#print axioms IU16410.NameProof.Value
#print axioms IU16410.NameProof.dRun
#print axioms IU16410.NameProof.dStage
#print axioms IU16410.NameProof.dValue
#print axioms IU16410.NameProof.stage_zero
#print axioms IU16410.NameProof.run_prev
#print axioms IU16410.NameProof.stage_next
#print axioms IU16410.NameProof.stages
#print axioms IU16410.NameProof.transitive_hull

-- CheckRelation
#print axioms IU16410.NameProof.bound
#print axioms IU16410.NameProof.Cell
#print axioms IU16410.NameProof.Extends
#print axioms IU16410.NameProof.LeftRead
#print axioms IU16410.NameProof.RightRead
#print axioms IU16410.NameProof.Step
#print axioms IU16410.NameProof.Post
#print axioms IU16410.NameProof.Fixed
#print axioms IU16410.NameProof.ordered_bound
#print axioms IU16410.NameProof.child
#print axioms IU16410.NameProof.dCell
#print axioms IU16410.NameProof.dExt
#print axioms IU16410.NameProof.dLeft
#print axioms IU16410.NameProof.dRight
#print axioms IU16410.NameProof.dStep
#print axioms IU16410.NameProof.dPost
#print axioms IU16410.NameProof.dGreatest
#print axioms IU16410.NameProof.monotone_step
#print axioms IU16410.NameProof.fixed_exists

-- GenericComparison
#print axioms IU16410.NameProof.Decision
#print axioms IU16410.NameProof.dDecision
#print axioms IU16410.NameProof.decide_dense
#print axioms IU16410.NameProof.sub_trans
#print axioms IU16410.NameProof.InG
#print axioms IU16410.NameProof.cond
#print axioms IU16410.NameProof.meets_fo
#print axioms IU16410.NameProof.meets_below
#print axioms IU16410.NameProof.generic_left
#print axioms IU16410.NameProof.generic_right
#print axioms IU16410.NameProof.generic_decision

-- ValuationTransport
#print axioms IU16410.NameProof.lift_mem
#print axioms IU16410.NameProof.lift_pair
#print axioms IU16410.NameProof.lift_ord
#print axioms IU16410.NameProof.lift_entry
#print axioms IU16410.NameProof.lift_cell
#print axioms IU16410.NameProof.lift_trans
#print axioms IU16410.NameProof.unlift_entry
#print axioms IU16410.NameProof.Eval
#print axioms IU16410.NameProof.ValAt
#print axioms IU16410.NameProof.Active
#print axioms IU16410.NameProof.Eval.active
#print axioms IU16410.NameProof.Eval.members
#print axioms IU16410.NameProof.Eval.graph_eq
#print axioms IU16410.NameProof.Agrees
#print axioms IU16410.NameProof.Comparison
#print axioms IU16410.NameProof.Eval.agreement

-- CheckTruth
#print axioms IU16410.NameProof.dFailure
#print axioms IU16410.NameProof.strengthen
#print axioms IU16410.NameProof.comparison_step
#print axioms IU16410.NameProof.check_truth

-- OrdinaryFromModel
#print axioms IU16410.NameProof.ordinary_graph
#print axioms IU16410.NameProof.reads_valuation
#print axioms IU16410.ordinarySubsetNames_of_model

-- ModelTrace
#print axioms IU16410.ModelTrace.represented
#print axioms IU16410.ModelTrace.Full
#print axioms IU16410.ModelTrace.readName
#print axioms IU16410.ModelTrace.represented_iff
#print axioms IU16410.ModelTrace.full_iff
#print axioms IU16410.ModelTrace.trace
#print axioms IU16410.ModelTrace.trace_injective
#print axioms IU16410.ModelTrace.trace_range
#print axioms IU16410.ModelTrace.Full.power
#print axioms IU16410.ModelTrace.Full.restrict
#print axioms IU16410.ModelTrace.numeral
#print axioms IU16410.ModelTrace.numeral_mem
#print axioms IU16410.ModelTrace.natCode
#print axioms IU16410.ModelTrace.natCode_injective
#print axioms IU16410.ModelTrace.missing_subset
#print axioms IU16410.ModelTrace.Full.nat_surjective
#print axioms IU16410.ModelTrace.Full.standard_omega

-- NameCoding
#print axioms IU16410.ModelTrace.map_entry
#print axioms IU16410.ModelTrace.map_unique
#print axioms IU16410.ModelTrace.two_values
#print axioms IU16410.ModelTrace.Point
#print axioms IU16410.ModelTrace.points
#print axioms IU16410.ModelTrace.Code
#print axioms IU16410.ModelTrace.Coding
#print axioms IU16410.ModelTrace.coding
#print axioms IU16410.ModelTrace.compress
#print axioms IU16410.ModelTrace.internal_count

-- GroundSuccessor
#print axioms IU16410.ModelTrace.before
#print axioms IU16410.ModelTrace.Full.wf
#print axioms IU16410.ModelTrace.sub_mk
#print axioms IU16410.ModelTrace.below_next
#print axioms IU16410.ModelTrace.next_bound

-- FullRelations
#print axioms IU16410.ModelTrace.Full.relation
#print axioms IU16410.ModelTrace.Full.bijection
#print axioms IU16410.ModelTrace.Full.strict

-- RealizedCardinals
#print axioms IU16410.ModelTrace.segment_size
#print axioms IU16410.ModelTrace.index_aleph
#print axioms IU16410.ModelTrace.Full.order
#print axioms IU16410.ModelTrace.Full.initial
#print axioms IU16410.ModelTrace.Full.omega
#print axioms IU16410.ModelTrace.Full.omegaOne
#print axioms IU16410.ModelTrace.Full.cardinal_below
#print axioms IU16410.ModelTrace.Full.K
#print axioms IU16410.ModelTrace.lift_size
#print axioms IU16410.ModelTrace.Full.continuum

-- SuccessorTransfer
#print axioms IU16410.ModelTrace.Full.family
#print axioms IU16410.ModelTrace.Full.successor_wf
#print axioms IU16410.ModelTrace.Full.old_power_bound
#print axioms IU16410.ModelTrace.Full.upper
#print axioms IU16410.ModelTrace.of_trace

-- SpectrumFromModel
#print axioms IU16410.ModelTrace.originalReceiver
#print axioms IU16410.ModelTrace.Full.large_power
#print axioms IU16410.ModelTrace.Full.least
#print axioms IU16410.ModelTrace.printed_16412_from_model
#print axioms IU16410.ModelTrace.countable_obstruction
#print axioms IU16410.ModelTrace.provider_boundary
#print axioms IU16410.ModelTrace.prepared_boundary


-- Resolve the transitive import graph from Lean's imported module data.
run_cmd do
  let h := (← Lean.getEnv).header
  for n in h.moduleNames, d in h.moduleData do
    let deps := String.intercalate "," (d.imports.toList.map fun i => toString i.module)
    IO.println ("REACH " ++ toString n ++ "\t" ++ deps)
