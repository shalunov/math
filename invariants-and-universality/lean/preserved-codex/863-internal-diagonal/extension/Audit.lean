import IU863Borel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true

universe u
#check (∀ M : IU823FO.Model.{u}, IU863.Printed M)
#print IU863.Printed
#print IU863.AE
#print IU863.DMap
#print IU863.FiniteSet
#print IU863.Fiber
#print IU863.Push
#print IU863.Stable
#print IU863.Failure
#print IU863.Labels.Undecoded
#print IU863.Labels.Tagged
#print IU863.Labels.Match
#print IU863.Labels.CountableFibers
#print IU821FO.Borel
#check IU863.ae_iff_thin
#check IU863.stable_dyadic
#check IU863.prescribed_pair
#check IU863.noncomputation
#check IU863.inverse_fibers_nonempty
#check IU863.remaining_obstruction
#check IU863.Labels.uniform_arity
#check IU863.Labels.borel_lift
#check IU863.Labels.localize
#check IU863.Labels.cofinal_of_counterexample
#check IU863.Labels.undecoded_of_counterexample

#print axioms IU863.Kraft.fresh
#print axioms IU863.Kraft.coveredBefore
#print axioms IU863.Kraft.cell
#print axioms IU863.Kraft.freshD
#print axioms IU863.Kraft.beforeD
#print axioms IU863.Kraft.beforeR
#print axioms IU863.Kraft.beforeSize
#print axioms IU863.Kraft.fresh_at
#print axioms IU863.Kraft.fresh_exists
#print axioms IU863.Kraft.disjoint
#print axioms IU863.Kraft.cellR
#print axioms IU863.Kraft.cellL
#print axioms IU863.Kraft.cell_one
#print axioms IU863.Kraft.charge_cell
#print axioms IU863.Kraft.before_succ
#print axioms IU863.Kraft.width
#print axioms IU863.Kraft.width_in
#print axioms IU863.Kraft.rem_decr
#print axioms IU863.Kraft.width_budget
#print axioms IU863.Kraft.cost_double
#print axioms IU863.Kraft.budget
#print axioms IU863.Kraft.thin_ae
#print axioms IU863.Readout.Cert
#print axioms IU863.Readout.Index
#print axioms IU863.Readout.index_exists
#print axioms IU863.Readout.Access
#print axioms IU863.Readout.access_sound
#print axioms IU863.Readout.access_complete
#print axioms IU863.Readout.access_comp
#print axioms IU863.Readout.Signals
#print axioms IU863.Readout.signals_exists
#print axioms IU863.Readout.signalsD
#print axioms IU863.Readout.searchTest
#print axioms IU863.Readout.test_comp
#print axioms IU863.Readout.bit_cases
#print axioms IU863.Readout.hit_iff
#print axioms IU863.Readout.compute_piece
#print axioms IU863.answers
#print axioms IU863.answers_def
#print axioms IU863.answers_total
#print axioms IU863.stable_dyadic
#print axioms IU863.prescribed_pair
#print axioms IU863.noncomputation
#print axioms IU863.inverse_fibers_nonempty
#print axioms IU863.remaining_obstruction
#print axioms IU863.Kraft.Record
#print axioms IU863.Kraft.recordD
#print axioms IU863.Kraft.record_sub
#print axioms IU863.Kraft.record_bound
#print axioms IU863.Kraft.bank
#print axioms IU863.Kraft.bank_bound
#print axioms IU863.ae_iff_thin
#print axioms IU863.AE.both
#print axioms IU863.Labels.col
#print axioms IU863.Labels.colD
#print axioms IU863.Labels.col_bit
#print axioms IU863.Labels.col_le
#print axioms IU863.Labels.pack_entry
#print axioms IU863.Labels.Enumerate
#print axioms IU863.Labels.Arity
#print axioms IU863.Labels.enumD
#print axioms IU863.Labels.arityD
#print axioms IU863.Labels.first
#print axioms IU863.Labels.dedup
#print axioms IU863.Labels.arity_exists
#print axioms IU863.Labels.cone_or
#print axioms IU863.Labels.constant_index
#print axioms IU863.Labels.graph_read
#print axioms IU863.Labels.uniform_arity
#print axioms IU863.Labels.Good
#print axioms IU863.Labels.small_good
#print axioms IU863.Labels.conull_domain
#print axioms IU863.Labels.LiftPair
#print axioms IU863.Labels.lift_relation
#print axioms IU863.Labels.borel_lift
#print axioms IU863.Labels.list_inputs
#print axioms IU863.Labels.Tagged
#print axioms IU863.Labels.CountableFibers
#print axioms IU863.Labels.Match
#print axioms IU863.Labels.Undecoded
#print axioms IU863.Labels.localize
#print axioms IU863.Labels.cofinal_of_counterexample
#print axioms IU863.Labels.undecoded_of_counterexample

open Lean in
run_cmd do
  let env ← getEnv
  let names : List (Name × Name) := [
    (`IU863.Kraft.fresh,`IU863Kraft),
    (`IU863.Kraft.coveredBefore,`IU863Kraft),
    (`IU863.Kraft.cell,`IU863Kraft),
    (`IU863.Kraft.freshD,`IU863Kraft),
    (`IU863.Kraft.beforeD,`IU863Kraft),
    (`IU863.Kraft.beforeR,`IU863Kraft),
    (`IU863.Kraft.beforeSize,`IU863Kraft),
    (`IU863.Kraft.fresh_at,`IU863Kraft),
    (`IU863.Kraft.fresh_exists,`IU863Kraft),
    (`IU863.Kraft.disjoint,`IU863Kraft),
    (`IU863.Kraft.cellR,`IU863Kraft),
    (`IU863.Kraft.cellL,`IU863Kraft),
    (`IU863.Kraft.cell_one,`IU863Kraft),
    (`IU863.Kraft.charge_cell,`IU863Kraft),
    (`IU863.Kraft.before_succ,`IU863Kraft),
    (`IU863.Kraft.width,`IU863Kraft),
    (`IU863.Kraft.width_in,`IU863Kraft),
    (`IU863.Kraft.rem_decr,`IU863Kraft),
    (`IU863.Kraft.width_budget,`IU863Kraft),
    (`IU863.Kraft.cost_double,`IU863Kraft),
    (`IU863.Kraft.budget,`IU863Kraft),
    (`IU863.Kraft.thin_ae,`IU863Kraft),
    (`IU863.Readout.Cert,`IU863Readout),
    (`IU863.Readout.Index,`IU863Readout),
    (`IU863.Readout.index_exists,`IU863Readout),
    (`IU863.Readout.Access,`IU863Readout),
    (`IU863.Readout.access_sound,`IU863Readout),
    (`IU863.Readout.access_complete,`IU863Readout),
    (`IU863.Readout.access_comp,`IU863Readout),
    (`IU863.Readout.Signals,`IU863Readout),
    (`IU863.Readout.signals_exists,`IU863Readout),
    (`IU863.Readout.signalsD,`IU863Readout),
    (`IU863.Readout.searchTest,`IU863Readout),
    (`IU863.Readout.test_comp,`IU863Readout),
    (`IU863.Readout.bit_cases,`IU863Readout),
    (`IU863.Readout.hit_iff,`IU863Readout),
    (`IU863.Readout.compute_piece,`IU863Readout),
    (`IU863.answers,`IU863Diagonal),
    (`IU863.answers_def,`IU863Diagonal),
    (`IU863.answers_total,`IU863Diagonal),
    (`IU863.stable_dyadic,`IU863Diagonal),
    (`IU863.prescribed_pair,`IU863Diagonal),
    (`IU863.noncomputation,`IU863Diagonal),
    (`IU863.inverse_fibers_nonempty,`IU863Diagonal),
    (`IU863.remaining_obstruction,`IU863Diagonal),
    (`IU863.Kraft.Record,`IU863CoverTransfer),
    (`IU863.Kraft.recordD,`IU863CoverTransfer),
    (`IU863.Kraft.record_sub,`IU863CoverTransfer),
    (`IU863.Kraft.record_bound,`IU863CoverTransfer),
    (`IU863.Kraft.bank,`IU863CoverTransfer),
    (`IU863.Kraft.bank_bound,`IU863CoverTransfer),
    (`IU863.ae_iff_thin,`IU863CoverTransfer),
    (`IU863.AE.both,`IU863CoverTransfer),
    (`IU863.Labels.col,`IU863Labels),
    (`IU863.Labels.colD,`IU863Labels),
    (`IU863.Labels.col_bit,`IU863Labels),
    (`IU863.Labels.col_le,`IU863Labels),
    (`IU863.Labels.pack_entry,`IU863Labels),
    (`IU863.Labels.Enumerate,`IU863Labels),
    (`IU863.Labels.Arity,`IU863Labels),
    (`IU863.Labels.enumD,`IU863Labels),
    (`IU863.Labels.arityD,`IU863Labels),
    (`IU863.Labels.first,`IU863Labels),
    (`IU863.Labels.dedup,`IU863Labels),
    (`IU863.Labels.arity_exists,`IU863Labels),
    (`IU863.Labels.cone_or,`IU863Arity),
    (`IU863.Labels.constant_index,`IU863Arity),
    (`IU863.Labels.graph_read,`IU863Arity),
    (`IU863.Labels.uniform_arity,`IU863Arity),
    (`IU863.Labels.Good,`IU863Borel),
    (`IU863.Labels.small_good,`IU863Borel),
    (`IU863.Labels.conull_domain,`IU863Borel),
    (`IU863.Labels.LiftPair,`IU863Borel),
    (`IU863.Labels.lift_relation,`IU863Borel),
    (`IU863.Labels.borel_lift,`IU863Borel),
    (`IU863.Labels.list_inputs,`IU863Borel),
    (`IU863.Labels.Tagged,`IU863Borel),
    (`IU863.Labels.CountableFibers,`IU863Borel),
    (`IU863.Labels.Match,`IU863Borel),
    (`IU863.Labels.Undecoded,`IU863Borel),
    (`IU863.Labels.localize,`IU863Borel),
    (`IU863.Labels.cofinal_of_counterexample,`IU863Borel),
    (`IU863.Labels.undecoded_of_counterexample,`IU863Borel)]
  for (name, expected) in names do
    let some idx := env.getModuleIdxFor? name | throwError "missing declaration {name}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == expected do throwError "wrong owner for {name}"
    logInfo m!"{name} owned by {owner}"
  if env.contains `IU863.printed_inverse_fibers_8_6_3 then
    throwError "unexpected endpoint in partial build"
  logInfo "IU863.printed_inverse_fibers_8_6_3 absent (partial)"
