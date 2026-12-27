import IU863Reduction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true

universe u
#check (∀ M : IU823FO.Model.{u}, IU863.Printed M)
#print IU863.Printed
#print IU863.MovingObstruction
#print IU863.FiniteObstruction
#print IU863.Stable
#print IU863.AE
#print IU863.CoreAt
#check IU823FO.Machine.degree_order_iff
#check IU823FO.quotient
#check IU823FO.ad_formula
#check IU863.dmap_iff
#print axioms IU863.dmap_iff
#check IU863.from_quotient
#print axioms IU863.from_quotient
#check IU863.finite_iff
#print axioms IU863.finite_iff
#check IU863.ae_iff_coded
#print axioms IU863.ae_iff_coded
#check IU863.series_identity
#print axioms IU863.series_identity
#check IU863.geometric
#print axioms IU863.geometric
#check IU863.null_roster
#print axioms IU863.null_roster
#check IU863.row_unique
#print axioms IU863.row_unique
#check IU863.execution_unique
#print axioms IU863.execution_unique
#check IU863.roster_internal
#print axioms IU863.roster_internal
#check IU863.roster_hit
#print axioms IU863.roster_hit
#check IU863.lower_cone_null
#print axioms IU863.lower_cone_null
#check IU863.singleton_null
#print axioms IU863.singleton_null
#check IU863.ae_membership_formula
#print axioms IU863.ae_membership_formula
#check IU863.cone_avoids
#print axioms IU863.cone_avoids
#check IU863.pair_test_reduction
#print axioms IU863.pair_test_reduction
#check IU863.off_graph_exists
#print axioms IU863.off_graph_exists
#check IU863.off_graph_full
#print axioms IU863.off_graph_full
#check IU863.off_graph_failure
#print axioms IU863.off_graph_failure
#check IU863.restricted_exists
#print axioms IU863.restricted_exists
#check IU863.restricted_full
#print axioms IU863.restricted_full
#check IU863.restricted_uniform
#print axioms IU863.restricted_uniform
#check IU863.section_game
#print axioms IU863.section_game
#check IU863.decided
#print axioms IU863.decided
#check IU863.decision_value
#print axioms IU863.decision_value
#check IU863.pointwise
#print axioms IU863.pointwise
#check IU863.stable_of_readable
#print axioms IU863.stable_of_readable
#check IU863.trim_dmap
#print axioms IU863.trim_dmap
#check IU863.trim_finite
#print axioms IU863.trim_finite
#check IU863.trim_atomless
#print axioms IU863.trim_atomless
#check IU863.trim_failure
#print axioms IU863.trim_failure
#check IU863.selector_excludes_core
#print axioms IU863.selector_excludes_core
#check IU863.printed_iff
#print axioms IU863.printed_iff
#check IU863.printed_formula
#print axioms IU863.printed_formula
#check IU863.counterexample_reduction
#print axioms IU863.counterexample_reduction

open Lean in
run_cmd do
  let env ← getEnv
  let names : List (Name × Name) := [
    (`IU863.Printed,`IU863Sem),
    (`IU863.dmap_iff,`IU863Graphs),
    (`IU863.from_quotient,`IU863Graphs),
    (`IU863.finite_iff,`IU863Graphs),
    (`IU863.ae_iff_coded,`IU863Dyadic),
    (`IU863.series_identity,`IU863Dyadic),
    (`IU863.geometric,`IU863Dyadic),
    (`IU863.null_roster,`IU863Dyadic),
    (`IU863.row_unique,`IU863Programs),
    (`IU863.execution_unique,`IU863Programs),
    (`IU863.roster_internal,`IU863Programs),
    (`IU863.roster_hit,`IU863Programs),
    (`IU863.lower_cone_null,`IU863Programs),
    (`IU863.singleton_null,`IU863Programs),
    (`IU863.ae_membership_formula,`IU863Tests),
    (`IU863.cone_avoids,`IU863Tests),
    (`IU863.pair_test_reduction,`IU863Pairs),
    (`IU863.off_graph_exists,`IU863Pairs),
    (`IU863.off_graph_full,`IU863Pairs),
    (`IU863.off_graph_failure,`IU863Pairs),
    (`IU863.restricted_exists,`IU863Pairs),
    (`IU863.restricted_full,`IU863Pairs),
    (`IU863.restricted_uniform,`IU863Pairs),
    (`IU863.section_game,`IU863Games),
    (`IU863.decided,`IU863Games),
    (`IU863.decision_value,`IU863Games),
    (`IU863.pointwise,`IU863Games),
    (`IU863.stable_of_readable,`IU863Games),
    (`IU863.trim_dmap,`IU863Selection),
    (`IU863.trim_finite,`IU863Selection),
    (`IU863.trim_atomless,`IU863Selection),
    (`IU863.trim_failure,`IU863Selection),
    (`IU863.selector_excludes_core,`IU863Selection),
    (`IU863.printed_iff,`IU863Interpret),
    (`IU863.printed_formula,`IU863Interpret),
    (`IU863.counterexample_reduction,`IU863Reduction)]
  for (name, expected) in names do
    let some idx := env.getModuleIdxFor? name | throwError "missing declaration {name}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == expected do throwError "wrong owner for {name}"
    logInfo m!"{name} owned by {owner}"
  if env.contains `IU863.printed_inverse_fibers_8_6_3 then
    throwError "unexpected endpoint in partial build"
  logInfo "IU863.printed_inverse_fibers_8_6_3 absent (partial)"
