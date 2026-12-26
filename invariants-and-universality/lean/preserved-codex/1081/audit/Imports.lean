import IUAll1081
open Lean
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    IO.println n
  for n in [`IU1081.fixedZFC1081_closed,
            `IU1081.square_of_sentences,
            `IU1081.hartogs_of_sentences,
            `IU1081.chain_condition,
            `IU1081.decisions,
            `IU1081.blocks,
            `IU1081.antichain_bound,
            `IU1081.preserved,
            `IU1081.code_omission,
            `IU1081.omitted,
            `IU1081.finite_case,
            `IU1081.countable_tables,
            `IU1081.countable_readers,
            `IU1081.successful,
            `IU1081.Physical.parameters,
            `IU1081.Physical.internal,
            `IU1081.reduction_hits,
            `IU1081.extension_ops,
            `IU1081.collapse_ops,
            `IU1081.no_turing_reduction,
            `IU1081.new_rand_all,
            `IU1081.new_rand_all_countable,
            `IU1081.section_10_8_1,
            `IUActualGroundForcing.same_extension_reader,
            `IUActualGroundForcing.ground_atomic_mem,
            `IUActualGroundForcing.ground_table,
            `IU1071Corrected.printed_finite_readout_10_7_1,
            `IU1082.Conventional.bounded_ground,
            `IU1082.Conventional.extension_bounded,
            `IU1082.Conventional.collapse_of_sentences,
            `IU1082.Counted.RecursionGraph.eq,
            `IU1082.Counted.collapsed_enumerates,
            `IUActualGroundForcing.InternalForcing,
            `IUActualGroundForcing.extension,
            `IUActualGroundForcing.Generic,
            `IUActualGroundForcing.Membership.Formula.Realize,
            `IU1081.WeaklyUniversal,
            `IU1081.fixedZFC1081] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing provider for {n}"
    IO.println s!"{n}\t{env.header.moduleNames[idx.toNat]!}"
