import IUFixed1082

open Lean

run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    IO.println n
  for n in [`IU1082.RandomFragment.stage, `IU1082.CTM, `IU1082.CTM.random, `IU1082.Printed,
            `IU1082.section_10_8_2, `IU1082.source_reals, `IU1082.no_weak_reduction,
            `IU1082.omega_one_inequality, `IU1082.Conventional.fixedZFC1082,
            `IU1082.Conventional.ctm_of_modelsFixed, `IU1082.Conventional.new_rand_reals] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing provider for {n}"
    IO.println s!"{n}\t{env.header.moduleNames[idx.toNat]!}"
