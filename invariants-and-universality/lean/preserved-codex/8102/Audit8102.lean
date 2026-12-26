import Printed8102

#print axioms FD.select_blocks_8102
#print axioms FD.finite_ac_8102
#print axioms FD.raw_box_8102
#print axioms FD.singular_borel_8102
#print axioms FD.printed_abs_continuous_finite_marginals_8_10_2

#print FD.CBE
#print FD.MeasureTail
#print FD.qBorel
#print FD.qComplete
#print FD.qLaw
#print FD.qCompleteLaw
#print FD.HeadFormula
#print FD.BothHeadFormula
#check FD.positive_density
#check FD.singular_borel_8102
#print FD.printed_abs_continuous_finite_marginals_8_10_2

open Lean in
run_cmd do
  let env ← getEnv
  IO.println s!"trust {env.header.trustLevel}"
  for n in [``FD.select_blocks_8102, ``FD.finite_ac_8102, ``FD.raw_box_8102,
      ``FD.singular_borel_8102, ``FD.printed_abs_continuous_finite_marginals_8_10_2] do
    let some c := env.find? n | throwError "missing {n}"
    IO.println s!"direct {n} {c.getUsedConstantsAsSet.toList}"
  let mut names := ""
  for m in env.header.moduleNames do
    names := names ++ m.toString ++ "\n"
  IO.FS.writeFile "Modules.txt" names
