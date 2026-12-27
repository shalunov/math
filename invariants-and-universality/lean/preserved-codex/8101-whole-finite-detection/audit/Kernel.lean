import Lean
import IU8101Printed

open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  unless env.header.trustLevel == 0 do throwError "Nonzero trust"
  let n := ``IU8101.FO.printed_finite_detection_8_10_1
  let some (.thmInfo v) := env.find? n | throwError "Missing joint theorem"
  if v.type.hasSorry || v.value.hasSorry then throwError "Incomplete term"
  let use := v.value.getUsedConstantsAsSet
  for k in [``IU8101.FO.Category.category_finite_detection,
            ``IU8101.FO.Probability.probability_finite_detection_8_10_1] do
    unless use.contains k do throwError "Missing original projection {k}"
    IO.println s!"DIRECT\t{k}"
  let entry := { v with name := n ++ `independent8101 }
  match env.toKernelEnv.addDecl (← getOptions) (.thmDecl entry) with
  | .error _ => throwError "Kernel rejected {n}"
  | .ok _ => IO.println s!"PASS\tIU8101Printed\t{n}\ttrust={env.header.trustLevel}"
