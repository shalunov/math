import Lean
import IUChapterSixJoins

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let checks : List (Name × List Name) := [
    (`IU621.printed_qsum_6_2_1, [`IU621.qsum_reduction, `IU611.hcForward_6_1_1, `IU611.F.adPlusH]),
    (`IU621.qsum_for_rows_6_2_1, [`IU621.printed_qsum_6_2_1, `IU621.ZF.inputs]),
    (`IU622Bind.hcProvider_6_1_1, [`IU611.hcForward_6_1_1, `IU611.F.adPlusH]),
    (`IU622.printed_qomit_6_2_2, [`IU622Bind.printed_qomit_6_2_2_of_hcForward,
      `IU622Bind.hcProvider_6_1_1])]
  for (n, uses) in checks do
    let some (.thmInfo v) := env.find? n | throwError "missing theorem {n}"
    if v.type.hasSorry || v.value.hasSorry then throwError "placeholder in {n}"
    for c in uses do
      unless v.value.getUsedConstants.contains c do
        throwError "{n} does not directly use {c}"
      logInfo m!"USES {n} {c}"
    let fresh := n ++ `kernelCheckChapterSix
    if env.contains fresh then throwError "name already used {fresh}"
    match env.toKernelEnv.addDecl opts (.thmDecl { v with name := fresh }) with
    | .error _ => throwError "kernel rejected {n}"
    | .ok _ => logInfo m!"PASS {n}"
