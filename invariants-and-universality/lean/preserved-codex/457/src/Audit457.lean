import IUPrintedTwoJump457
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open InvariantsUniversality.HomogeneousHost
set_option pp.universes true in
#check @printed_first_two_jumps_binary_4_5_7
set_option pp.universes true in
#check @printed_first_two_jumps_countable_4_5_7
set_option pp.universes true in
#check @printed_first_two_jumps_simultaneous_4_5_7

open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `IUPrintedTwoJump457
    | throwError "The target module is missing"
  let data := env.header.moduleData[idx.toNat]!
  let mut count := 0
  for n in data.constNames, info in data.constants do
    if let .axiomInfo _ := info then throwError "New axiom {n}"
    let deps ← collectAxioms n
    for dep in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected axiom {dep} in {n}"
    if let .thmInfo _ := info then count := count + 1
    IO.println s!"{n}\t{deps.toList}"
  unless count ≥ 3 do throwError "Expected at least three theorems"
  IO.println s!"IUPrintedTwoJump457: {data.constNames.size} constants, {count} theorem constants, no new axioms"
