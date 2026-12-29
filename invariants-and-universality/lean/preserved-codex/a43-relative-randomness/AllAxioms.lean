import PrintedCheck
import InternalCheck
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`RR).isPrefixOf m || [`InternalCheck, `PrintedCheck, `LawProgramBridge,
        `BumpNames, `ProofInterface, `GridBridge].contains m then
      modules := modules + 1
      for c in data.constants do
        if c.isTheorem then
          let a ← collectAxioms c.name
          unless a.all (fun n => [`propext, `Classical.choice, `Quot.sound].contains n) do
            throwError "Unexpected axioms for {c.name}: {a}"
          IO.println s!"{m}\t{c.name}\t{String.intercalate "," ((a.toList.mergeSort Name.lt).map toString)}"
          total := total + 1
  if modules != 456 then throwError "Missing modules, received {modules}"
  IO.println s!"{total} theorem constants in {modules} local modules"
