import IU924
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let some idx := env.getModuleIdx? `IU924 | throwError "IU924 missing"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut count : Nat := 0
  let mut found := false
  for n in names do
    let some info := env.find? n | throwError "No info for {n}"
    if info.isUnsafe then continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do throwError "{n} depends on {a}"
    count := count + 1
    if n == `IU924.printed_degree_of_example_9_2_4 then found := true
    logInfo m!"{n} {axioms.toList}"
  unless found do throwError "Endpoint missing"
  logInfo m!"PASS IU924 ({count} safe declarations)"
