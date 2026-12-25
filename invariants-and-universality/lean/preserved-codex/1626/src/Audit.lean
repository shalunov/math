import CycleTheorem
import Lean.Util.CollectAxioms

open Lean InvariantsUniversality.BorelCycles

#check @borel_multilinear_operations
#print Universal
#print Represents
#print axioms InvariantsUniversality.BorelCycles.borel_multilinear_operations

/- Scan only the new proof modules. Include auxiliary declarations,
rather than relying on a list of theorem names. -/
run_cmd do
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless m.toString.startsWith "Cycle" do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Missing declarations in {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == 22 do throwError "Unexpected module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
