import AuditA11
import Lean.Util.CollectAxioms

/-! Inspect the transitive axioms of every constant from src/,
including private declarations and generated equation lemmas. -/
open Lean

run_cmd do
  let env ← getEnv
  let order ← IO.FS.lines "order.txt"
  let mut count := 0
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if order.contains s!"src/{name}.lean" then
      modules := modules + 1
      for ci in data.constants do
        let ax ← Lean.collectAxioms ci.name
        unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
          throwError "unexpected axioms for {ci.name}: {ax}"
        IO.println s!"axioms {name} {ci.name} {ax}"
        count := count + 1
  unless modules == (order.filter (·.startsWith "src/")).size do
    throwError "missing source modules"
  IO.println s!"AXIOM_INVENTORY_OK srcModules={modules} constants={count}"
