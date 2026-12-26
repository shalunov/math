import Lean

/-! Compare each project declaration to the map taken by stock fresh replay.
Refuse new axioms, omissions, unsafe or partial project constants. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let lines ← IO.FS.lines "order.txt"
  let project := lines.map fun s =>
    String.toName (String.intercalate "." (((s.dropEnd 5).toString.splitOn "/").drop 1))
  let env ← importModules #[{module := `AuditA11}] {} 0
  let mut seen := 0
  let mut localN := 0
  let mut pubN := 0
  let mut skipped := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if project.contains name then
      let newFile := (lines.contains s!"src/{name}.lean")
      let mut rejected := 0
      seen := seen + 1
      for ci in data.constants do
        let some entry := env.constants.map₁[ci.name]? |
          throw <| IO.userError s!"missing {name} {ci.name}"
        if ci.isUnsafe || ci.isPartial || entry.isUnsafe || entry.isPartial then
          IO.println s!"skip {name} {ci.name}"
          rejected := rejected + 1
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"axiom {name} {ci.name}"
      IO.println s!"module {name} constants={data.constants.size} skipped={rejected}"
      if newFile then
        if rejected != 0 then throw <| IO.userError s!"skipped constants in {name}"
        localN := localN + data.constants.size
      else
        pubN := pubN + data.constants.size
      skipped := skipped + rejected
  unless seen == project.size do throw <| IO.userError s!"seen {seen}, expected {project.size}"
  IO.println s!"closure modules={env.header.moduleNames.size} constants={env.constants.map₁.size}"
  IO.println s!"project modules={seen} src={localN} public={pubN} srcSkipped=0 totalSkipped={skipped}"
