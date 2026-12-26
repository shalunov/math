import Lean.CoreM
import Lean.Replay

/-! Run with a flat directory of checked objects on LEAN_PATH.
Import the two retained roots once. All new declarations are added to
that fresh baseline through the stock kernel replayer. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let baseline ← importModules #[{module := `IU1083Client}, {module := `IUFixed1082}] {} 0
  let mut k := baseline.toKernelEnv
  let targets := [`IU1083.realization, `IU1083.conventional_model_dependence_10_8_3,
    `IU1083.fixed_model_dependence_10_8_3, `IU1083.fixedZFC1083_closed, `IU1083.package1083]
  for t in targets do
    if (k.find? t).isSome then throw <| IO.userError s!"target already present {t}"
  IO.println "Fresh baseline imported IU1083Client IUFixed1082 at trust 0 with no target"
  let mut total := 0
  let mut common := 0
  let mut auxiliaries := 0
  for m in args do
    unless m.startsWith "IU1083" do throw <| IO.userError m
    let path ← findOLean m.toName
    let data ← readModuleDataParts #[path]
    let some (part, _) := data[0]? | throw <| IO.userError m
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for name in part.constNames, ci in part.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"omitted from kernel replay {name}"
        auxiliaries := auxiliaries + 1
        continue
      if let some old := k.find? name then
        unless old == ci do throw <| IO.userError s!"incompatible declaration {name}"
        IO.println s!"identical shared declaration {name}"
        common := common + 1
        continue
      fresh := fresh.insert name ci
    k ← k.replay fresh
    for n in fresh.keys do
      unless (k.find? n).isSome do throw <| IO.userError s!"missing {n}"
    total := total + fresh.size
    IO.println s!"replayed {m} {fresh.size}"
  for t in targets do
    let some (.thmInfo _) := k.find? t | throw <| IO.userError s!"missing theorem {t}"
    IO.println s!"checked theorem {t}"
  IO.println s!"Checked {common} identical shared declarations."
  IO.println s!"Skipped {auxiliaries} compiler auxiliaries."
  IO.println s!"Kernel accepted {total} declarations in {args.length} delta modules."
