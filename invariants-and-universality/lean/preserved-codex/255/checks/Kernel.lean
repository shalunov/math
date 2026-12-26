import Lean
import Lean.Replay

open Lean

/-- The imported base stays intact. Only the listed new modules enter
the replay map. No axiom, unsafe or partial declaration is permitted. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU254IdealField}] {} 0
  let src ← importModules #[{module := `JumpAudit}] {} 0
  let wanted := (← IO.FS.lines "order.txt").map (fun s => (s.dropEnd 5).toString.toName)
  let mut n := 0
  let mut k := base.toKernelEnv
  for h : i in [:src.header.moduleNames.size] do
    let mod := src.header.moduleNames[i]
    if wanted.contains mod then
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for c in src.header.moduleData[i]!.constants do
        if c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"non-total {c.name}"
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"axiom {c.name}"
        if (k.find? c.name).isSome || cs.contains c.name then
          throw <| IO.userError s!"unexpected overlap {c.name}"
        cs := cs.insert c.name c
      k ← k.replay cs
      for (key,_) in cs.toList do
        if (k.find? key).isNone then throw <| IO.userError s!"missing {key}"
      for key in (cs.toList.map Prod.fst).mergeSort (fun x y => toString x ≤ toString y) do
        IO.println s!"checked {mod} {key}"
      IO.println s!"{mod} {cs.size} declarations OK"
      n := n + 1
  unless n == wanted.size && n == 14 do throw <| IO.userError s!"wrong module count {n}"
  IO.println s!"Lean.Kernel.Environment.replay OK for {n} modules"
  let terminal := "InvariantsUniversality.LeastSupports.IdealJumpPortable.printed_2_5_5".toName
  unless (k.find? terminal).isSome do throw <| IO.userError "missing terminal"
  IO.println s!"{terminal} replayed and present"
