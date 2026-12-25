import Lean.CoreM
import Lean.Replay

open Lean

private def namesFrom (path : System.FilePath) : IO (Array Name) := do
  return ((← IO.FS.lines path).filter (· != "")).map String.toName

/-- Load only the pinned Mathlib imports into the initial kernel. Replay all
project declarations, including private proofs, in a separate Lean process. -/
def main (args : List String) : IO Unit := do
  let [roots, order] := args | throw (IO.userError "expected roots and module order")
  initSearchPath (← findSysroot)
  let imports := (← namesFrom roots).map fun mod => ({ module := mod } : Import)
  let modules ← namesFrom order
  let env ← importModules imports {}
  let mut k := env.toKernelEnv
  for mod in modules do
    let file ← findOLean mod
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let part := level.adjustFileName file
      if ← part.pathExists then files := files.push part
    let pieces ← readModuleDataParts files
    let some (data, _) := pieces.back? | throw (IO.userError s!"no module data for {mod}")
    let mut table : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.isUnsafe || c.isPartial then continue
      if let .axiomInfo _ := c then throw (IO.userError s!"new axiom {c.name} in {mod}")
      table := table.insert c.name c
    k ← k.replay table
    IO.println s!"{mod}  {table.size}"
  IO.println s!"Kernel replay completed for {modules.size} modules."
