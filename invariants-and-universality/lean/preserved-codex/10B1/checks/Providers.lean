import Lean.Environment
open Lean

def main (args : List String) : IO Unit := do
  let [order] := args | throw (IO.userError "order file required")
  let modules ← IO.FS.lines order
  let mut seen : Std.HashSet Name := {}
  for m in modules do
    if seen.contains m.toName then throw (IO.userError s!"duplicate {m}")
    let stem := m.replace "." "/"
    let parts ← readModuleDataParts #[System.FilePath.mk (stem ++ ".olean")]
    let some (d,_) := parts[0]? | throw (IO.userError m)
    let mut localImps := #[]
    for imp in d.imports do
      if seen.contains imp.module then
        localImps := localImps.push imp.module.toString
      else
        unless ["Init", "Std", "Lean", "Mathlib", "Batteries", "Qq", "Aesop"].contains
            (imp.module.getRoot.toString) do
          throw (IO.userError s!"unknown or late provider {imp.module} in {m}")
    seen := seen.insert m.toName
    IO.println s!"{m}\t{String.intercalate "," localImps.toList}"
