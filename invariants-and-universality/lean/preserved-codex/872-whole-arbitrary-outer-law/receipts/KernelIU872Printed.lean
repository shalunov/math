import LeanChecker
open Lean
#eval show IO Unit from do
  let n := `IU872Printed
  IO.println s!"checking {n}"
  replayFromImports n
  IO.println s!"accepted {n}"
