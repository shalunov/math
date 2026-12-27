import IU1772CoverageProduct
import Lean.Elab.Command
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for h : i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]
    let md := env.header.moduleData[i]!
    IO.println s!"{n}\t{String.intercalate " " (md.imports.toList.map fun a => a.module.toString)}"
