import IU1772Genuine
import Lean.Elab.Command
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    IO.println n.toString
