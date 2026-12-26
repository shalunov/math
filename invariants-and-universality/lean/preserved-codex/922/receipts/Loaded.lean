import UniformCover922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

run_meta do
  for n in (← Lean.getEnv).header.moduleNames do
    IO.println s!"{n}"
