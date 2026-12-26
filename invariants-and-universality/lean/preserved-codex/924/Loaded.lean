import IU924

run_meta do
  for n in (← Lean.getEnv).header.moduleNames do
    IO.println s!"{n}"
