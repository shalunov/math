import G53Main

/-! List the physical imports in a one-import client of the named endpoint. -/
run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    IO.println m
