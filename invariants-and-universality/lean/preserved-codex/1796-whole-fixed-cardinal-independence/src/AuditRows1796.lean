import RealCompletion1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.row_norm
#print axioms IU1796.Lower.row_norm
#check IU1796.Lower.signed_laws
#print axioms IU1796.Lower.signed_laws
#check IU1796.Lower.row_real_norm
#print axioms IU1796.Lower.row_real_norm
#check IU1796.Lower.row_midpoint
#print axioms IU1796.Lower.row_midpoint
#check IU1796.Lower.internal_rows
#print axioms IU1796.Lower.internal_rows
#check IU1796.Lower.row_size
#print axioms IU1796.Lower.row_size
#check IU1796.Lower.AxisField.half_positive
#print axioms IU1796.Lower.AxisField.half_positive
#check IU1796.Lower.extension_completion
#print axioms IU1796.Lower.extension_completion
#check IU1796.Lower.InternalRows.complete
#print axioms IU1796.Lower.InternalRows.complete

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`RowNorm1796, `RowClarkson1796, `RowSize1796, `RealCompletion1796]
  let accept := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  unless env.header.trustLevel == 0 do throwError "Nonzero trust"
  logInfo m!"Trust level {env.header.trustLevel}"
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless targets.contains mod do continue
    if info.isUnsafe then throwError "Unsafe {decl}"
    let deps ← collectAxioms decl
    for ax in deps do
      unless accept.contains ax do throwError "Unexpected axiom {ax} for {decl}"
    logInfo m!"Checked {mod} {decl} {deps}"
    found := found.insert mod
    count := count + 1
  for mod in targets do
    unless found.contains mod do throwError "Missing {mod}"
  logInfo m!"Axiom audit passed on {count} new declarations across {targets.size} modules"
  for mod in env.header.moduleNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {mod} imports {deps}"
