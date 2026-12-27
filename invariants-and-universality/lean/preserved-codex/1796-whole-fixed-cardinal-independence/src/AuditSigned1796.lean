import RowOperations1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.AxisField.neg_graph
#print axioms IU1796.Lower.AxisField.neg_graph
#check IU1796.Lower.AxisField.abelian
#print axioms IU1796.Lower.AxisField.abelian
#check IU1796.Lower.AxisField.action
#print axioms IU1796.Lower.AxisField.action
#check IU1796.Lower.AxisField.laws
#print axioms IU1796.Lower.AxisField.laws
#check IU1796.Lower.AxisField.pos
#print axioms IU1796.Lower.AxisField.pos
#check IU1796.Lower.AxisField.mag_pos
#print axioms IU1796.Lower.AxisField.mag_pos
#check IU1796.Lower.AxisField.mag_parts
#print axioms IU1796.Lower.AxisField.mag_parts
#check IU1796.Lower.AxisField.mag_zero
#print axioms IU1796.Lower.AxisField.mag_zero
#check IU1796.Lower.AxisField.inv_rep
#print axioms IU1796.Lower.AxisField.inv_rep
#check IU1796.Lower.AxisField.mag_bound
#print axioms IU1796.Lower.AxisField.mag_bound
#check IU1796.Lower.AxisField.mag_add
#print axioms IU1796.Lower.AxisField.mag_add
#check IU1796.Lower.AxisField.mag_inv
#print axioms IU1796.Lower.AxisField.mag_inv
#check IU1796.Lower.AxisField.mag_polarity
#print axioms IU1796.Lower.AxisField.mag_polarity
#check IU1796.Lower.AxisField.mag_mul
#print axioms IU1796.Lower.AxisField.mag_mul
#check IU1796.Lower.AxisField.mag_square
#print axioms IU1796.Lower.AxisField.mag_square
#check IU1796.Lower.AxisField.parallelogram
#print axioms IU1796.Lower.AxisField.parallelogram
#check IU1796.Lower.AxisField.half
#print axioms IU1796.Lower.AxisField.half
#check IU1796.Lower.AxisField.bisection
#print axioms IU1796.Lower.AxisField.bisection
#check IU1796.Lower.ReadsLength.unique
#print axioms IU1796.Lower.ReadsLength.unique
#check IU1796.Lower.Captures.intro
#print axioms IU1796.Lower.Captures.intro
#check IU1796.Lower.Captures.raw
#print axioms IU1796.Lower.Captures.raw
#check IU1796.Lower.Captures.zero
#print axioms IU1796.Lower.Captures.zero
#check IU1796.Lower.captures_of_finite
#print axioms IU1796.Lower.captures_of_finite
#check IU1796.Lower.readings
#print axioms IU1796.Lower.readings
#check IU1796.Lower.row_set
#print axioms IU1796.Lower.row_set
#check IU1796.Lower.RowSet.read
#print axioms IU1796.Lower.RowSet.read
#check IU1796.Lower.RowSet.map
#print axioms IU1796.Lower.RowSet.map
#check IU1796.Lower.read_zero
#print axioms IU1796.Lower.read_zero
#check IU1796.Lower.read_inv
#print axioms IU1796.Lower.read_inv
#check IU1796.Lower.sum_capture
#print axioms IU1796.Lower.sum_capture
#check IU1796.Lower.sum_bound
#print axioms IU1796.Lower.sum_bound
#check IU1796.Lower.RowSet.pointwise
#print axioms IU1796.Lower.RowSet.pointwise
#check IU1796.Lower.scale_capture
#print axioms IU1796.Lower.scale_capture
#check IU1796.Lower.RowSet.stable
#print axioms IU1796.Lower.RowSet.stable

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`RealLineGroup1796, `AbsoluteCoordinates1796, `SignedSquares1796, `HalfCoordinates1796, `SignedRows1796, `InternalLength1796, `RowOperations1796]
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
