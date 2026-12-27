import ScalarCopies1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.CutNorm.cut
#print axioms IU1796.History.CutNorm.cut
#check IU1796.History.CutNorm.sum
#print axioms IU1796.History.CutNorm.sum
#check IU1796.History.LimitGraph.read
#print axioms IU1796.History.LimitGraph.read
#check IU1796.History.LimitGraph.high
#print axioms IU1796.History.LimitGraph.high
#check IU1796.History.limit_norm
#print axioms IU1796.History.limit_norm
#check IU1796.History.delta_mem
#print axioms IU1796.History.delta_mem
#check IU1796.History.cut_distance
#print axioms IU1796.History.cut_distance
#check IU1796.History.NormDistance.pre
#print axioms IU1796.History.NormDistance.pre
#check IU1796.History.NormDistance.near
#print axioms IU1796.History.NormDistance.near
#check IU1796.History.cancel_block
#print axioms IU1796.History.cancel_block
#check IU1796.History.Times.cancel
#print axioms IU1796.History.Times.cancel
#check IU1796.History.small_factor
#print axioms IU1796.History.small_factor
#check IU1796.History.RealOp.zero_right
#print axioms IU1796.History.RealOp.zero_right
#check IU1796.History.CutNorm.change
#print axioms IU1796.History.CutNorm.change
#check IU1796.History.CutNorm.congr
#print axioms IU1796.History.CutNorm.congr
#check IU1796.History.quotient_length
#print axioms IU1796.History.quotient_length
#check IU1796.History.scalar_graph
#print axioms IU1796.History.scalar_graph
#check IU1796.History.PowerAlgebra.delta
#print axioms IU1796.History.PowerAlgebra.delta
#check IU1796.History.PointScalars.diff
#print axioms IU1796.History.PointScalars.diff
#check IU1796.History.scale_bound
#print axioms IU1796.History.scale_bound
#check IU1796.History.ScaleBound.congr
#print axioms IU1796.History.ScaleBound.congr
#check IU1796.History.push_action
#print axioms IU1796.History.push_action
#check IU1796.History.PushAction.bound
#print axioms IU1796.History.PushAction.bound
#check IU1796.History.almost_equal
#print axioms IU1796.History.almost_equal
#check IU1796.History.length_row
#print axioms IU1796.History.length_row
#check IU1796.History.injective_by_length
#print axioms IU1796.History.injective_by_length
#check IU1796.History.copy_through
#print axioms IU1796.History.copy_through

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`LengthTriangle1796, `NormDistance1796, `SmallScalar1796, `QuotientLength1796, `PointScalars1796, `QuotientScalars1796, `LengthRows1796, `ScalarCopies1796]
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
