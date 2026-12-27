import ClarksonAssembly1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.Records.rows
#print axioms IU1796.History.Records.rows
#check IU1796.History.Records.parts
#print axioms IU1796.History.Records.parts
#check IU1796.History.Records.sections
#print axioms IU1796.History.Records.sections
#check IU1796.History.Records.ext
#print axioms IU1796.History.Records.ext
#check IU1796.History.Records.assemble
#print axioms IU1796.History.Records.assemble
#check IU1796.History.Records.unit
#print axioms IU1796.History.Records.unit
#check IU1796.History.Records.add
#print axioms IU1796.History.Records.add
#check IU1796.History.Records.neg
#print axioms IU1796.History.Records.neg
#check IU1796.History.norm_direct_sum
#print axioms IU1796.History.norm_direct_sum
#check IU1796.History.NormSpace.scale_unit
#print axioms IU1796.History.NormSpace.scale_unit
#check IU1796.History.scale_at
#print axioms IU1796.History.scale_at
#check IU1796.History.direct_action
#print axioms IU1796.History.direct_action
#check IU1796.History.Records.same_values
#print axioms IU1796.History.Records.same_values
#check IU1796.History.direct_laws
#print axioms IU1796.History.direct_laws
#check IU1796.History.Records.spike
#print axioms IU1796.History.Records.spike
#check IU1796.History.norm_axis
#print axioms IU1796.History.norm_axis
#check IU1796.History.axis_scale
#print axioms IU1796.History.axis_scale
#check IU1796.History.direct_copy
#print axioms IU1796.History.direct_copy
#check IU1796.History.Tables.first
#print axioms IU1796.History.Tables.first
#check IU1796.History.Tables.root_first
#print axioms IU1796.History.Tables.root_first
#check IU1796.History.Exponent.zero
#print axioms IU1796.History.Exponent.zero
#check IU1796.History.Tables.root_base
#print axioms IU1796.History.Tables.root_base
#check IU1796.History.Exponent.nonzero
#print axioms IU1796.History.Exponent.nonzero
#check IU1796.History.Exponent.monotone
#print axioms IU1796.History.Exponent.monotone
#check IU1796.History.power_at
#print axioms IU1796.History.power_at
#check IU1796.History.MomentRows.map
#print axioms IU1796.History.MomentRows.map
#check IU1796.History.coordinate_powers
#print axioms IU1796.History.coordinate_powers
#check IU1796.History.moment_zero
#print axioms IU1796.History.moment_zero
#check IU1796.History.moment_support
#print axioms IU1796.History.moment_support
#check IU1796.History.moment_law
#print axioms IU1796.History.moment_law
#check IU1796.History.moment_axis
#print axioms IU1796.History.moment_axis
#check IU1796.History.simultaneous
#print axioms IU1796.History.simultaneous
#check IU1796.History.internal_direct_stage
#print axioms IU1796.History.internal_direct_stage

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`FiniteNormSections1796, `NormRowOperations1796, `NormDirectSum1796, `NormDirectAction1796, `NormDirectLaws1796, `NormInclusions1796, `DirectRepresentation1796, `ZeroPower1796, `PowerSeparation1796, `CoordinatePowers1796, `MomentSupport1796, `MomentLaws1796, `ClarksonAssembly1796]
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
