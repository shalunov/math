import FiniteDiagram1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.dBasic
#print axioms IU1796.History.dBasic
#check IU1796.History.diagrams
#print axioms IU1796.History.diagrams
#check IU1796.History.Basic.enlarge
#print axioms IU1796.History.Basic.enlarge
#check IU1796.History.combined_support
#print axioms IU1796.History.combined_support
#check IU1796.History.realize_slots
#print axioms IU1796.History.realize_slots
#check IU1796.History.pullback
#print axioms IU1796.History.pullback
#check IU1796.History.pull_decode
#print axioms IU1796.History.pull_decode
#check IU1796.History.Basic.normalize
#print axioms IU1796.History.Basic.normalize
#check IU1796.History.normalize_family
#print axioms IU1796.History.normalize_family
#check IU1796.History.diagram_fip
#print axioms IU1796.History.diagram_fip

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`BasicDiagrams1796, `PullbackFormula1796, `FiniteDiagram1796]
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
