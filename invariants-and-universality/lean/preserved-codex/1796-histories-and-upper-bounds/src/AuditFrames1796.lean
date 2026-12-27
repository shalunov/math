import ElementaryFrames1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.History.except_iff
#print axioms IU1796.History.except_iff
#check IU1796.History.fill_one
#print axioms IU1796.History.fill_one
#check IU1796.History.row_fill_iff
#print axioms IU1796.History.row_fill_iff
#check IU1796.History.fill_frame
#print axioms IU1796.History.fill_frame
#check IU1796.History.keep_frame
#print axioms IU1796.History.keep_frame
#check IU1796.History.frame_rules
#print axioms IU1796.History.frame_rules
#check IU1796.History.close_frames
#print axioms IU1796.History.close_frames
#check IU1796.History.column_iff
#print axioms IU1796.History.column_iff
#check IU1796.History.constant_graph
#print axioms IU1796.History.constant_graph
#check IU1796.History.make_column
#print axioms IU1796.History.make_column
#check IU1796.History.frame_model
#print axioms IU1796.History.frame_model
#check IU1796.History.FrameModel.truth_table
#print axioms IU1796.History.FrameModel.truth_table
#check IU1796.History.FrameModel.not_iff
#print axioms IU1796.History.FrameModel.not_iff
#check IU1796.History.FrameModel.and_iff
#print axioms IU1796.History.FrameModel.and_iff
#check IU1796.History.Calculus.exists_set
#print axioms IU1796.History.Calculus.exists_set
#check IU1796.History.FrameModel.exists_iff
#print axioms IU1796.History.FrameModel.exists_iff
#check IU1796.History.FrameModel.read_iff
#print axioms IU1796.History.FrameModel.read_iff
#check IU1796.History.FrameModel.pack
#print axioms IU1796.History.FrameModel.pack
#check IU1796.History.FrameModel.evaluate
#print axioms IU1796.History.FrameModel.evaluate
#check IU1796.History.truncate_tuple
#print axioms IU1796.History.truncate_tuple
#check IU1796.History.FrameModel.elementary
#print axioms IU1796.History.FrameModel.elementary
#check IU1796.History.small_interpretation
#print axioms IU1796.History.small_interpretation

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`FrameStep1796, `FrameHull1796, `NamedFrames1796, `FrameSemantics1796, `FrameParameters1796, `ElementaryFrames1796]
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
