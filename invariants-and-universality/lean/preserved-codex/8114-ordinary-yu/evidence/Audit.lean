import IUYuBorelEquivalence

open Lean Elab Command
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option maxHeartbeats 16000000 in
run_cmd do
  let e ← getEnv
  let mods := e.header.moduleNames
  unless (e.getModuleIdx? `IUPrintedGenericRelativeRandomness864).isNone do throwError "864 loaded"
  logInfo m!"Fresh import audit, {mods.size} loaded modules, original 864 absent"
  let links := mods.mapIdx fun i n => toString n ++ "\t" ++ String.intercalate " "
    ((e.header.moduleData[i]!.imports.map (fun j => toString j.module)).toList)
  IO.FS.writeFile "imports.tsv" (String.intercalate "\n" links.toList ++ "\n")
  for (n, expected) in [
      (`InvariantsUniversality.Chapter8.YuRawCone8114.B, `IUYuStatements),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y, `IUYuStatements),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.U, `IUYuStatements),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Law, `IUYuStatements),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.FirstLayerInput, `IUYuJumpDock),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.JumpMassInput, `IUYuJumpDock),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.B_implies_Y_of_numerics, `IUYuJumpDock),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.fixed_cone, `IUYuFixedGame),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.jumpTape, `IUYuHalting),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.jumpTape_universal, `IUYuHalting),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.PositiveTreeCodes, `IUYuOrbitFinish),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.PositiveTreeTail, `IUYuOrbitFinish),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U_of_tree_inputs, `IUYuOrbitFinish),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence, `IUYuBorelEquivalence),
      (`PFun, `IUPrintedFiniteSupport871),
      (`PFun.lift, `IUPrintedFiniteSupport871),
      (`Nat.rfind, `IUPrintedFiniteSupport871),
      (`Nat.RecursiveIn, `IUPrintedFiniteSupport871),
      (`Nat.RecursiveIn.rfind, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.physicalTapeOracle, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.physicalTapeReducesTo, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.physicalTapeReducesTo_trans, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.Chapter8.DegreeObstructions.tapeNat, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.Chapter8.DegreeObstructions.tapeOracle, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.Chapter8.DegreeObstructions.TotalRecursiveIn, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.Chapter8.DegreeObstructions.ActualTuringLe, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.Chapter8.DegreeObstructions.actualDegreeSetoid, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.Chapter8.DegreeObstructions.actualDegree, `IUPrintedFiniteSupport871),
      (`InvariantsUniversality.JPCube.Cantor, `JPCube),
      (`InvariantsUniversality.JPCube.fairHaar, `JPCube),
      (`InvariantsUniversality.Chapter8.RawBudgetGame.Tape, `PrintedRawComparisons842Aggregate),
      (`InvariantsUniversality.Chapter8.RawBudgetGame.Word, `PrintedRawComparisons842Aggregate),
      (`InvariantsUniversality.Chapter8.MissingMass.join, `PrintedRawMissingFairSplit841),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.Expr, `IU864RawRelativeOn871),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.exprAt, `IU864RawRelativeOn871),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.Evaluates, `IU864RawRelativeOn871),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.denote, `IU864RawRelativeOn871),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.recursiveIn_compile_exact, `IU864RawRelativeOn871),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.expressionBank, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.actualTapeDegreeSame, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.actualTapeDegreeSame_borel, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.FiniteSlices.actualTapeDegreeSame_countable, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.MartinLofRelative, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.oracleEnumeratedLevel, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.actualTestLevel, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.martinLofRelative_borel, `IU864RawRelativeOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.martinLofRelative_conull, `IU864RawRelativeOn871),
      (`InvariantsUniversality.Chapter8.ConeGame8111.board, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.Follows, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.x, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.z, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.ban, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.records, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.cap, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.ConeGame8111.determined, `ConeGame8111),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.A_f, `IUYuRelativeGameOn871),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.A_f_determined, `IUYuRelativeGameOn871),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.tape_test_law, `IUYuRelativeGameOn871),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.tape_evaluator_exact, `IUYuRelativeGameOn871),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.raw_determined, `IUYuRawConeGameAdapter8114),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.rawSuccess, `IUYuRawConeABI8114),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.expressionBank_borel, `IUYuBankBorel),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.exprTotal_borel, `IUYuBankBorel),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.exprOutput_spec, `IUYuBankBorel),
      (`InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.exprOutput_borel, `IUYuBankBorel),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.yu_Y_implies_B_exists, `IUYuYtoBOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.invariant_borel_fair_zero_one, `IUYuYtoBOn871),
      (`InvariantsUniversality.InvariantChoice.RelativeRandomness.tape_cones_meet, `IUYuYtoBOn871),
      (`InvariantsUniversality.InvariantChoice.YuFirstOracle.first_oracle_program, `IUYuFirstOracleOn871),
      (`LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections, `LNGraphs),
      (`GaleStewartGame.borel_determinacy, `LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy)] do
    let some j := e.getModuleIdxFor? n | throwError "missing {n}"
    let actual := mods[j.toNat]!
    unless actual == expected do throwError "{n} found in {actual}, expected {expected}"
    logInfo m!"{n} owner {actual}"
  let forbidden := ["PFun", "rfind", "RecursiveIn", "physicalTapeOracle", "physicalRecursiveIn_subst",
      "physicalTapeReducesTo", "physicalTapeReducesTo_trans", "ActualTotalRecursiveIn",
      "tapeNat", "TotalRecursiveIn", "tapeOracle", "actualTapeDegreeSame", "MartinLofRelative"]
  let mut total := 0
  for (target, required) in [
      (`IUYuBorelEquivalence, #[`IUYuUniformInner, `IUYuRunEnumerator]),
      (`IUYuCappedRecords, #[`IUYuMassQueries]),
      (`IUYuClopenNumbers, #[`IUYuRecordCheck]),
      (`IUYuEvaluationRecords, #[`IUYuFiniteArithmetic]),
      (`IUYuFailureRuns, #[`IUYuTailLaw]),
      (`IUYuFiberCodes, #[`IUYuOrbitFinish]),
      (`IUYuFiniteArithmetic, #[`IUYuJumpDock]),
      (`IUYuMassQueries, #[`IUYuStageNames]),
      (`IUYuRecordCheck, #[`IUYuEvaluationRecords]),
      (`IUYuRunEnumerator, #[`IUYuFailureRuns, `IUYuCappedRecords]),
      (`IUYuStageNames, #[`IUYuStageTiles]),
      (`IUYuStageTiles, #[`IUYuClopenNumbers]),
      (`IUYuTailLaw, #[`IUYuStageTiles, `IUYuOrbitFinish]),
      (`IUYuUniformInner, #[`IUYuFiberCodes])] do
    let some idx := e.getModuleIdx? target | throwError "missing {target}"
    let md := e.header.moduleData[idx.toNat]!
    let actual := md.imports.map (·.module)
    unless actual.filter (· != `Init) == required do throwError "{target} imported {actual}"
    logInfo m!"{target} actual imports {actual}"
    if md.constants.isEmpty then throwError "empty module {target}"
    for c in md.constants do
      if c matches .axiomInfo _ then throwError "new axiom {c.name}"
      let some owner := e.getModuleIdxFor? c.name | throwError "owner missing {c.name}"
      unless owner == idx do
        let some live := e.checked.get.find? c.name | throwError "name not loaded {c.name}"
        unless live.type == c.type && live.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throwError "nonidentical generated declaration {c.name}"
        logInfo m!"{target} also contains {c.name}, identical type and value loaded from {mods[owner.toNat]!}"
      if let some s := (c.name.toString.splitOn ".").getLast? then
        if forbidden.contains s then throwError "duplicate {c.name}"
      let axs ← collectAxioms c.name
      for a in axs do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{c.name} uses {a}"
      logInfo m!"{c.name} : {c.type}\n  axioms {axs}"
    total := total + md.constants.size
    logInfo m!"{target} checked {md.constants.size} declarations"
  logInfo m!"All {total} new declarations checked"
  for (decl,dep) in [
      (`InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_iff_Y),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence, `InvariantsUniversality.Chapter8.YuRawCone8114.Y_iff_U),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_iff_U, `InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_iff_U, `InvariantsUniversality.Chapter8.YuRawCone8114.U_implies_Y),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U, `InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U_of_tree_inputs),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_codes),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_iff_Y, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_iff_Y, `InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_B),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y, `InvariantsUniversality.Chapter8.YuRawCone8114.B_implies_Y_of_numerics),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_first_layer),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_jump_mass),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_first_layer, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.initial_test),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_first_layer, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_stage_names),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_jump_mass, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_jump_upper),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_jump_upper, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.upper_from_cells),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_jump_upper, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.stages_exact),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.upper_from_cells, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.jump_ex),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.upper_from_cells, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.mass_cut),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.jump_ex, `InvariantsUniversality.Chapter8.YuRawCone8114.jumpTape_universal),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_stage_names, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.stages_exact),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_stage_names, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.stage_names_of_index),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.stages_exact, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.records_exact),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.program_recursive),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.program_exact),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.run_rates),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.runs_of_miss),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_codes, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.all_approx),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_codes, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.Field.asTree),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.runs_mass, `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.after_read),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.B_implies_Y_of_numerics, `InvariantsUniversality.Chapter8.YuRawCone8114.fixed_cone),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.B_implies_Y_of_numerics, `InvariantsUniversality.Chapter8.YuRawCone8114.first_program_total),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.B_implies_Y_of_numerics, `InvariantsUniversality.Chapter8.YuRawCone8114.combine_names),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U_of_tree_inputs, `InvariantsUniversality.Chapter8.YuRawCone8114.orbitTape_cover),
      (`InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U_of_tree_inputs, `InvariantsUniversality.Chapter8.YuRawCone8114.firstTreeTail)] do
    let some c := e.checked.get.find? decl | throwError "missing {decl}"
    let some t := c.value? (allowOpaque := true) | throwError "no value {decl}"
    unless t.getUsedConstants.contains dep do throwError "{decl} missing dependency {dep}"
    logInfo m!"{decl} uses {dep}"
  logInfo "All owner, import, axiom and dependency checks passed"

#print InvariantsUniversality.Chapter8.YuRawCone8114.B
#print InvariantsUniversality.Chapter8.YuRawCone8114.Y
#print InvariantsUniversality.Chapter8.YuRawCone8114.U
#print InvariantsUniversality.Chapter8.YuRawCone8114.Law
#print InvariantsUniversality.Chapter8.YuRawCone8114.EffectiveOpen
#print InvariantsUniversality.Chapter8.YuRawCone8114.StageNames
#print InvariantsUniversality.Chapter8.YuRawCone8114.UpperName
#print InvariantsUniversality.Chapter8.YuRawCone8114.IsUniversalTest
#print InvariantsUniversality.Chapter8.YuRawCone8114.FirstLayerInput
#print InvariantsUniversality.Chapter8.YuRawCone8114.JumpMassInput
#print InvariantsUniversality.Chapter8.YuRawCone8114.PositiveTreeCodes
#print InvariantsUniversality.Chapter8.YuRawCone8114.PositiveTreeTail
#print InvariantsUniversality.Chapter8.YuRawCone8114.jumpTape
#print InvariantsUniversality.Chapter8.YuRawCone8114.strategyCode

set_option pp.universes true
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_stage_names
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_stage_names
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_effective_on_jump
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.oracle_effective_on_jump
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_first_layer
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_first_layer
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_jump_mass
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_jump_mass
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_codes
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_codes
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail
#check InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y
#check InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U
#check InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence
#print InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence
