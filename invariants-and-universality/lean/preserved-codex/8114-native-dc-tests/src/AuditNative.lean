import YuDCNative

open Lean Elab Command
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option maxHeartbeats 90000000
set_option maxRecDepth 6000

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let targets : Array Name := #[`YuDCChoices, `YuWeights, `YuCount, `YuRules, `YuVerify, `YuCertificates, `YuCompiler, `YuOracle, `YuCapped, `YuFirstLayer, `YuCuts, `YuCylinder, `YuTreeGain, `YuRates, `YuRecurrence, `YuNative, `YuJump, `YuFixedNull, `YuConull, `YuTail, `YuRelation, `YuProgram, `YuFamily, `YuFixedBoard, `YuSaturation, `YuNativeScope, `YuUniversal, `YuDCNative]
  let entries := mods.mapIdx fun i n => toString n ++ "\t" ++ String.intercalate " "
    ((env.header.moduleData[i]!.imports.map (fun j => toString j.module)).toList)
  IO.FS.writeFile "raw/imports.tsv" (String.intercalate "\n" entries.toList ++ "\n")
  for n in [`IU823Sem,`IU8111DC,`IU8111Compact] do
    unless (env.getModuleIdx? n).isSome do throwError "missing {n}"
  for n in mods do
    if n.toString.startsWith "Mathlib" || n.toString.startsWith "IUYu" ||
      n.toString.startsWith "IU8113" then throwError "unexpected import {n}"
  let mut total := 0
  let mut stack : Array Name := #[]
  for target in targets do
    let some idx := env.getModuleIdx? target | throwError "missing {target}"
    let md := env.header.moduleData[idx.toNat]!
    let actual := md.imports.map (·.module)
    logInfo m!"{target} actual imports {actual}"
    if md.constants.isEmpty then throwError "empty module {target}"
    for c in md.constants do
      if c matches .axiomInfo _ then throwError "new axiom {c.name}"
      let some owner := env.getModuleIdxFor? c.name | throwError "owner missing {c.name}"
      unless owner == idx do
        let some live := env.checked.get.find? c.name | throwError "name not loaded {c.name}"
        unless live.type == c.type && live.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throwError "nonidentical generated declaration {c.name}"
        logInfo m!"{target} identical generated declaration {c.name} from {mods[owner.toNat]!}"
      let axs ← collectAxioms c.name
      for a in axs do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{c.name} uses {a}"
      stack := stack.push c.name
      logInfo m!"{c.name} : {c.type}\n  axioms {axs}"
    total := total + md.constants.size
    logInfo m!"{target} checked {md.constants.size} declarations"
  logInfo m!"All {total} declarations in {targets.size} proof modules checked"
  let mut seen : NameSet := {}
  let mut trace : Array String := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some k := env.getModuleIdxFor? n | continue
    let m := mods[k.toNat]!
    if ["Init","Lean","Std"].any (fun s => m.toString.startsWith s) then continue
    if [`IU823FO.AD,`IU8111.decide_ad,`IU8111.cone_content_ad,`IU8111.ad_choice,
        `IU821FO.determine,`IU821FO.real_choice,`IU821FO.choice_sequence,`sorryAx].contains n then
      throwError "unexpected proof dependency {n}"
    let some c := env.checked.get.find? n | throwError "no declaration {n}"
    trace := trace.push (toString m ++ "\t" ++ toString n)
    for d in c.type.getUsedConstants do stack := stack.push d
    if let some v := c.value? (allowOpaque := true) then
      for d in v.getUsedConstants do stack := stack.push d
  for n in [`IU8111.DC,`IU823FO.Model,`IU823FO.TLe,`IU823FO.Computes,`IU8111.refute_escape,
            `IU8111.block_gives_cover,`IU8111.cap_mono,`IU821FO.geom_sum] do
    unless seen.contains n do throwError "missing expected dependency {n}"
  IO.FS.writeFile "raw/trace.tsv" (String.intercalate "\n" trace.toList ++ "\n")
  logInfo m!"Traversed {trace.size} project names in types and values. No AD dependency."

#print IU8111.DC
#print IU823FO.Field
#print IU823FO.TLe
#print IU823FO.Computes
#print IU8111.Cap
#print IU8111.CE
#print IU8111.Digit
#print IU8111.Admissible
#print IU8111.Decided
#print IU8114.Enumerates
#print IU8114.MartinLof
#print IU8114.Budget
#print IU8114.FairNull
#print IU8114.Finite.Implements
#print IU8114.Finite.Verified
#print IU8114.Oracle.Test
#print IU8114.Oracle.Register
#print IU8114.Oracle.Bank
#print IU8114.Exit.trials
#print IU8114.Exit.treeOpen
#print IU8114.Exit.selected
#print IU8114.Program.candidate

#check IU8114.finite_choice_chain
#print axioms IU8114.finite_choice_chain
#check IU8114.prefix_free
#print axioms IU8114.prefix_free
#check IU8114.words_exact
#print axioms IU8114.words_exact
#check IU8114.weight_exact
#print axioms IU8114.weight_exact
#check IU8114.fair_approximation
#print axioms IU8114.fair_approximation
#check IU8114.choose_approximations
#print axioms IU8114.choose_approximations
#check IU8114.Finite.compile
#print axioms IU8114.Finite.compile
#check IU8114.Finite.verifiedPC
#print axioms IU8114.Finite.verifiedPC
#check IU8114.Oracle.oracle_read
#print axioms IU8114.Oracle.oracle_read
#check IU8114.Oracle.run_table
#print axioms IU8114.Oracle.run_table
#check IU8114.Oracle.outputPC
#print axioms IU8114.Oracle.outputPC
#check IU8114.Oracle.compile_test
#print axioms IU8114.Oracle.compile_test
#check IU8114.Oracle.random_iff
#print axioms IU8114.Oracle.random_iff
#check IU8114.Oracle.universal_test
#print axioms IU8114.Oracle.universal_test
#check IU8114.Exit.block_budget
#print axioms IU8114.Exit.block_budget
#check IU8114.Exit.concatenation_test
#print axioms IU8114.Exit.concatenation_test
#check IU8114.Exit.positive_closed_recurrence
#print axioms IU8114.Exit.positive_closed_recurrence
#check IU8114.Exit.tree_recurrence
#print axioms IU8114.Exit.tree_recurrence
#check IU8114.Exit.first_tail
#print axioms IU8114.Exit.first_tail
#check IU8114.Exit.selected_graph
#print axioms IU8114.Exit.selected_graph
#check IU8114.jump_field
#print axioms IU8114.jump_field
#check IU8114.jump_mono
#print axioms IU8114.jump_mono
#check IU8114.one_jump
#print axioms IU8114.one_jump
#check IU8114.fixed_null
#print axioms IU8114.fixed_null
#check IU8114.random_pairs
#print axioms IU8114.random_pairs
#check IU8114.Program.enumerates_degree
#print axioms IU8114.Program.enumerates_degree
#check IU8114.Program.least_program
#print axioms IU8114.Program.least_program
#check IU8114.Program.escape_output
#print axioms IU8114.Program.escape_output
#check IU8114.saturation_full
#print axioms IU8114.saturation_full
#check IU8114.closed_test
#print axioms IU8114.closed_test
#check IU8114.native_obstruction
#print axioms IU8114.native_obstruction
#check IU8114.relative_universal_recurrence
#print axioms IU8114.relative_universal_recurrence
