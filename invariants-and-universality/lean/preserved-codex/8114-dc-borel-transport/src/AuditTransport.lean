import YuExactClient

open Lean Elab Command
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option maxHeartbeats 90000000
set_option maxRecDepth 6000

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let targets : Array Name := #[`YuChart, `YuReductions, `YuVisible, `YuMachineBound, `YuMachineSyntax, `YuRandomCode, `YuPull, `YuLeast, `YuLusin, `YuPrinciples, `YuChartsU, `YuSpecialize, `YuMassCode, `YuBank, `YuOverlap, `YuMerge, `YuRegular, `YuBorelField, `YuInner, `YuPositiveTrees, `YuGenerators, `YuWalk, `YuActions, `YuSwaps, `YuOrbitCode, `YuUniform, `YuFixedInstance, `YuWordPermutation, `YuGraphForms, `YuBorelBank, `YuExactClient]
  let entries := mods.mapIdx fun i n => toString n ++ "\t" ++ String.intercalate " "
    ((env.header.moduleData[i]!.imports.map (fun j => toString j.module)).toList)
  IO.FS.writeFile "raw/imports.tsv" (String.intercalate "\n" entries.toList ++ "\n")
  for n in [`IU823Sem,`IU8111DC,`IU8111Compact,`YuNativeScope,`LN8111Enumeration,`YuDCNative,`LN8111Witnesses] do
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
            `IU8111.block_gives_cover,`IU8111.cap_mono,`IU821FO.geom_sum,
      `IU8111DC.LN.lusin_novikov,`IU8111DC.payoff_codes,`IU8114.native_obstruction,
      `IU8114.Program.classes,`IU8114.Program.least_program,`IU8114.Exit.first_tail,
      `IU8114.closed_test,`IU8114.Oracle.random_iff,`IU8114.jump_names,`IU8114.Oracle.build] do
    unless seen.contains n do throwError "missing expected dependency {n}"
  IO.FS.writeFile "raw/trace.tsv" (String.intercalate "\n" trace.toList ++ "\n")
  logInfo m!"Traversed {trace.size} project names in types and values. No AD dependency."

#print IU8111.DC
#print IU823FO.Field
#print IU823FO.TLe
#print IU8111.Decided
#print IU8114.MartinLof
#print IU8114.FairNull
#print IU8114.Program.candidate
#print IU8114.Oracle.Register
#print IU8114.Transport.RealMap
#print IU8114.Transport.Full
#print IU8114.Transport.ConeLaw
#print IU8114.Transport.BTest
#print IU8114.Transport.Yu
#print IU8114.Transport.Positive
#print IU8114.Transport.Presentation
#print IU8114.Transport.Presentation.CBER
#print IU8114.Transport.Presentation.PositiveField
#print IU8114.Transport.Presentation.Selects
#print IU8114.Transport.Uniform
#print IU8114.Transport.Presentation.GraphSelector
#print IU8114.Transport.GraphUniform
#print IU8114.Transport.TreeField
#print IU8114.Transport.Generators
#print IU8114.Transport.FixedInstance
#print IU8114.Transport.available
#print IU8114.Transport.bank

#check IU8114.Transport.numerical_iff
#print axioms IU8114.Transport.numerical_iff
#check IU8114.Transport.countable_below
#print axioms IU8114.Transport.countable_below
#check IU8114.Transport.countable_class
#print axioms IU8114.Transport.countable_class
#check IU8114.Transport.output_agrees
#print axioms IU8114.Transport.output_agrees
#check IU8114.Transport.TapeMap.verified
#print axioms IU8114.Transport.TapeMap.verified
#check IU8114.Transport.TapeMap.relative
#print axioms IU8114.Transport.TapeMap.relative
#check IU8114.Transport.relative_codes
#print axioms IU8114.Transport.relative_codes
#check IU8114.Transport.degree_code
#print axioms IU8114.Transport.degree_code
#check IU8114.Transport.RealMap.graph
#print axioms IU8114.Transport.RealMap.graph
#check IU8114.Transport.RealMap.codebook
#print axioms IU8114.Transport.RealMap.codebook
#check IU8114.Transport.partial_program
#print axioms IU8114.Transport.partial_program
#check IU8114.Transport.candidate_map
#print axioms IU8114.Transport.candidate_map
#check IU8114.Transport.first_program_graph
#print axioms IU8114.Transport.first_program_graph
#check IU8114.Transport.enumerate
#print axioms IU8114.Transport.enumerate
#check IU8114.Transport.project
#print axioms IU8114.Transport.project
#check IU8114.Transport.saturation_code
#print axioms IU8114.Transport.saturation_code
#check IU8114.Transport.incidence
#print axioms IU8114.Transport.incidence
#check IU8114.Transport.positive_random
#print axioms IU8114.Transport.positive_random
#check IU8114.Transport.degree_instance
#print axioms IU8114.Transport.degree_instance
#check IU8114.Transport.random_instance
#print axioms IU8114.Transport.random_instance
#check IU8114.Transport.U_implies_Y
#print axioms IU8114.Transport.U_implies_Y
#check IU8114.Transport.represents_map
#print axioms IU8114.Transport.represents_map
#check IU8114.Transport.band_sum
#print axioms IU8114.Transport.band_sum
#check IU8114.Transport.gap_of_heavy
#print axioms IU8114.Transport.gap_of_heavy
#check IU8114.Transport.merge
#print axioms IU8114.Transport.merge
#check IU8114.Transport.collect
#print axioms IU8114.Transport.collect
#check IU8114.Transport.borel_regular
#print axioms IU8114.Transport.borel_regular
#check IU8114.Transport.inner_open
#print axioms IU8114.Transport.inner_open
#check IU8114.Transport.positive_trees
#print axioms IU8114.Transport.positive_trees
#check IU8114.Transport.TapeMap.leastTail
#print axioms IU8114.Transport.TapeMap.leastTail
#check IU8114.Transport.random_cone_law
#print axioms IU8114.Transport.random_cone_law
#check IU8114.Transport.Y_implies_B
#print axioms IU8114.Transport.Y_implies_B
#check IU8114.Transport.generators
#print axioms IU8114.Transport.generators
#check IU8114.Transport.all_swaps
#print axioms IU8114.Transport.all_swaps
#check IU8114.Transport.walk_exists
#print axioms IU8114.Transport.walk_exists
#check IU8114.Transport.act_map
#print axioms IU8114.Transport.act_map
#check IU8114.Transport.identity_row
#print axioms IU8114.Transport.identity_row
#check IU8114.Transport.reindex
#print axioms IU8114.Transport.reindex
#check IU8114.Transport.leastWord_code
#print axioms IU8114.Transport.leastWord_code
#check IU8114.Transport.leastWord_spec
#print axioms IU8114.Transport.leastWord_spec
#check IU8114.Transport.Presentation.CBER.orbit
#print axioms IU8114.Transport.Presentation.CBER.orbit
#check IU8114.Transport.toggle_pc
#print axioms IU8114.Transport.toggle_pc
#check IU8114.Transport.twice
#print axioms IU8114.Transport.twice
#check IU8114.Transport.row_permutation
#print axioms IU8114.Transport.row_permutation
#check IU8114.Transport.Y_implies_U
#print axioms IU8114.Transport.Y_implies_U
#check IU8114.Transport.random_uniform
#print axioms IU8114.Transport.random_uniform
#check IU8114.Transport.extend_graph
#print axioms IU8114.Transport.extend_graph
#check IU8114.Transport.realMap_iff_graph
#print axioms IU8114.Transport.realMap_iff_graph
#check IU8114.Transport.uniform_iff_graph
#print axioms IU8114.Transport.uniform_iff_graph
#check IU8114.Transport.bank_map
#print axioms IU8114.Transport.bank_map
#check IU8114.Transport.bank_spec
#print axioms IU8114.Transport.bank_spec
#check IU8114.Transport.digit_code
#print axioms IU8114.Transport.digit_code
#check IU8114.Transport.bank_admissible
#print axioms IU8114.Transport.bank_admissible
#check IU8114.Transport.bank_escapes
#print axioms IU8114.Transport.bank_escapes
#check IU8114.Transport.closed_cone
#print axioms IU8114.Transport.closed_cone
#check IU8114.Transport.positive_hit
#print axioms IU8114.Transport.positive_hit
#check IU8114.Transport.outer_one
#print axioms IU8114.Transport.outer_one
#check IU8114.Transport.delta_one
#print axioms IU8114.Transport.delta_one
#check IU8114.Transport.fixed_instance
#print axioms IU8114.Transport.fixed_instance
#check IU8114.Transport.borel_client
#print axioms IU8114.Transport.borel_client
#check IU8114.Transport.fixed_client
#print axioms IU8114.Transport.fixed_client
#check IU8114.Transport.winning_board_client
#print axioms IU8114.Transport.winning_board_client
#check IU8114.Transport.board_outcome
#print axioms IU8114.Transport.board_outcome
#check IU8114.Transport.B_alternatives
#print axioms IU8114.Transport.B_alternatives
