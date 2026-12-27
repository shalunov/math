import YuEquivalence8114

open Lean Elab Command
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option maxHeartbeats 90000000
set_option maxRecDepth 6000

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let targets : Array Name := #[`YuEquivalence8114]
  let entries := mods.mapIdx fun i n => toString n ++ "\t" ++ String.intercalate " "
    ((env.header.moduleData[i]!.imports.map (fun j => toString j.module)).toList)
  IO.FS.writeFile "raw/imports.tsv" (String.intercalate "\n" entries.toList ++ "\n")
  for n in [`YuExactClient,`YuFixedInstance,`I8111Transfer,`IU823Sem,`IU8111DC,`IU8111Compact,`YuNativeScope,`LN8111Enumeration,`YuDCNative,`LN8111Witnesses] do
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
    unless actual.filter (· != `Init) == #[`I8111Transfer, `YuFixedInstance, `YuExactClient] do
      throwError "unexpected imports {actual}"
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
    if c matches .axiomInfo _ then throwError "project axiom {n}"
    trace := trace.push (toString m ++ "\t" ++ toString n)
    for d in c.type.getUsedConstants do stack := stack.push d
    if let some v := c.value? (allowOpaque := true) then
      for d in v.getUsedConstants do stack := stack.push d
  for n in [`IU8114.Transport.inv_t_yu,
            `IU8114.Transport.B_implies_Y,
            `IU8114.Transport.fixed_instance,
            `IU8114.Transport.fixed_client,
            `IU8114.Transport.Y_implies_B,
            `IU8114.Transport.Y_implies_U,
            `IU8114.Transport.U_implies_Y,
            `IU8111.DC,
            `IU823FO.Model,
            `IU823FO.TLe,
            `IU823FO.Computes,
            `IU8111.decide_borel_sections,
            `IU8111DC.board_family_in_relative_model,
            `IU8111DC.TreeGame.Challenge.coded_board_determined,
            `IU8111.board_decided,
            `IU8111.refute_escape,
            `IU8111.block_gives_cover,
            `IU8111DC.LN.lusin_novikov,
            `IU8111DC.payoff_codes,
            `IU8114.native_obstruction,
            `IU8114.Program.classes,
            `IU8114.Program.least_program,
            `IU8114.Program.after,
            `IU8114.Exit.first_tail,
            `IU8114.Oracle.random_iff,
            `IU8114.jump_names,
            `IU8114.Program.relative_layer,
            `IU8114.one_jump,
            `IU8114.universal_first,
            `IU8114.first_layer,
            `IU8114.Oracle.make_bank,
            `IU8114.Oracle.half,
            `IU8114.Oracle.avoided,
            `IU8114.Transport.positive_trees,
            `IU8114.Transport.Presentation.CBER.orbit,
            `IU8114.Transport.random_cone_law,
            `IU8114.Transport.random_instance,
            `IU8114.Transport.degree_instance] do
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
#print IU8114.Program.Invariant
#print IU8114.Transport.FamilyOf
#print IU8111.Cap
#print IU8111.BorelIncidence
#print IU8111.Sections
#print IU8114.Program.after
#print IU8114.Transport.Presentation.Related
#print IU8114.Transport.Presentation.Section
#check IU8114.universal_first
#check IU8114.Program.relative_layer
#check IU8114.Exit.first_tail
#check IU8111.decide_borel_sections
#print axioms IU8111.decide_borel_sections
#check IU8114.Transport.fixed_instance
#print axioms IU8114.Transport.fixed_instance
#check IU8114.Transport.fixed_client
#print axioms IU8114.Transport.fixed_client
#check IU8114.Transport.Y_implies_B
#print axioms IU8114.Transport.Y_implies_B
#check IU8114.Transport.Y_implies_U
#print axioms IU8114.Transport.Y_implies_U
#check IU8114.Transport.U_implies_Y
#print axioms IU8114.Transport.U_implies_Y
#check IU8114.Transport.uniform_iff_graph
#print axioms IU8114.Transport.uniform_iff_graph
#check IU8114.Transport.realMap_iff_graph
#print axioms IU8114.Transport.realMap_iff_graph

set_option pp.universes true
#print IU8114.Transport.B_implies_Y
#print axioms IU8114.Transport.B_implies_Y
#print IU8114.Transport.inv_t_yu
#print axioms IU8114.Transport.inv_t_yu
