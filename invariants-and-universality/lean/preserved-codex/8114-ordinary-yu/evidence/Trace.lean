import IUYuBorelEquivalence
open Lean Elab Command
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let root := `InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence
  let mut seen : NameSet := {}
  let mut stack := #[root]
  let mut seenMods : NameSet := {}
  let mut count : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some k := env.getModuleIdxFor? n | continue
    let m := names[k.toNat]!
    let label := m.toString
    if ["Mathlib", "Init", "Lean.", "Std.", "Batteries", "Aesop", "Qq", "Plausible",
        "ProofWidgets","LeanSearchClient","ImportGraph"].any (fun s => label.startsWith s) then continue
    count := count + 1
    seenMods := seenMods.insert m
    let some c := env.checked.get.find? n | throwError "No declaration {n}"
    if n.toString.contains "NaturalAD" || n.toString.contains "sorryAx" ||
      n.toString.contains "FullHistory" then throwError "unexpected dependency {n}"
    for d in c.type.getUsedConstants do stack := stack.push d
    if let some v := c.value? (allowOpaque := true) then
      for d in v.getUsedConstants do stack := stack.push d
  for n in [`InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.records_exact,
      `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_first_layer,
      `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.real_jump_mass,
      `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_codes,
      `InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.positive_tail,
      `InvariantsUniversality.Chapter8.YuRawCone8114.fixed_cone,
      `InvariantsUniversality.Chapter8.YuRawCone8114.jumpTape_universal,
      `InvariantsUniversality.Chapter8.YuRawCone8114.B_implies_Y_of_numerics,
      `InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U_of_tree_inputs,
      `InvariantsUniversality.Chapter8.YuRawCone8114.orbitTape_cover,
      `InvariantsUniversality.Chapter8.YuRawCone8114.U_implies_Y,
      `InvariantsUniversality.InvariantChoice.RelativeRandomness.yu_Y_implies_B_exists,
      `InvariantsUniversality.InvariantChoice.YuFirstOracle.first_oracle_program,
      `GaleStewartGame.borel_determinacy,
      `LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections] do
    unless seen.contains n do throwError "unused {n}"
    logInfo m!"{root} reaches {n}"
  logInfo m!"Checked {count} reachable project declarations, no NaturalAD or FullHistory in this dependency traversal."
  logInfo m!"Used project modules {seenMods.toList}"
#print InvariantsUniversality.InvariantChoice.RelativeRandomness.MartinLofRelative
#print InvariantsUniversality.InvariantChoice.RelativeRandomness.oracleEnumeratedLevel
#print InvariantsUniversality.InvariantChoice.FiniteSlices.actualTapeDegreeSame
#print InvariantsUniversality.InvariantChoice.FiniteSlices.physicalTapeReducesTo
#print InvariantsUniversality.Chapter8.YuRawCone8114.treeBody
#print InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.B_implies_Y
#print InvariantsUniversality.Chapter8.YuRawCone8114.Y_implies_U
