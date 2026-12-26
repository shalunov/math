import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Environment

open Lean

def endpoint : Name :=
  `InvariantsUniversality.InvariantChoice.FiniteSlices.printed_dichotomy_10_7_3_of_payload

/-- Reachability in declaration types and values, including mutual inductive families. -/
def dependencies (all : Std.HashMap Name ConstantInfo) (target : Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := #[target]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := all[n]? | throw <| IO.userError s!"Missing constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial constant {n}"
    seen := seen.insert n ci
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Axiom {n}"
    | .inductInfo v => todo := todo ++ v.all.toArray
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then todo := todo.push k
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := `IU1073Dichotomy}] {}
  let cs ← dependencies env.constants.map₁ endpoint
  IO.println s!"Visited {cs.size} declarations"
  let targets := [
    "Payload1072", "payload_on_standard_borel", "cantor_presentation_1073",
    "ideal_borel", "actualTapeReducesTo_countable", "compilesTape_measurable",
    "finite_flip_zero_one", "actualBorelResidualRoster_countable_fibres_from_native_core",
    "nativeTapeReblock_preserves_fair_fin_product", "native_finite_roster_atoms_or_countable_fibers",
    "actualFixedSection_same_degree", "regrouped_point_fibers_countable",
    "split_fair_independent", "diagonal_ae_of_countable_slice",
    "GaleStewartGame.borel_determinacy", "coneGameReply_native", "borel_cone_dichotomy_1073",
    "stableAt_borel", "stableAt_invariant", "stableAt_ae_of_confined",
    "thin_stable_disjoint", "fairHaar_atomless",
    "ActualConeGames", "FullHistoryNaturalAD", "actualConeGames_of_fullHistoryAD",
    "stability_dichotomy_of_singleton_slices", "printed_finite_slices_8_3_1_singleton"]
  let names := cs.toList.map fun (n, _) => n.toString
  for target in targets do
    let matchesForName := names.filter fun n => n == target || n.endsWith ("." ++ target)
    if matchesForName.isEmpty then IO.println s!"Absent   {target}"
    for n in matchesForName do IO.println s!"Reached  {n}"
