import Lean.Replay

/-! Private incremental checker. Reads only the listed new modules as
declaration targets. Their checked dependencies are already in the base. -/
open Lean

def targets : List Name := [`JR.Core,
    `JR.Paths,
    `JR.Rotate,
    `JR.Reach,
    `JR.Separator,
    `JR.Theorem]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := #[
    { module := `IUObservableAnalyticOrderStock : Import },
    { module := `Mathlib.Algebra.BigOperators.Fin : Import },
    { module := `Mathlib.Logic.Equiv.Fin.Rotate : Import },
    { module := `Mathlib.Logic.Relation : Import },
    { module := `Mathlib.Tactic.Linarith : Import }]
  Lean.withImportModules base {} fun env => do
    let mut k := env.toKernelEnv
    let mut checked := 0
    let mut thms := 0
    for m in targets do
      let parts ← readModuleDataParts #[← findOLean m]
      if h : parts.size = 0 then throw (IO.userError s!"missing {m}") else
      let (data,_) := parts[0]
      let mut localDecls : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if k.find? c.name |>.isSome then
          throw (IO.userError s!"duplicate declaration {c.name}")
        if let .axiomInfo _ := c then throw (IO.userError s!"unexpected axiom {c.name}")
        if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsafe or partial {c.name}")
        if c.isTheorem then thms := thms + 1
        localDecls := localDecls.insert c.name c
      k ← k.replay localDecls
      for c in data.constants do
        let some ci := k.find? c.name | throw (IO.userError s!"missing {c.name}")
        unless ci.type == c.type do throw (IO.userError s!"type mismatch {c.name}")
      IO.println s!"{m} {localDecls.size} declarations"
      checked := checked + localDecls.size
    for n in [`JR.bit_measurable,
        `JR.tight_cyclic,
        `JR.indicators_cyclic,
        `JR.single_cyclic,
        `JR.Route.to_path,
        `JR.bipartite_normal,
        `JR.Route.tuple,
        `JR.Route.forward,
        `JR.preorder_normal,
        `JR.rotate_two_bad,
        `JR.cyclic_excludes_route,
        `JR.cyclic_bipartite,
        `JR.cyclic_preorder,
        `JR.walk_iff,
        `JR.analytic_walk,
        `JR.analytic_reach,
        `JR.analytic_union_pair,
        `JR.analytic_edge,
        `JR.tight_of_cut,
        `JR.separate,
        `JR.bipartite_indicators,
        `JR.preorder_indicator,
        `JR.augmenting,
        `JR.augmenting_preorder,
        `JR.augmenting_borel,
        `JR.augmenting_preorder_borel,
        `JR.standard_augmenting,
        `JR.standard_preorder] do
      unless (k.find? n).any (·.isTheorem) do throw (IO.userError s!"missing {n}")
      IO.println s!"checked {n}"
    IO.println s!"{targets.length} modules, {checked} declarations including {thms} theorems"
    IO.println "Incremental kernel verification and type comparison succeeded."
