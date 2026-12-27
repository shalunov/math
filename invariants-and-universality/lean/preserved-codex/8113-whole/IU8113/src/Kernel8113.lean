import Lean
open Lean
set_option autoImplicit false
set_option relaxedAutoImplicit false

def roots : List Name := [
  `IU8113.Fair,
  `IU8113.fair_iff,
  `IU8113.Fair.mono,
  `IU8113.Fair.inter,
  `IU8113.Fair.point,
  `IU8113.blank_le,
  `IU8113.prefix_eq,
  `IU8113.CoinLaw,
  `IU8113.coin_law,
  `IU8113.coin_prefix,
  `IU8113.Above,
  `IU8113.above_iff,
  `IU8113.coneImage,
  `IU8113.image_spec,
  `IU8113.image_sub,
  `IU8113.on_cone,
  `IU8113.image_real,
  `IU8113.member_degree,
  `IU8113.union_iff,
  `IU8113.PushCoin,
  `IU8113.FullImages,
  `IU8113.decision,
  `IU8113.push_to_images,
  `IU8113.full_on_base,
  `IU8113.images_to_push,
  `IU8113.push_iff_images,
  `IU8113.PushLaw,
  `IU8113.push_eval,
  `IU8113.eq_iff_push,
  `IU8113.internal_laws,
  `IU8113.Pos,
  `IU8113.Meets,
  `IU8113.FixedHits,
  `IU8113.images_to_hits,
  `IU8113.hits_to_images,
  `IU8113.images_iff_hits,
  `IU8113.joined_bases,
  `IU8113.BankHits,
  `IU8113.hits_to_bank,
  `IU8113.bank_to_hits,
  `IU8113.push_iff_bank,
  `IU8113.OracleHits,
  `IU8113.bank_to_oracle,
  `IU8113.oracle_to_hits,
  `IU8113.push_iff_oracle,
  `IU8113.Avoids,
  `IU8113.closedSet,
  `IU8113.dAvoids,
  `IU8113.closed_spec,
  `IU8113.closed_graph,
  `IU8113.fixed_oracle_closed,
  `IU8113.images_of_martin_1_2]

/-- The target is a single non-module-mode file. Import only its prior
modules, replay all its constants and compare every explicitly named root. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let path ← findOLean `IU8113Images
  let parts ← readModuleDataParts #[path]
  let some (md, _) := parts[0]? | throw (IO.userError "No target olean")
  IO.println s!"Target {path}, imports {md.imports.map (·.module)}"
  let (_, state) ← importModulesCore md.imports |>.run
  let env ← finalizeImport state md.imports {} 0 false false (isModule := true)
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for name in md.constNames, ci in md.constants do
    if ci.isUnsafe || ci.isAxiom then throw (IO.userError s!"unsafe or axiom {name}")
    if (env.find? name).isSome then throw (IO.userError s!"already in imports: {name}")
    cs := cs.insert name ci
  let result ← env.toKernelEnv.replay cs
  for n in roots do
    let some before := cs[n]? | throw (IO.userError s!"missing source {n}")
    let some after := result.find? n | throw (IO.userError s!"missing replay {n}")
    unless before == after do throw (IO.userError s!"changed kernel declaration {n}")
    IO.println s!"matched {n}"
  IO.println s!"replayed {cs.size} constants, compared {roots.length} roots (full ConstantInfo)"
  env.freeRegions
