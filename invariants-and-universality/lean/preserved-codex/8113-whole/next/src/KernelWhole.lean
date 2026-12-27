import Lean
open Lean
set_option autoImplicit false
set_option relaxedAutoImplicit false

def targets : List Name := [
  `IU8113Moving,
  `IU8113Packed,
  `IU8113Positive,
  `IU8113Prefix,
  `IU8113Regular,
  `IU8113Tail,
  `IU8113Tests,
  `IU8113Density,
  `IU8113Pull,
  `IU8113Union,
  `IU8113Lookup,
  `IU8113Rate,
  `IU8113Pieces,
  `IU8113Whole]

def roots : List Name := [
  `IU8113.PositiveClosed,
  `IU8113.HitsAt,
  `IU8113.MovingHits,
  `IU8113.incidence_read,
  `IU8113.unit_content_iff,
  `IU8113.cut_iff_moving,
  `IU8113.graph_unit_cut,
  `IU8113.paid,
  `IU8113.paidD,
  `IU8113.paid_open,
  `IU8113.stamp,
  `IU8113.stampD,
  `IU8113.stamp_bit,
  `IU8113.stamp_injective,
  `IU8113.paid_bound,
  `IU8113.fair_to_prefix,
  `IU8113.prefix_union,
  `IU8113.positive_large,
  `IU8113.positive_not_fair,
  `IU8113.images_unit,
  `IU8113.images_to_moving,
  `IU8113.width,
  `IU8113.batchHit,
  `IU8113.place,
  `IU8113.widthD,
  `IU8113.batchHitD,
  `IU8113.places,
  `IU8113.tag,
  `IU8113.tagD,
  `IU8113.tag_lt,
  `IU8113.tag_inj,
  `IU8113.safe_payment,
  `IU8113.prefix_to_fair,
  `IU8113.fair_iff_prefix,
  `IU8113.large_positive,
  `IU8113.positive_iff,
  `IU8113.indicator,
  `IU8113.compact_positive,
  `IU8113.unit_iff_images,
  `IU8113.images_iff_moving,
  `IU8113.images_of_martin_1_2_3,
  `IU8113.shiftBy,
  `IU8113.shiftD,
  `IU8113.shiftBit,
  `IU8113.shift_degree,
  `IU8113.spliceAt,
  `IU8113.spliceD,
  `IU8113.spliceSpec,
  `IU8113.shift_agree,
  `IU8113.separated,
  `IU8113.SafePart,
  `IU8113.safeR,
  `IU8113.safeL,
  `IU8113.safeSize,
  `IU8113.decode_level,
  `IU8113.decode_slice,
  `IU8113.agree_of_eq,
  `IU8113.slice_level,
  `IU8113.tailPacking,
  `IU8113.positive_shift,
  `IU8113.degree_zero_one,
  `IU8113.SchnorrTest,
  `IU8113.SchnorrRandom,
  `IU8113.MovingSR,
  `IU8113.test_above,
  `IU8113.prefix_cap,
  `IU8113.test_for_null,
  `IU8113.schnorr_to_images,
  `IU8113.closed_extract,
  `IU8113.Outside,
  `IU8113.outsideD,
  `IU8113.empty_bound,
  `IU8113.trivial_outside,
  `IU8113.Tends,
  `IU8113.tendsD,
  `IU8113.le_stretch,
  `IU8113.stable_cost,
  `IU8113.Pull,
  `IU8113.pullD,
  `IU8113.Shield,
  `IU8113.shield_of_optimal,
  `IU8113.thinD,
  `IU8113.shieldD,
  `IU8113.Store,
  `IU8113.storeD,
  `IU8113.stores,
  `IU8113.Reject,
  `IU8113.rejects,
  `IU8113.PullTable,
  `IU8113.pull_table,
  `IU8113.Summable,
  `IU8113.Blend,
  `IU8113.Partial,
  `IU8113.blend_open,
  `IU8113.partials,
  `IU8113.blend_covers,
  `IU8113.partial_sub,
  `IU8113.partial_exact,
  `IU8113.blend_tail,
  `IU8113.blend_cap,
  `IU8113.blendApprox,
  `IU8113.Ticket,
  `IU8113.attempt,
  `IU8113.charge_eq,
  `IU8113.ticket_sound,
  `IU8113.ticket_exists,
  `IU8113.Lookup,
  `IU8113.lookup_in,
  `IU8113.lookup_eq,
  `IU8113.TestTicket,
  `IU8113.testTicketD,
  `IU8113.ticket_search,
  `IU8113.Snap,
  `IU8113.snap_in,
  `IU8113.snap_ce,
  `IU8113.aggregate,
  `IU8113.normalize,
  `IU8113.rounded_reaches,
  `IU8113.rounded_tail,
  `IU8113.Layers,
  `IU8113.layers_of_test,
  `IU8113.layerOf,
  `IU8113.gapBits,
  `IU8113.seekStage,
  `IU8113.firstStage,
  `IU8113.atStage,
  `IU8113.seek_pc,
  `IU8113.seek_reaches,
  `IU8113.timing,
  `IU8113.chunk,
  `IU8113.chunkPC,
  `IU8113.chunk_zero,
  `IU8113.chunk_succ,
  `IU8113.chunk_tail,
  `IU8113.legal_cap,
  `IU8113.chunks,
  `IU8113.half_positive,
  `IU8113.random_above,
  `IU8113.moving_to_schnorr,
  `IU8113.images_of_martin_8_11_3,
  `IU8113.images_of_martin_all_events,
  `IU8113.graph_content_dichotomy]

/-- Import only the three parents at trust zero. Replay exactly the
new module constants, verifying every source-named declaration. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let parents : Array Import := #[{module := `IU8113Images},
    {module := `IU8111Families}, {module := `J821Residual}]
  let (_, state) ← importModulesCore parents |>.run
  let env ← finalizeImport state parents {} 0 false false (isModule := true)
  IO.println s!"trust 0 parents {parents.map (·.module)}"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for m in targets do
    let path ← findOLean m
    let parts ← readModuleDataParts #[path]
    let some (md, _) := parts[0]? | throw (IO.userError s!"missing module {m}")
    IO.println s!"{m} imports {md.imports.map (·.module)} constants {md.constants.size}"
    unless md.constants.size == md.constNames.size do throw (IO.userError s!"invalid module {m}")
    for name in md.constNames, ci in md.constants do
      if ci.isUnsafe || ci.isAxiom then throw (IO.userError s!"unsafe or axiom {name}")
      if (env.find? name).isSome || cs.contains name then throw (IO.userError s!"duplicate {name}")
      cs := cs.insert name ci
  let result ← env.toKernelEnv.replay cs
  for n in roots do
    let some before := cs[n]? | throw (IO.userError s!"missing source {n}")
    let some after := result.find? n | throw (IO.userError s!"missing replay {n}")
    unless before == after do throw (IO.userError s!"changed kernel declaration {n}")
    IO.println s!"matched {n}"
  IO.println s!"replayed {cs.size} constants, compared {roots.length} roots (full ConstantInfo)"
  env.freeRegions
