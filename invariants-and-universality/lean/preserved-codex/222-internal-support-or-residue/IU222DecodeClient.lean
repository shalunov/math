import IU222SignedReadout

open Lean IU16410 IU823FO IU821FO IU221FO IU222FO IU222FO.Decode IU223FO.Slice
set_option autoImplicit false
universe u

#check (IU222FO.fair_facts_of_ad : ∀ M : Model.{u}, AD M → FairFacts M)
#check (@IU223FO.Lists.capture_of_ad : ∀ {M : Model.{u}} {I},
  AD M → CountableIn M I → CaptureFor M I)
#check (IU223FO.Slice.finite_slices_or_obstruction : ∀ M : Model.{u}, AD M →
  FiniteSlices M ∨ Obstructed M)
#check (IU222FO.unordered_conditional : ∀ M : Model.{u}, FairFacts M →
  FiniteSlices M → (∀ I, CountableIn M I → CaptureFor M I) → Unordered M)
#check (IU222FO.Decode.support_or_residue : ∀ M : Model.{u}, AD M →
  (FiniteSlices M ∧ Unordered M ∧ Singleton M) ∨
    ∃ (x : Real M) (n : N M) (G : M.obj) (C E : Real M), Obstruction x n G C E ∧
      (∀ k, ∃ m, ∀ w, Level m w → Thin (Seen G E n w) k) ∧
      ∀ P, Region M P → ConullOn (Orbit x (Residue P G x E n)))
#check IU222FO.Decode.unbounded_gain
#check IU222FO.Decode.no_bounded_piece
#check IU222FO.Decode.coded_core
#check IU222FO.Decode.core_formula
#check IU222FO.Decode.mask_failure
#check IU222FO.Decode.orbit_edge
#check IU222FO.Decode.payload_edge
#check IU222FO.Decode.decoder_bank
#check IU222FO.Decode.query_program
#check IU222FO.Decode.dispatch_exact
#check IU222FO.Decode.two_root_tables
#print IU222FO.Decode.Eventual
#print IU222FO.Decode.Gain
#print IU222FO.Decode.Verified
#print IU222FO.Decode.Residue
#print axioms IU222FO.Decode.outer
#print axioms IU222FO.Decode.shrink_to_null
#print axioms IU222FO.Decode.uniform_diffusion
#print axioms IU222FO.Decode.unbounded_gain
#print axioms IU222FO.Decode.prefix_table
#print axioms IU222FO.Decode.readback_core
#print axioms IU222FO.Decode.certified
#print axioms IU222FO.Decode.dispatch_exact
#print axioms IU222FO.Decode.two_root_tables
#print axioms IU222FO.Decode.support_or_residue

run_cmd do
  let env ← getEnv
  for (n,m) in #[ (`IU222FO.Decode.support_or_residue,`IU222ObstructionCore),
      (`IU222FO.Decode.two_root_tables,`IU222SignedReadout),
      (`IU222FO.FiniteSlices,`IU222Conditional),
      (`IU222FO.unordered_conditional,`IU222Unordered),
      (`IU222FO.fair_facts_of_ad,`IU222ZeroOne),
      (`IU223FO.Lists.capture_of_ad,`S223Capture),
      (`IU223FO.Slice.finite_slices_or_obstruction,`S223Split),
      (`IU222FO.CertifiedRecoding.borel_decoder,`IU222CertifiedBorelIndex) ] do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "wrong origin for {n}"
    IO.println s!"ORIGIN {n} {m}"
  let mut count := 0
  for m in #[`IU222RegularCover,
      `IU222WordTests,
      `IU222DiffuseStripes,
      `IU222JointGain,
      `IU222StableCore,
      `IU222PrefixTable,
      `IU222MatchedCodes,
      `IU222EdgeTables,
      `IU222PredictionTags,
      `IU222Payload,
      `IU222FairOrbit,
      `IU222InvariantEvent,
      `IU222Dispatch,
      `IU222ObstructionCore,
      `IU222SignedReadout] do
    let some i := env.header.moduleNames.findIdx? (· == m) | throwError "module missing {m}"
    let cs := env.header.moduleData[i]!.constants
    for c in cs do
      let axs ← collectAxioms c.name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {c.name}"
      IO.println s!"AXIOMS {c.name} {axs}"
    count := count + cs.size
    IO.println s!"MODULE {m} {cs.size} declarations standard only"
  IO.println s!"TOTAL {count} declarations standard only"
