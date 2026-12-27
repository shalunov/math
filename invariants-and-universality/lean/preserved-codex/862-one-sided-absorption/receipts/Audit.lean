import IU862Reduction

open Lean Elab Command
set_option pp.universes true
set_option maxHeartbeats 0
set_option maxRecDepth 18000
run_cmd do
  let env ← getEnv
  let names : Array Name := #[`IU862CountableJoin, `IU862CommuteWeave, `IU862CommuteLaw, `IU862CommuteSwap, `IU862LiftCutCore, `IU862BridgeBase, `IU862BridgeNat, `IU862LiftCut, `IU862LiftCutOpen, `IU862Rectangle, `IU862SwapCylinder, `IU862CommuteOuter, `IU862CommuteCross, `IU862ClopenTransfer, `IU862BitGraph, `IU862BitSets, `IU862BorelBridge, `IU862LawLift, `IU862NativeZF, `IU862GameAD, `IU862Prescribed, `IU862SectionBridge, `IU862RecursiveNative, `IU862PartialSD, `IU862PartialPair, `IU862RecursiveReverse, `IU862Represented, `IU862LawDefinition, `IU862Choice, `IU862CylinderClosure, `IU862LawCode, `IU862Power, `IU862PowerShift, `IU862Strict, `IU862CompactImage, `IU862Inner, `IU862Fair, `IU862Full, `IU862PointMass, `IU862ClosedBank, `IU862CompactBound, `IU862FairUnique, `IU862FairOrbit, `IU862Lebesgue, `IU862Escape, `IU862PushBank, `IU862Reduction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in names do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing declaration {n}"
      if ci.isUnsafe then throwError "unsafe declaration {n}"
      let axs ← liftCoreM (Lean.collectAxioms n)
      if axs.any (fun k => !allowed.contains k) then throwError "unexpected axiom {n}: {axs}"
      IO.println s!"AXIOMS\t{m}\t{n}\t{axs}"
  for m in env.header.moduleNames do
    IO.println s!"IMPORT\t{m}"

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut work := #[`IU862.Native.Bridge.one_sided_absorption_scope]
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "unknown dependency {n}"
    let some i := env.getModuleIdxFor? n | throwError "no origin {n}"
    let m := env.header.moduleNames[i.toNat]!
    if n.toString.contains "FullHistoryNaturalAD" || m.toString.startsWith "IU872" then
      throwError "unexpected dependency {n} from {m}"
    IO.println s!"CLOSURE\t{m}\t{n}"
    for d in c.getUsedConstantsAsSet do
      if !seen.contains d then work := work.push d
  IO.println s!"TOTAL\t{seen.size}"

#print IU862.Native.Bridge.PositiveImages
#print IU862.Native.Bridge.PredecessorEscape
#print IU862.Native.Bridge.ClosedEscape
#print IU862.Native.Arithmetic.RowRepresentsDegreeLaw
#print IU862.Native.Arithmetic.GenuineRepresentingRows
#print IU862.Native.Bridge.NativeFair
#print IU862.Native.TensorLaw
#print IU882.Strict
#check @IU862.Native.Bridge.native_zf
#print axioms IU862.Native.Bridge.native_zf
#check @IU862.Native.Bridge.native_internal_ad
#print axioms IU862.Native.Bridge.native_internal_ad
#check @IU862.Native.Bridge.native_turing_equivalence
#print axioms IU862.Native.Bridge.native_turing_equivalence
#check @IU862.Native.Bridge.translated_borel
#print axioms IU862.Native.Bridge.translated_borel
#check @IU862.Native.Bridge.native_law
#print axioms IU862.Native.Bridge.native_law
#check @IU862.Native.Bridge.prescribed_diagonal
#print axioms IU862.Native.Bridge.prescribed_diagonal
#check @IU862.Native.Bridge.uniform_sections_of_representation
#print axioms IU862.Native.Bridge.uniform_sections_of_representation
#check @IU862.Native.Bridge.represented_absorption_iff
#print axioms IU862.Native.Bridge.represented_absorption_iff
#check @IU862.Native.Bridge.represented_countable_absorption
#print axioms IU862.Native.Bridge.represented_countable_absorption
#check @IU862.Native.Bridge.probability_eq_of_cylinders
#print axioms IU862.Native.Bridge.probability_eq_of_cylinders
#check @IU862.Native.Bridge.lawCode_inj
#print axioms IU862.Native.Bridge.lawCode_inj
#check @IU862.Native.Bridge.choose_probabilities
#print axioms IU862.Native.Bridge.choose_probabilities
#check @IU862.Native.Bridge.swapped_mass
#print axioms IU862.Native.Bridge.swapped_mass
#check @IU862.Native.Bridge.represented_cross
#print axioms IU862.Native.Bridge.represented_cross
#check @IU862.Native.Bridge.represented_commutes
#print axioms IU862.Native.Bridge.represented_commutes
#check @IU862.Native.Bridge.countable_strict
#print axioms IU862.Native.Bridge.countable_strict
#check @IU862.Native.Bridge.image_roster
#print axioms IU862.Native.Bridge.image_roster
#check @IU862.Native.Bridge.descend_probability
#print axioms IU862.Native.Bridge.descend_probability
#check @IU862.Native.Bridge.native_fair_exists
#print axioms IU862.Native.Bridge.native_fair_exists
#check @IU862.Native.Bridge.native_fair_unique
#print axioms IU862.Native.Bridge.native_fair_unique
#check @IU862.Native.Bridge.fair_orbit_full
#print axioms IU862.Native.Bridge.fair_orbit_full
#check @IU862.Native.Bridge.closed_alternative
#print axioms IU862.Native.Bridge.closed_alternative
#check @IU862.Native.Bridge.translated_fair_ultra
#print axioms IU862.Native.Bridge.translated_fair_ultra
#check @IU862.Native.Bridge.translated_equivalences
#print axioms IU862.Native.Bridge.translated_equivalences
#check @IU862.Native.Bridge.pointfree_of_unrepresented
#print axioms IU862.Native.Bridge.pointfree_of_unrepresented
#check @IU862.Native.Bridge.full_of_closed_bank
#print axioms IU862.Native.Bridge.full_of_closed_bank
#check @IU862.Native.Bridge.represents_iff_positive_images
#print axioms IU862.Native.Bridge.represents_iff_positive_images
#check @IU862.Native.Bridge.strict_misses
#print axioms IU862.Native.Bridge.strict_misses
#check @IU862.Native.Bridge.closed_escape_iff
#print axioms IU862.Native.Bridge.closed_escape_iff
#check @IU862.Native.Bridge.no_escape_iff
#print axioms IU862.Native.Bridge.no_escape_iff
#check @IU862.Native.Bridge.ordered_absorption_iff
#print axioms IU862.Native.Bridge.ordered_absorption_iff
#check @IU862.Native.Bridge.absorption_reduction
#print axioms IU862.Native.Bridge.absorption_reduction
#check @IU862.Native.Bridge.one_sided_absorption_scope
#print axioms IU862.Native.Bridge.one_sided_absorption_scope

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u

set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

#check (@one_sided_absorption_scope.{u} : ∀ (M : Model.{u}), AD M →
    ∃ L, Ultra M (Deg M) L ∧ Martin M L ∧
      (∀ Y V, Ultra M Y V → (∀ x, ¬ M.mem (M.pair x x) V) →
        ∃ T, TensorLaw M (Deg M) Y L V T ∧ Strict M (ProdObj M (Deg M) Y) T (Deg M) L) ∧
      (∃ μ, NativeFair M μ ∧ (∀ ρ, NativeFair M ρ → ρ = μ) ∧
        Maps M (Deg M) (M.power (M.power (Deg M))) (shiftFamily M μ) ∧
        ∀ d, M.mem d (Deg M) → let W := read M (shiftFamily M μ) d
          (∀ a : Real M, degree a = d → W = shiftedLaw a μ) ∧
          Ultra M (Deg M) W ∧
          (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
          (∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν W) ∧
          ∀ T ν, TensorLaw M (Deg M) (Deg M) W L T → BorelProbability M ν →
            RowRepresentsDegreeLaw M ν W →
            Ultra M (Arrays M M.omega) (powerLaw M ν) ∧
            (Projects M (Deg M) L (Deg M) W ↔
              Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
              Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
            ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
              Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
              Projects M (Deg M) L (Arrays M M.omega) (powerLaw M ν))) ∧
      (¬ PredecessorEscape M L ↔
      (∀ W, Ultra M (Deg M) W →
        (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
        ∀ T, TensorLaw M (Deg M) (Deg M) W L T →
        (Strict M (Deg M) L (Deg M) W ↔
        Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
        Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T)) ∧
      (∀ F, WitnessBank M F → (∀ n : N M, ∃ U, Strict M (Deg M) L (Deg M) U ∧
          Pushes M (Deg M) L (Deg M) U (read M F n.v)) →
        ∃ W laws, GenuineRepresentingRows M laws W ∧
        (∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) ∧
        Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
        Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
        Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
        ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws')))

end IU862.Native.Bridge
end
