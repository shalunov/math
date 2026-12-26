import IU254DoubledSlot
import IU254StablePatch
import Mathlib.Topology.Baire.LocallyCompactRegular

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

universe v

/-- L1295–1304 on the given slot of the actual parameter product.
The hypothesis hsplit is precisely the nonmeager simultaneous
intersection assertion at the end of L1293, restricted to the current
base. Each doubled prefix gets its own next digit. -/
theorem marked_refinement {L : Type v} [Countable L] {Y ι κ : Type*}
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [Finite ι] [Finite κ]
    (s : SlotIndex L) {J : CellBase L → Set (Set Y)}
    (hJ : SigmaIdealField J) (hB : BorelPositivity.{v} J)
    {W : Set ((CellBase L × Y) × Witness)} {cols : Parameters L → ι → CellBase L}
    (hc : ∀ i, Continuous (fun d => cols d i))
    {S : κ → Finset ι} {U : κ → Set Y} {p : κ → ι → Word} (hU : ∀ j, IsOpen (U j))
    {A : Set (Parameters L)} (hA : IsOpen A)
    (hsplit : ∀ a : Ordinal.{0}, (Iio a).Countable →
      ¬ IsMeagre (A ∩ {d | ∀ j, patch W cols S U p a j d ∩
        patch W cols S U p a j (slotTranslate s d) ∉ J d.1}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : κ → Set Y) (f : κ → ι × Bool → ℕ) (C : Set (Parameters L)) (k : ℕ),
      (∀ j, IsOpen (T j) ∧ closure (T j) ⊆ U j ∧ ∀ y ∈ T j, ∀ z ∈ T j, dist y z < ε) ∧
      IsClopen C ∧ C.Nonempty ∧ C ⊆ A ∧ s.2.1 ≤ k ∧
      (∀ d ∈ C, slotShift s d.2 s.1 k = true) ∧
      (∀ d ∈ C, ∀ e ∈ C, d.1 s.1 k ≠ (slotTranslate s e).1 s.1 k) ∧
      ∀ a : Ordinal.{0}, (Iio a).Countable → ∀ᶠ d in residual (Parameters L),
        d ∈ C → d ∈ patchTest J Prod.fst W (doubleColumns s cols) (doubleRoster S)
          T (fun j i => child (p j i.1) (f j i)) a := by
  have hpos (a : Ordinal.{0}) (ha : (Iio a).Countable) :
      ¬ IsMeagre (A ∩ patchTest J Prod.fst W (doubleColumns s cols)
        (doubleRoster S) U (doublePrefixes p) a) := by
    rw [doubled_slot_test]
    exact hsplit a ha
  have hcols (i : ι × Bool) : Measurable (fun d => doubleColumns s cols d i) :=
    (continuous_doubleColumns s hc i).measurable
  obtain ⟨T,f,O,hT,ho,hne,hsub,hgen⟩ :=
    stable_patch_refinement hJ hB measurable_fst hcols hU hA hpos hε
  obtain ⟨C,hC,hCne,hCO,k,hk,hmark,hsep⟩ := mark_slot_and_separate s ho hne
  refine ⟨T,f,C,k,hT,hC,hCne,hCO.trans hsub,hk,hmark,hsep,?_⟩
  intro a ha
  exact (hgen a ha).mono fun _ hd h => hd (hCO h)

#print axioms marked_refinement

end InvariantsUniversality.LeastSupports.IdealField
