import IU1073Base

/-! Borel invariance, the independent second fair tape, and exclusivity. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)

variable {Y : Type} {F : Y → Y → Prop} {f : Cantor → Y}

/-- Measure the sections of the Borel failure event. -/
theorem stableAt_borel [MeasurableSpace Y]
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2}) (mf : Measurable f) :
    MeasurableSet {x | StableAt F f x} := by
  have m : MeasurableSet {p : Cantor × Cantor |
      F (f (physicalInterleaveTape p.1 p.2)) (f p.1)} :=
    mF.preimage ((mf.comp join_continuous.measurable).prodMk (mf.comp measurable_fst))
  simp only [StableAt, ae_iff]
  exact (measurable_measure_prodMk_left (ν := fairHaar) m.compl) (measurableSet_singleton 0)

theorem stableAt_invariant (hF : Equivalence F)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
    (x y : Cantor) (h : actualTapeDegreeSame x y) : StableAt F f x ↔ StableAt F f y := by
  have transport (u v : Cantor) (huv : actualTapeDegreeSame u v) (hu : StableAt F f u) :
      StableAt F f v := by
    filter_upwards [hu] with s hs
    have hjoin : actualTapeDegreeSame (physicalInterleaveTape v s) (physicalInterleaveTape u s) :=
      ⟨physicalInterleaveTape_least
        (physicalTapeReducesTo_trans huv.2 (physicalInterleaveTape_left_reduces u s))
        (physicalInterleaveTape_right_reduces u s),
       physicalInterleaveTape_least
        (physicalTapeReducesTo_trans huv.1 (physicalInterleaveTape_left_reduces v s))
        (physicalInterleaveTape_right_reduces v s)⟩
    exact hF.trans (hom _ _ hjoin) (hF.trans hs (hom u v huv))
  exact ⟨transport x y h, transport y x (actualTapeDegreeSame_equivalence.symm h)⟩

/-- For independent r,s, the two inputs r and r ⊕ s both give the class of y
almost surely. Regroup the latter using the homomorphism. -/
theorem stableAt_ae_of_confined (hF : Equivalence F)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
    (b : Cantor) (y : Y) (hy : ∀ᵐ r ∂fairHaar, F (f (physicalInterleaveTape b r)) y) :
    ∀ᵐ r ∂fairHaar, StableAt F f (physicalInterleaveTape b r) := by
  filter_upwards [hy, actualFixedSection_ae false _ hy] with r hr hrs
  filter_upwards [hrs] with s hs
  exact hF.trans (hom _ _ (physicalInterleaveTape_firstHalf_sameTuring b r s))
    (hF.trans hs (hF.symm hr))

/-- A common base puts every x ⊕ s inside the cone of countable point fibers.
Only countably many distinct s there can give values in the class of f x. -/
theorem thin_stable_disjoint (hF : Equivalence F) (cF : ∀ y, {z | F y z}.Countable) :
    ¬ (ThinOnCone f ∧ ContainsCone {x | StableAt F f x}) := by
  rintro ⟨⟨a, hcount⟩, ⟨b, hstable⟩⟩
  let x := physicalInterleaveTape a b
  have hx : StableAt F f x := hstable x (physicalInterleaveTape_right_reduces a b)
  let fiber (y : Y) := {t | physicalTapeReducesTo a t ∧ f t = y}
  have hc : (⋃ y ∈ {y | F (f x) y}, fiber y).Countable :=
    (cF (f x)).biUnion fun y _ => hcount y
  have hd : {s | F (f (physicalInterleaveTape x s)) (f x)}.Countable := by
    apply (hc.preimage (actualFixedSection_injective false x)).mono
    intro s hs
    exact mem_iUnion₂.mpr ⟨_, hF.symm hs, physicalTapeReducesTo_trans
      (physicalInterleaveTape_left_reduces a b) (physicalInterleaveTape_left_reduces x s), rfl⟩
  let : NullSingletonClass fairHaar := fairHaar_atomless
  have hn := measure_eq_zero_iff_ae_notMem.mp (hd.measure_zero fairHaar)
  obtain ⟨s, hs, hns⟩ := (Filter.Eventually.and hx hn).exists
  exact hns hs

end InvariantsUniversality.InvariantChoice.FiniteSlices
