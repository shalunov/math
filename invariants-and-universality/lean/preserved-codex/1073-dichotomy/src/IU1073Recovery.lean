import IU1073Bank

/-! Two independent coordinates recover membership in the same ideal. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.MissingMass
  (join join_continuous join_split split_measurePreserving)

variable {Y : Type} {F : Y → Y → Prop} {f : Cantor → Y}

/-- The original tape has countable point fibers on C. A point fiber after
regrouping lies over a whole F-class of the original observation. -/
theorem regrouped_point_fibers_countable
    (cF : ∀ y, {z | F y z}.Countable)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
    (b : Cantor) {C : Set Cantor}
    (count : ∀ y, {w | w ∈ C ∧ f (physicalInterleaveTape b w) = y}.Countable)
    (side : Bool) (u : Cantor) (y : Y) :
    {w | w ∈ actualFixedSection side u ⁻¹' C ∧
      f (physicalInterleaveTape (physicalInterleaveTape b u) w) = y}.Countable := by
  let fib (v : Y) := {z | z ∈ C ∧ f (physicalInterleaveTape b z) = v}
  have hclass : (⋃ v ∈ {v | F y v}, fib v).Countable :=
    (cF y).biUnion fun v _ => count v
  apply (hclass.preimage (actualFixedSection_injective side u)).mono
  rintro w ⟨hw, rfl⟩
  exact mem_iUnion₂.mpr ⟨_, hom _ _ (actualFixedSection_same_degree side b u w), hw, rfl⟩

variable [MeasurableSpace Y] {ψ : ℕ → Y → Cantor}

/-- Recover the left and right bases in the ideal of the original value.
The fixed family makes each ideal-membership event Borel on the product. -/
theorem diagonal_ae_of_countable_slice
    (cF : ∀ y, {z | F y z}.Countable)
    (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y))
    (mψ : ∀ j, Measurable (ψ j))
    (inv : ∀ y z, F y z → Set.range (fun i => ψ i y) = Set.range (fun i => ψ i z))
    (recover : ∀ (a : Cantor) (G : Set Cantor), MeasurableSet G → fairHaar Gᶜ = 0 →
      (∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape a w) = u}.Countable) →
      ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape a w)) = a)
    (b : Cantor) (C : Set Cantor) (mC : MeasurableSet C) (hC : fairHaar Cᶜ = 0)
    (count : ∀ y, {w | w ∈ C ∧ f (physicalInterleaveTape b w) = y}.Countable) :
    ∀ᵐ z ∂fairHaar, physicalInterleaveTape b z ∈ diagonal ψ f := by
  have half (side : Bool) :
      ∀ᵐ u ∂fairHaar, ∀ᵐ w ∂fairHaar, physicalInterleaveTape b u ∈
        ideal ψ (f (physicalInterleaveTape b (actualFixedSection side u w))) := by
    filter_upwards [actualFixedSection_ae side (fun z => z ∈ C) hC] with u hu
    have hr := recover (physicalInterleaveTape b u)
      (actualFixedSection side u ⁻¹' C) (mC.preimage (actualFixedSection_measurable side u))
      hu (regrouped_point_fibers_countable cF hom b count side u)
    filter_upwards [hr] with w hw
    rw [← ideal_invariant inv (hom _ _ (actualFixedSection_same_degree side b u w))]
    exact mem_ideal hw
  let H (p : Cantor × Cantor) := f (physicalInterleaveTape b (join p))
  have mb : Measurable (physicalInterleaveTape b) := actualFixedSection_measurable false b
  have mH : Measurable H := mf.comp (mb.comp join_continuous.measurable)
  have ml : MeasurableSet {p : Cantor × Cantor |
      physicalInterleaveTape b p.1 ∈ ideal ψ (H p)} :=
    (ideal_borel mψ).preimage ((mb.comp measurable_fst).prodMk mH)
  have mr : MeasurableSet {p : Cantor × Cantor |
      physicalInterleaveTape b p.2 ∈ ideal ψ (H p)} :=
    (ideal_borel mψ).preimage ((mb.comp measurable_snd).prodMk mH)
  have left := (Measure.ae_prod_iff_ae_ae ml).mpr (half false)
  have right := (Measure.ae_prod_iff_ae_ae mr).mpr ((Measure.ae_ae_comm mr).mpr (half true))
  have both : ∀ᵐ p ∂fairHaar.prod fairHaar, physicalInterleaveTape b (join p) ∈ diagonal ψ f := by
    filter_upwards [left, right] with p hl hr
    exact ideal_down (physicalInterleaveTape_reassemble_left
      (physicalInterleaveTape_left_reduces _ _) (physicalInterleaveTape_right_reduces _ _))
      (ideal_join hl hr)
  exact (split_measurePreserving.quasiMeasurePreserving.ae both).mono fun z hz => by
    simpa only [join_split] using hz

end InvariantsUniversality.InvariantChoice.FiniteSlices
