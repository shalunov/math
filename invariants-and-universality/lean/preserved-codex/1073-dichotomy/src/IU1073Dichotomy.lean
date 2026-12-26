import IU1073Transport
import IU1073Recovery
import IU1073Slice
import IU1073Stability
import IU1073Cone

/-! §10.7.3, the dichotomy for countable Borel equivalence relations (`new:dec:dichotomy`).
The sole upstream proof parameter is the fixed-family output of §10.7.2. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

theorem printed_dichotomy_10_7_3_of_payload
    (hPayload : Payload1072)
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable)
    (f : Cantor → Y) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) :
    (ThinOnCone f ∨ ContainsCone {x | StableAt F f x}) ∧
    ¬ (ThinOnCone f ∧ ContainsCone {x | StableAt F f x}) ∧
    (ContainsCone {x | StableAt F f x} →
      ∃ b, ∀ x, physicalTapeReducesTo b x →
        ∃ y : Y, ∀ᵐ s ∂fairHaar, F (f (physicalInterleaveTape x s)) y) := by
  refine ⟨?_, thin_stable_disjoint hF cF, ?_⟩
  · obtain ⟨ψ, mψ, inv, recover⟩ := payload_on_standard_borel hPayload F hF mF cF
    rcases borel_cone_dichotomy_1073 (diagonal ψ f)
        (diagonal_borel mψ mf) (diagonal_invariant inv hom) with ⟨a, ha⟩ | ⟨a, ha⟩
    · left
      refine ⟨a, fun y => (ideal_countable ψ y).mono ?_⟩
      rintro x ⟨hx, rfl⟩
      exact ha x hx
    right
    have confined (b : Cantor) (hb : physicalTapeReducesTo a b) :
        ∃ y, ∀ᵐ w ∂fairHaar, F (f (physicalInterleaveTape b w)) y := by
      rcases fixed_base_slice_dichotomy F hF mF cF f mf hom b with h | ⟨C, mC, hC, count⟩
      · exact h
      obtain ⟨z, hz⟩ := (diagonal_ae_of_countable_slice cF mf hom mψ inv
        (recover f mf hom) b C mC hC count).exists
      exact (ha _ (physicalTapeReducesTo_trans hb (physicalInterleaveTape_left_reduces b z)) hz).elim
    rcases borel_cone_dichotomy_1073 {x | StableAt F f x}
        (stableAt_borel mF mf) (stableAt_invariant hF hom) with h | ⟨c, hc⟩
    · exact h
    let b := physicalInterleaveTape a c
    obtain ⟨y, hy⟩ := confined b (physicalInterleaveTape_left_reduces a c)
    obtain ⟨r, hr⟩ := (stableAt_ae_of_confined hF hom b y hy).exists
    exact (hc _ (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces a c)
      (physicalInterleaveTape_left_reduces b r)) hr).elim
  · rintro ⟨b, hb⟩
    exact ⟨b, fun x hx => ⟨f x, hb x hx⟩⟩

#print axioms printed_dichotomy_10_7_3_of_payload

end InvariantsUniversality.InvariantChoice.FiniteSlices
