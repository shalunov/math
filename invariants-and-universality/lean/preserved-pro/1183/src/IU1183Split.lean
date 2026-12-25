module
public import MeasureGeometry
import all MeasureGeometry
import all Solution
@[expose] public section

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators symmDiff Topology
set_option maxHeartbeats 800000

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ : Measure X} {p : S → X} {a b : Measure S}

/-- Every pair of deterministic laws splits into identical and singular base cuts. -/
theorem trace_split [IsFiniteMeasure a] [IsFiniteMeasure b] (hp : Measurable p)
    (ha : a.map p = μ) (hb : b.map p = μ)
    (hta : EventTrace p a) (htb : EventTrace p b) :
    ∃ E : Set X, MeasurableSet E ∧
      (a.restrict (p ⁻¹' E)).MutuallySingular (b.restrict (p ⁻¹' E)) ∧
      a.restrict (p ⁻¹' Eᶜ) = b.restrict (p ⁻¹' Eᶜ) := by
  let G (_ : Unit) := b
  obtain ⟨C,hC,h⟩ := hta _ (bandCarrier_measurable G a)
  refine ⟨Cᶜ,hC.compl,?_,?_⟩
  · have he : finiteBandRest G a = a.restrict (p ⁻¹' Cᶜ) := by
      rw [preimage_compl]
      exact Measure.restrict_congr_set (h.mono (fun _ ht => propext (not_congr (Iff.of_eq ht))))
    rw [← he]
    exact (finiteBandRest_singular G a ()).mono le_rfl Measure.restrict_le_self
  · rw [compl_compl]
    refine eq_of_eventTrace_of_ac_of_map_eq hp htb ?_ Measure.restrict_le_self.absolutelyContinuous ?_
    · rw [← Measure.restrict_congr_set h]
      exact CountablyGeneratedAC.constant_ac (G := G) (fun _ => rfl) (finiteBandPart_mem G a)
    · rw [← Measure.restrict_map hp hC,← Measure.restrict_map hp hC,ha,hb]

theorem overlap_of_split [IsFiniteMeasure a] [IsFiniteMeasure b] (hp : Measurable p)
    (ha : a.map p = μ) {E : Set X} (hE : MeasurableSet E)
    (hs : (a.restrict (p ⁻¹' E)).MutuallySingular (b.restrict (p ⁻¹' E)))
    (he : a.restrict (p ⁻¹' Eᶜ) = b.restrict (p ⁻¹' Eᶜ)) :
    overlapDistance a b = μ.real E := by
  rw [preimage_compl] at he
  have h := overlapDistance_add_common (a.restrict (p ⁻¹' E)) (b.restrict (p ⁻¹' E))
    (a.restrict (p ⁻¹' E)ᶜ)
  rw [Measure.restrict_add_restrict_compl (hp hE),he,Measure.restrict_add_restrict_compl (hp hE)] at h
  have hz : a.restrict (p ⁻¹' E) ⊓ b.restrict (p ⁻¹' E) = 0 := hs.disjoint.eq_bot
  rw [h,overlapDistance,hz,Measure.restrict_apply_univ,Measure.real,← ha,Measure.map_apply hp hE]
  simp

def switchLaw (p : S → X) (a b : Measure S) (A : Set X) : Measure S :=
  a.restrict (p ⁻¹' A) + b.restrict (p ⁻¹' Aᶜ)

instance switchLaw_finite [IsFiniteMeasure a] [IsFiniteMeasure b] (A : Set X) :
    IsFiniteMeasure (switchLaw p a b A) := by
  unfold switchLaw
  infer_instance

theorem switchLaw_trace (hp : Measurable p) (ha : EventTrace p a) (hb : EventTrace p b)
    {A : Set X} (hA : MeasurableSet A) : EventTrace p (switchLaw p a b A) := by
  intro C hC
  obtain ⟨U,hU,h₁⟩ := ha C hC
  obtain ⟨V,hV,h₂⟩ := hb C hC
  refine ⟨(U ∩ A) ∪ (V ∩ Aᶜ),(hU.inter hA).union (hV.inter hA.compl),?_⟩
  apply ae_add_measure_iff.mpr
  constructor
  · filter_upwards [ae_restrict_of_ae h₁,ae_restrict_mem (μ := a) (hp hA)] with x hx h
    have ht : p x ∈ A := h
    simpa [ht] using hx
  · filter_upwards [ae_restrict_of_ae h₂,ae_restrict_mem (μ := b) (hp hA.compl)] with x hx h
    have ht : p x ∉ A := h
    simpa [ht] using hx

#print axioms trace_split
#print axioms overlap_of_split
#print axioms switchLaw_trace
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
