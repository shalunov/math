import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Metrizable.Urysohn

/-!
Koszmider and Silber, arXiv:2312.02750, Definition 16 (C5)–(C7).
The successor has one point above each point outside F, and two above
each point in F. Values assigned to φ on F are immaterial.
-/

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Haydon.Split

noncomputable section

variable {X : Type*}

/-- The space in (C6). -/
abbrev Space (F : Set X) (φ : X → Bool) :=
  ↥{p : X × Bool | p.1 ∈ F ∨ p.2 = φ p.1}

def proj {F : Set X} {φ : X → Bool} (p : Space F φ) : X := p.val.1

def face (F : Set X) (φ : X → Bool) (b : Bool) : Set (Space F φ) :=
  {p | p.val.2 = b}

open scoped Classical in
def lift (F : Set X) (φ : X → Bool) (b : Bool) (x : X) : Space F φ :=
  ⟨(x, F.piecewise (fun _ => b) φ x), by
    by_cases h : x ∈ F
    · exact Or.inl h
    · exact Or.inr (piecewise_eq_of_notMem F (fun _ => b) φ h)⟩

@[simp] theorem proj_lift (F : Set X) (φ : X → Bool) (b : Bool) (x : X) :
    proj (lift F φ b x) = x := rfl

theorem surjective_proj {F : Set X} {φ : X → Bool} :
    Function.Surjective (proj (F := F) (φ := φ)) :=
  fun x => ⟨lift F φ false x, rfl⟩

theorem lift_on {F : Set X} {x : X} (φ : X → Bool) (b : Bool) (hx : x ∈ F) :
    (lift F φ b x).val.2 = b := by simp [lift, hx]

theorem lift_off {F : Set X} {x : X} (φ : X → Bool) (b : Bool) (hx : x ∉ F) :
    (lift F φ b x).val.2 = φ x := by simp [lift, hx]

theorem unique_off {F : Set X} {φ : X → Bool} {p : Space F φ} (hp : proj p ∉ F) (b : Bool) :
    lift F φ b (proj p) = p :=
  Subtype.ext (Prod.ext rfl ((lift_off φ b hp).trans (p.property.resolve_left hp).symm))

/-- The off-F projection is a Borel preimage with F removed. -/
theorem image_off {F : Set X} {φ : X → Bool} (E : Set (Space F φ)) (b : Bool) :
    proj '' (E \ proj ⁻¹' F) = (lift F φ b ⁻¹' E) \ F := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,hx⟩,rfl⟩
    exact ⟨by rw [mem_preimage, unique_off hx]; exact hp,hx⟩
  · rintro ⟨hp,hx⟩
    exact ⟨lift F φ b x,⟨hp,hx⟩,rfl⟩

theorem image_face {F : Set X} {φ : X → Bool} (E : Set (Space F φ)) (b : Bool) :
    proj '' (E ∩ (proj ⁻¹' F ∩ face F φ b)) = (lift F φ b ⁻¹' E) ∩ F := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,hx,hb⟩,rfl⟩
    have he : lift F φ b (proj p) = p :=
      Subtype.ext (Prod.ext rfl ((lift_on φ b hx).trans (Eq.symm hb)))
    exact ⟨by rw [mem_preimage, he]; exact hp,hx⟩
  · rintro ⟨hp,hx⟩
    exact ⟨lift F φ b x,⟨hp,hx,lift_on φ b hx⟩,rfl⟩

section Topology

variable [TopologicalSpace X] {F : Set X} {φ : X → Bool}

theorem closed (hF : IsClosed F) (hφ : ContinuousOn φ Fᶜ) :
    IsClosed {p : X × Bool | p.1 ∈ F ∨ p.2 = φ p.1} := by
  let D : Set (X × Bool) := Prod.fst ⁻¹' Fᶜ
  have hD : IsOpen D := hF.isOpen_compl.preimage continuous_fst
  have hc : ContinuousOn (fun p : X × Bool => (p.2,φ p.1)) D :=
    continuous_snd.continuousOn.prodMk (hφ.comp continuous_fst.continuousOn fun _ h => h)
  have ho : IsOpen {p : Bool × Bool | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  rw [← isOpen_compl_iff]
  convert hc.isOpen_inter_preimage hD ho using 1
  ext p
  simp [D]

theorem compactSpace [CompactSpace X] (hF : IsClosed F) (hφ : ContinuousOn φ Fᶜ) :
    CompactSpace (Space F φ) :=
  isCompact_iff_compactSpace.mp (closed hF hφ).isCompact

theorem continuous_proj : Continuous (proj (F := F) (φ := φ)) :=
  continuous_fst.comp continuous_subtype_val

theorem clopen_face (F : Set X) (φ : X → Bool) (b : Bool) : IsClopen (face F φ b) :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_snd.comp continuous_subtype_val)

end Topology

section Measure

variable [MeasurableSpace X]

theorem measurable_proj {F : Set X} {φ : X → Bool} :
    Measurable (proj (F := F) (φ := φ)) :=
  measurable_fst.comp measurable_subtype_coe

theorem measurable_face (F : Set X) (φ : X → Bool) (b : Bool) :
    MeasurableSet (face F φ b) :=
  (measurable_snd.comp measurable_subtype_coe) (measurableSet_singleton b)

/-- Average the two lifts, which coincide off F. -/
def law (μ : Measure X) (F : Set X) (φ : X → Bool) : Measure (Space F φ) :=
  (2 : ℝ≥0∞)⁻¹ • μ.map (lift F φ false) + (2 : ℝ≥0∞)⁻¹ • μ.map (lift F φ true)

variable [TopologicalSpace X] [BorelSpace X] (μ : Measure X)
  {F : Set X} {φ : X → Bool} (hF : IsClosed F) (hφ : ContinuousOn φ Fᶜ)

include hF hφ

theorem measurable_lift (b : Bool) : Measurable (lift F φ b) := by
  classical
  have hm : Measurable (F.piecewise (fun _ => b) φ) :=
    continuous_const.continuousOn.measurable_piecewise hφ hF.measurableSet
  exact (measurable_id.prodMk hm).subtype_mk

theorem law_apply {E : Set (Space F φ)} (hE : MeasurableSet E) :
    law μ F φ E = μ (lift F φ false ⁻¹' E) / 2 + μ (lift F φ true ⁻¹' E) / 2 := by
  rw [law, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_lift hF hφ false) hE, Measure.map_apply (measurable_lift hF hφ true) hE]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem map_proj : (law μ F φ).map proj = μ := by
  ext s hs
  rw [Measure.map_apply measurable_proj hs, law_apply μ hF hφ (measurable_proj hs)]
  exact ENNReal.add_halves (μ s)

theorem law_preimage {s : Set X} (hs : MeasurableSet s) :
    law μ F φ (proj ⁻¹' s) = μ s := by
  rw [← Measure.map_apply measurable_proj hs, map_proj μ hF hφ]

theorem probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ F φ) := by
  constructor
  rw [law_apply μ hF hφ MeasurableSet.univ, preimage_univ, preimage_univ, ENNReal.add_halves,
    measure_univ]

theorem regular [CompactSpace X] [T2Space X] [SecondCountableTopology X] [IsProbabilityMeasure μ] :
    Measure.Regular (law μ F φ) := by
  let _ := compactSpace hF hφ
  let _ := probability μ hF hφ
  infer_instance

theorem innerRegular [CompactSpace X] [T2Space X] [SecondCountableTopology X] [IsProbabilityMeasure μ] :
    Measure.InnerRegular (law μ F φ) := by
  let _ := compactSpace hF hφ
  let _ := probability μ hF hφ
  let _ := regular μ hF hφ
  infer_instance

/-- All three image sets in (C7) are Borel. -/
theorem measurable_images {E : Set (Space F φ)} (hE : MeasurableSet E) :
    MeasurableSet (proj '' (E \ proj ⁻¹' F)) ∧
      ∀ b, MeasurableSet (proj '' (E ∩ (proj ⁻¹' F ∩ face F φ b))) := by
  constructor
  · rw [image_off E false]
    exact (measurable_lift hF hφ false hE).diff hF.measurableSet
  · intro b
    rw [image_face]
    exact (measurable_lift hF hφ b hE).inter hF.measurableSet

/-- The three projected terms of (C7), for every Borel event. -/
theorem law_event {E : Set (Space F φ)} (hE : MeasurableSet E) :
    law μ F φ E = μ (proj '' (E \ proj ⁻¹' F)) +
      μ (proj '' (E ∩ (proj ⁻¹' F ∩ face F φ false))) / 2 +
      μ (proj '' (E ∩ (proj ⁻¹' F ∩ face F φ true))) / 2 := by
  have decomp (b : Bool) :
      μ (lift F φ b ⁻¹' E) = μ (proj '' (E \ proj ⁻¹' F)) +
        μ (proj '' (E ∩ (proj ⁻¹' F ∩ face F φ b))) := by
    rw [image_off E b, image_face, add_comm, measure_inter_add_sdiff _ hF.measurableSet]
  rw [law_apply μ hF hφ hE, decomp, decomp, ENNReal.add_div, ENNReal.add_div,
    add_add_add_comm, ENNReal.add_halves, add_assoc]

/-- The graph outside F carries its original measure. -/
theorem law_off {E : Set (Space F φ)} (hE : MeasurableSet E) (hsub : E ⊆ (proj ⁻¹' F)ᶜ) :
    law μ F φ E = μ (proj '' E) := by
  have he (b : Bool) : lift F φ b ⁻¹' E = proj '' E := by
    ext x
    constructor
    · intro hx
      exact ⟨lift F φ b x,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      rw [mem_preimage, unique_off (p := p) (hsub hp) b]
      exact hp
  rw [law_apply μ hF hφ hE, he, he, ENNReal.add_halves]

/-- Each face receives half the measure of every Borel piece of F. -/
theorem law_face (b : Bool) {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ F) :
    law μ F φ (proj ⁻¹' s ∩ face F φ b) = μ s / 2 := by
  have he (a : Bool) :
      lift F φ a ⁻¹' (proj ⁻¹' s ∩ face F φ b) = {x ∈ s | a = b} := by
    ext x
    change (x ∈ s ∧ (lift F φ a x).val.2 = b) ↔ (x ∈ s ∧ a = b)
    exact and_congr_right fun hx => by rw [lift_on φ a (hsub hx)]
  rw [law_apply μ hF hφ ((measurable_proj hs).inter (measurable_face F φ b)), he, he]
  cases b <;> simp

theorem law_face_inter (b : Bool) {s : Set X} (hs : MeasurableSet s) :
    law μ F φ (proj ⁻¹' (s ∩ F) ∩ face F φ b) = μ (s ∩ F) / 2 :=
  law_face μ hF hφ b (hs.inter hF.measurableSet) inter_subset_right

theorem law_face_total (b : Bool) :
    law μ F φ (proj ⁻¹' F ∩ face F φ b) = μ F / 2 :=
  law_face μ hF hφ b hF.measurableSet (Subset.refl F)

end Measure
end
end Haydon.Split

#print axioms Haydon.Split.Space
#print axioms Haydon.Split.proj
#print axioms Haydon.Split.face
#print axioms Haydon.Split.lift
#print axioms Haydon.Split.proj_lift
#print axioms Haydon.Split.surjective_proj
#print axioms Haydon.Split.lift_on
#print axioms Haydon.Split.lift_off
#print axioms Haydon.Split.unique_off
#print axioms Haydon.Split.image_off
#print axioms Haydon.Split.image_face
#print axioms Haydon.Split.closed
#print axioms Haydon.Split.compactSpace
#print axioms Haydon.Split.continuous_proj
#print axioms Haydon.Split.clopen_face
#print axioms Haydon.Split.measurable_proj
#print axioms Haydon.Split.measurable_face
#print axioms Haydon.Split.law
#print axioms Haydon.Split.measurable_lift
#print axioms Haydon.Split.law_apply
#print axioms Haydon.Split.map_proj
#print axioms Haydon.Split.law_preimage
#print axioms Haydon.Split.probability
#print axioms Haydon.Split.regular
#print axioms Haydon.Split.innerRegular
#print axioms Haydon.Split.measurable_images
#print axioms Haydon.Split.law_event
#print axioms Haydon.Split.law_off
#print axioms Haydon.Split.law_face
#print axioms Haydon.Split.law_face_inter
#print axioms Haydon.Split.law_face_total
