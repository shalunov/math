import GraphChart
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Sub

open Set MeasureTheory

namespace RNC

/-- The image of a Borel set in a chart domain can also be tested by the
fixed measurable inverse and the identity on the range. -/
theorem Chart.measurable_image {X : Type} [MeasurableSpace X] [MeasurableEq X]
    (a : Chart X) {T : Set X} (hT : MeasurableSet T) :
    MeasurableSet (a.f '' (T ∩ a.s)) := by
  have him : a.f '' (T ∩ a.s) = (a.g ⁻¹' (T ∩ a.s)) ∩ {y | a.f (a.g y) = y} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hi := a.inv x hx.2
      exact ⟨show a.g (a.f x) ∈ T ∩ a.s by rwa [hi], congrArg a.f hi⟩
    · rintro ⟨hy, he⟩
      exact ⟨a.g y, hy, he⟩
  rw [him]
  exact (a.hg (hT.inter a.hs)).inter (measurableSet_eq_fun (a.hf.comp a.hg) measurable_id)

/-- Graphwise separation of the two residual measures, together with
agreement on saturated Borel events, forces both residual measures to vanish.
The countable intersection below is full on the left and its saturation
is null on the right. -/
theorem residual_zero {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (R : X → X → Prop) (hR : Equivalence R) (c : ℕ → Chart X)
    (hs : ∀ n x, x ∈ (c n).s → R x ((c n).f x))
    (hc : ∀ x y, R x y → ∃ n, x ∈ (c n).s ∧ (c n).f x = y)
    (μ ν : Measure X)
    (he : ∀ S : Set X, MeasurableSet S → (∀ x y, R x y → (x ∈ S ↔ y ∈ S)) → μ S = ν S)
    (hsep : ∀ n, ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ ν ((c n).f '' (S ∩ (c n).s)) = 0) :
    μ = 0 ∧ ν = 0 := by
  choose S hm hμ hν using hsep
  let T := ⋂ n, S n
  have hT : MeasurableSet T := .iInter hm
  have hTμ : μ Tᶜ = 0 := by
    rw [show Tᶜ = ⋃ n, (S n)ᶜ from compl_iInter S]
    exact measure_iUnion_null hμ
  let D := ⋃ n, (c n).f '' (T ∩ (c n).s)
  have hD : MeasurableSet D := .iUnion (fun n => (c n).measurable_image hT)
  have hDν : ν D = 0 := by
    apply measure_iUnion_null
    intro n
    refine measure_mono_null ?_ (hν n)
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, ⟨mem_iInter.mp hx.1 n, hx.2⟩, rfl⟩
  have hmem (y : X) : y ∈ D ↔ ∃ x ∈ T, R x y := by
    constructor
    · intro hy
      obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, hx.1, hs n x hx.2⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨n, hn, e⟩ := hc x y hxy
      exact mem_iUnion.mpr ⟨n, x, ⟨hx, hn⟩, e⟩
  have hsat (x y : X) (hxy : R x y) : x ∈ D ↔ y ∈ D := by
    rw [hmem, hmem]
    exact ⟨fun ⟨z, hz, hzx⟩ => ⟨z, hz, hR.trans hzx hxy⟩,
      fun ⟨z, hz, hzy⟩ => ⟨z, hz, hR.trans hzy (hR.symm hxy)⟩⟩
  have hDμ : μ D = 0 := (he D hD hsat).trans hDν
  have hμ0 : μ univ = 0 := by
    refine measure_mono_null ?_ (measure_union_null hTμ hDμ)
    intro x _
    exact or_iff_not_imp_left.mpr fun h => (hmem x).mpr ⟨x, not_not.mp h, hR.refl x⟩
  have hν0 : ν univ = 0 :=
    (he univ .univ (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)).symm.trans hμ0
  exact ⟨Measure.measure_univ_eq_zero.mp hμ0, Measure.measure_univ_eq_zero.mp hν0⟩

end RNC
