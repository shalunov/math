import PrefixPrinted
import Mathlib.Probability.Independence.InfinitePi

namespace RMatching.Converse
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InvariantsUniversality.LeastSupports.GoodPrefix

theorem pull_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {E : Set β} (hE : NullMeasurableSet E ν) :
    (∀ᵐ x ∂μ, f x ∈ E) ↔ ∀ᵐ y ∂ν, y ∈ E := by
  change μ (f ⁻¹' Eᶜ) = 0 ↔ ν Eᶜ = 0
  rw [hf.measure_preimage hE.compl]

variable {J : Type*} (K : Set J) (u : K → Tape) (v : ↥(Kᶜ : Set J) → Tape)

noncomputable def glue (j : J) : Tape := by
  classical
  exact if hj : j ∈ K then u ⟨j, hj⟩ else v ⟨j, hj⟩

theorem glue_in {j : J} (hj : j ∈ K) : glue K u v j = u ⟨j, hj⟩ := by
  simp [glue, hj]

theorem glue_out {j : J} (hj : j ∉ K) : glue K u v j = v ⟨j, hj⟩ := by
  simp [glue, hj]

attribute [simp] glue_in glue_out

theorem glue_preserving :
    MeasurePreserving (fun z => glue K z.2 z.1)
      ((infinitePi fun _ : ↥(Kᶜ : Set J) => fair).prod (infinitePi fun _ : K => fair))
      (infinitePi fun _ : J => fair) := by
  let : IsProbabilityMeasure fair := by unfold fair; infer_instance
  let join := fun z : (↥(Kᶜ : Set J) → Tape) × (K → Tape) => glue K z.2 z.1
  have mj : Measurable join := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j ∈ K <;> simp [join, hj] <;> fun_prop
  have hi : IndepFun (Kᶜ : Set J).domRestrict K.domRestrict
      (infinitePi fun _ : J => fair) :=
    (iIndepFun_infinitePi (P := fun _ : J => fair) (X := fun _ x => x)
      (fun _ => measurable_id)).indepFun_set Kᶜ K disjoint_compl_left measurable_pi_apply
  have hs := hi.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  rw [infinitePi_map_restrict', infinitePi_map_restrict'] at hs
  have hid : join ∘ (fun r : J → Tape => ((Kᶜ : Set J).domRestrict r, K.domRestrict r)) = id := by
    funext r j
    by_cases hj : j ∈ K <;> simp [join, hj]
  exact ⟨mj, by rw [← hs, Measure.map_map mj (by fun_prop), hid, Measure.map_id]⟩

theorem split_ae {E : Set (J → Tape)} (hE : NullMeasurableSet E (infinitePi fun _ : J => fair)) :
    (∀ᵐ r ∂(infinitePi fun _ : J => fair), r ∈ E) ↔
      ∀ᵐ v ∂(infinitePi fun _ : ↥(Kᶜ : Set J) => fair),
        ∀ᵐ u ∂(infinitePi fun _ : K => fair), glue K u v ∈ E := by
  let : IsProbabilityMeasure fair := by unfold fair; infer_instance
  have hf := glue_preserving K
  refine (pull_ae hf hE).symm.trans ⟨ae_ae_of_ae_prod, fun h => ?_⟩
  apply ae_iff.mpr
  exact (prod_apply₀ (hE.compl.preimage hf.quasiMeasurePreserving)).trans
    ((lintegral_congr_ae h).trans lintegral_zero)

end RMatching.Converse
