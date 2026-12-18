module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Paper3.UnfrozenLower

section Generic

variable {S D X Y : Type*} [MeasurableSpace S] [MeasurableSpace D]
  [MeasurableSpace X] [MeasurableSpace Y]

def pairKernelAvg (γ : Measure D) (K : S × D → ℝ) (w v : S) :=
  ∫ g, K (w,g)*K (v,g) ∂γ

theorem measurable_pairKernelAvg (γ : Measure D) [SFinite γ] {K : S × D → ℝ} (hK : Measurable K) :
    Measurable (fun z : S × S => pairKernelAvg γ K z.1 z.2) := by
  have h1 : Measurable (fun z : (S × S) × D => (z.1.1,z.2)) := measurable_fst.fst.prodMk measurable_snd
  have h2 : Measurable (fun z : (S × S) × D => (z.1.2,z.2)) := measurable_fst.snd.prodMk measurable_snd
  have hm : Measurable (fun z : (S × S) × D => K (z.1.1,z.2)*K (z.1.2,z.2)) :=
    (hK.comp h1).mul (hK.comp h2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=γ)).measurable

theorem pairKernelAvg_bounds (γ : Measure D) [IsProbabilityMeasure γ]
    {K : S × D → ℝ} (hK : Measurable K) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z, 0 ≤ K z ∧ K z ≤ C) (w v : S) :
    0 ≤ pairKernelAvg γ K w v ∧ pairKernelAvg γ K w v ≤ C^2 := by
  let f := fun g => K (w,g)*K (v,g)
  have hm : Measurable f := (hK.comp measurable_prodMk_left).mul (hK.comp measurable_prodMk_left)
  have hpoint (g : D) : 0 ≤ f g ∧ f g ≤ C^2 := by
    unfold f
    rw [pow_two]
    exact ⟨mul_nonneg (hb _).1 (hb _).1, mul_le_mul (hb _).2 (hb _).2 (hb _).1 hC⟩
  have hi : Integrable f γ := Integrable.of_bound hm.aestronglyMeasurable (C^2)
    (.of_forall fun g => by rw [Real.norm_eq_abs,abs_of_nonneg (hpoint g).1]; exact (hpoint g).2)
  change 0 ≤ (∫ g, f g ∂γ) ∧ _ ≤ _
  exact ⟨integral_nonneg fun g => (hpoint g).1,
    (integral_mono hi (integrable_const _) fun g => (hpoint g).2).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])⟩

/-- Integrate a true conditional bound over the marginal of a product law. -/
theorem average_from_product (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure S) (e : X × Y ≃ᵐ S) (he : MeasurePreserving e (μ.prod ν) ρ)
    (F : S → ℝ) (hm : Measurable F) (C B : ℝ) (hb : ∀ w, ‖F w‖ ≤ C)
    (hcond : ∀ᵐ y ∂ν, (∫ x, F (e (x,y)) ∂μ) ≤ B) :
    (∫ w, F w ∂ρ) ≤ B := by
  rw [← he.integral_comp' F]
  have hInt : Integrable (F ∘ e) (μ.prod ν) :=
    Integrable.of_bound (hm.comp e.measurable).aestronglyMeasurable C (.of_forall fun z => hb (e z))
  change (∫ z, (F ∘ e) z ∂μ.prod ν) ≤ B
  rw [integral_prod_symm _ hInt]
  have hc := integral_mono_ae hInt.swap.integral_prod_left (integrable_const B) hcond
  rwa [integral_const,probReal_univ,one_smul] at hc

def witnessIntegral (ν : Measure S) (K : S × D → ℝ) (A : Set S) (g : D) :=
  ∫ w in A, K (w,g) ∂ν

theorem witnessIntegral_meas (ν : Measure S) [SFinite ν] (K : S × D → ℝ) (A : Set S) (hm : Measurable K) :
    Measurable (witnessIntegral ν K A) := by
  have h : Measurable (fun z : D × S => K (z.2,z.1)) :=
    hm.comp (measurable_snd.prodMk measurable_fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=ν.restrict A)).measurable

theorem witnessIntegral_bounds (ν : Measure S) [IsProbabilityMeasure ν] (K : S × D → ℝ)
    (A : Set S) (hm : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, 0 ≤ K z ∧ K z ≤ C) (g : D) :
    0 ≤ witnessIntegral ν K A g ∧ witnessIntegral ν K A g ≤ C := by
  have hi : Integrable (fun w => K (w,g)) (ν.restrict A) :=
    Integrable.of_bound (hm.comp measurable_prodMk_right).aestronglyMeasurable C (.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]; exact (hb _).2)
  refine ⟨integral_nonneg fun w => (hb (w,g)).1,?_⟩
  exact (integral_mono hi (integrable_const C) (fun w => (hb (w,g)).2)).trans
    (by rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
        exact mul_le_of_le_one_left hC ((measureReal_mono (subset_univ A)).trans_eq probReal_univ))

theorem witnessIntegral_first (ν : Measure S) (γ : Measure D)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (K : S × D → ℝ) (A : Set S) (hm : Measurable K) (C B : ℝ)
    (hb : ∀ z, 0 ≤ K z ∧ K z ≤ C)
    (hfirst : ∀ w, B ≤ ∫ g, K (w,g) ∂γ) :
    B * ν.real A ≤ (∫ g, witnessIntegral ν K A g ∂γ) := by
  unfold witnessIntegral
  have hi : Integrable K ((ν.restrict A).prod γ) :=
    Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]; exact (hb _).2)
  rw [← integral_integral_swap (f:=fun w g => K (w,g)) hi]
  have hh := integral_mono (integrable_const B) hi.integral_prod_left hfirst
  simpa [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_comm] using hh

theorem witnessIntegral_second (ν : Measure S) (γ : Measure D)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (K : S × D → ℝ) (A : Set S) (hm : Measurable K) (C B : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, 0 ≤ K z ∧ K z ≤ C)
    (hsecond : ∀ᵐ w ∂ν, (∫ v, pairKernelAvg γ K w v ∂ν) ≤ B) :
    (∫ g, (witnessIntegral ν K A g)^2 ∂γ) ≤ B := by
  let νA := ν.restrict A
  let J := fun z : (S × S) × D => K (z.1.1,z.2) * K (z.1.2,z.2)
  have hmJ : Measurable J :=
    (hm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hm.comp (measurable_fst.snd.prodMk measurable_snd))
  have hi : Integrable J ((νA.prod νA).prod γ) := by
    apply Integrable.of_bound hmJ.aestronglyMeasurable (C^2)
    refine .of_forall fun z => ?_
    change ‖K (z.1.1,z.2)*K (z.1.2,z.2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb _).1 (hb _).1),pow_two]
    exact mul_le_mul (hb _).2 (hb _).2 (hb _).1 hC
  have hJ (g : D) : (witnessIntegral ν K A g)^2 = ∫ z, J (z,g) ∂νA.prod νA := by
    unfold witnessIntegral
    rw [pow_two]
    exact (integral_prod_mul (fun w => K (w,g)) (fun w => K (w,g))).symm
  simp_rw [hJ]
  rw [← integral_integral_swap (f:=fun z g => J (z,g)) hi]
  change (∫ z : S × S, pairKernelAvg γ K z.1 z.2 ∂νA.prod νA) ≤ _
  have hfull : Integrable (fun z : S × S => pairKernelAvg γ K z.1 z.2) (ν.prod ν) := by
    apply Integrable.of_bound (measurable_pairKernelAvg γ hm).aestronglyMeasurable (C^2)
    refine .of_forall fun z => ?_
    obtain ⟨h0,h1⟩ := pairKernelAvg_bounds γ hm hC hb z.1 z.2
    rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  refine (integral_mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    (.of_forall fun z => (pairKernelAvg_bounds γ hm hC hb z.1 z.2).1) hfull).trans ?_
  rw [integral_prod _ hfull]
  have hh := integral_mono_ae hfull.integral_prod_left (integrable_const B) hsecond
  rwa [integral_const,probReal_univ,one_smul] at hh

end Generic

#print axioms average_from_product
#print axioms witnessIntegral_first
#print axioms witnessIntegral_second
end Paper3.UnfrozenLower
