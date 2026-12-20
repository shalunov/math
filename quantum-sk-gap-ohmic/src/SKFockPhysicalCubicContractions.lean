module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace SKFock

open MeasureTheory Finset
open scoped Topology

/-- The actual continuous scalar force field, with the selected physical
time measure rather than a count or a sampled calendar. -/
noncomputable def physicalHistoryForce {P : Type*} (τ : Measure ℝ)
    (K : ℝ→ℝ) (ξ : ℝ→P→ℝ) (p : P) : ℝ := ∫ t,K t*ξ t p ∂τ

/-- Exact two contractions in the R102 cubic calculation for one genuine
continuously weighted signed history law. Joint measurability and the
actual two-pin law are retained explicitly. -/
theorem physical_cubic_contractions {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsProbabilityMeasure μ] (τ : Measure ℝ) [SFinite τ]
    (K G : ℝ→ℝ) (hK : Integrable K τ) (ξ : ℝ→P→ℝ)
    (hξ : Measurable (Function.uncurry ξ)) (hSign : ∀ t p,|ξ t p|≤1)
    (hPair : ∀ t u,(∫ p,ξ t p*ξ u p ∂μ)=G (t-u)) :
    (∫ p,ξ 0 p*physicalHistoryForce τ K ξ p ∂μ)=(∫ t,K t*G t ∂τ) ∧
    (∫ p,(physicalHistoryForce τ K ξ p)^2 ∂μ) =
      ∫ v : ℝ×ℝ,K v.1*K v.2*G (v.1-v.2) ∂(τ.prod τ) := by
  have hx (t : ℝ) : Measurable (ξ t) := hξ.comp (measurable_const.prodMk measurable_id)
  have hJ₁ : Measurable (fun x : P×ℝ=>ξ x.2 x.1) :=
    hξ.comp (measurable_snd.prodMk measurable_fst)
  have hQ : Integrable (fun x : P×ℝ=>K x.2*(ξ x.2 x.1*ξ 0 x.1)) (μ.prod τ) := by
    have hA : Integrable (fun x : P×ℝ=>(1:ℝ)* |K x.2|) (μ.prod τ) :=
      (integrable_const (1:ℝ)).mul_prod hK.abs
    apply hA.mono' (hK.aestronglyMeasurable.comp_snd.mul
      (hJ₁.mul ((hx 0).comp measurable_fst)).aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by
      change ‖K x.2*(ξ x.2 x.1*ξ 0 x.1)‖≤1*|K x.2|
      rw [Real.norm_eq_abs,abs_mul,abs_mul,one_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (mul_le_one₀ (hSign _ _) (abs_nonneg _) (hSign _ _)))
  constructor
  · calc
      _ = ∫ p,∫ t,K t*(ξ t p*ξ 0 p) ∂τ ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p=>by
          change ξ 0 p*(∫ t,K t*ξ t p ∂τ)=∫ t,K t*(ξ t p*ξ 0 p) ∂τ
          rw [←integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ (fun t=>by ring))
      _ = ∫ t,∫ p,K t*(ξ t p*ξ 0 p) ∂μ ∂τ :=
        integral_integral_swap hQ
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun t=>by
          change (∫ p,K t*(ξ t p*ξ 0 p) ∂μ)=K t*G t
          rw [integral_const_mul,hPair,sub_zero])
  · have hJt : Measurable (fun x : P×(ℝ×ℝ)=>ξ x.2.1 x.1) :=
      hξ.comp (measurable_snd.fst.prodMk measurable_fst)
    have hJu : Measurable (fun x : P×(ℝ×ℝ)=>ξ x.2.2 x.1) :=
      hξ.comp (measurable_snd.snd.prodMk measurable_fst)
    have hA : Integrable (fun x : P×(ℝ×ℝ)=>(1:ℝ)*(|K x.2.1| * |K x.2.2|))
        (μ.prod (τ.prod τ)) := (integrable_const (1:ℝ)).mul_prod (hK.abs.mul_prod hK.abs)
    have hKtu : AEStronglyMeasurable (fun x : P×(ℝ×ℝ)=>K x.2.1*K x.2.2) (μ.prod (τ.prod τ)) :=
      (hK.aestronglyMeasurable.comp_fst.mul hK.aestronglyMeasurable.comp_snd).comp_snd
    have hI : Integrable (fun x : P×(ℝ×ℝ)=>K x.2.1*K x.2.2*(ξ x.2.1 x.1*ξ x.2.2 x.1))
        (μ.prod (τ.prod τ)) := by
      refine hA.mono' (hKtu.mul (hJt.mul hJu).aestronglyMeasurable) (ae_of_all _ (fun x=>?_))
      change ‖K x.2.1*K x.2.2*(ξ x.2.1 x.1*ξ x.2.2 x.1)‖≤1*(|K x.2.1| * |K x.2.2|)
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,one_mul]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_one₀ (hSign _ _) (abs_nonneg _) (hSign _ _))
    calc
      _ = ∫ p,∫ v : ℝ×ℝ,K v.1*K v.2*(ξ v.1 p*ξ v.2 p) ∂(τ.prod τ) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p=>by
          have hh (v : ℝ×ℝ) : K v.1*K v.2*(ξ v.1 p*ξ v.2 p)=
              (K v.1*ξ v.1 p)*(K v.2*ξ v.2 p) := by ring
          change (physicalHistoryForce τ K ξ p)^2=
            ∫ v : ℝ×ℝ,K v.1*K v.2*(ξ v.1 p*ξ v.2 p) ∂(τ.prod τ)
          calc
            _ = (∫ t,K t*ξ t p ∂τ)*(∫ t,K t*ξ t p ∂τ) := by
              rw [physicalHistoryForce,pow_two]
            _ = ∫ v : ℝ×ℝ,(K v.1*ξ v.1 p)*(K v.2*ξ v.2 p) ∂(τ.prod τ) :=
              (integral_prod_mul (μ:=τ) (ν:=τ) (fun t=>K t*ξ t p) (fun t=>K t*ξ t p)).symm
            _ = _ := integral_congr_ae (ae_of_all _ (fun v=>(hh v).symm)))
      _ = ∫ v : ℝ×ℝ,∫ p,K v.1*K v.2*(ξ v.1 p*ξ v.2 p) ∂μ ∂(τ.prod τ) :=
        integral_integral_swap hI
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun v=>by
          change (∫ p,K v.1*K v.2*(ξ v.1 p*ξ v.2 p) ∂μ)=K v.1*K v.2*G (v.1-v.2)
          rw [integral_const_mul,hPair])

end SKFock

#print axioms SKFock.physical_cubic_contractions
