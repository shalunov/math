module

public import Paper3.SliceLaw
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {E : Set (Paths n)}
structure Cond (μ : Measure Loop) (E : Set (Paths n)) (h : Loop → ℝ) : Prop where
  pos : 0 < (law μ n).real E
  meas : MeasurableSet E
  size : 0 < n
  bounded : B h
  den : Density μ h
  identity : ∀ f : Loop → ℝ, B f →
    (∫ w in E, total f w ∂law μ n) = ((law μ n).real E*n)*(∫ x, h x*f x ∂μ)

theorem conditional (hn : 0 < n) (he : MeasurableSet E) (hp : 0 < (law μ n).real E) :
    ∃ h, Cond μ E h := by
  let c := (law μ n).real E*n
  have hc : 0 < c := by unfold c; positivity
  let g (x : Loop) := ∑ i, slice μ E i x
  let h (x) := c⁻¹*g x
  have hb : B h := (B.sum (F:=slice μ E) (slice_B μ he)).cm _
  have hi (f : Loop → ℝ) (hf : B f) :
      (∫ w in E, total f w ∂law μ n) = c*(∫ x, h x*f x ∂μ) := by
    simp only [h,mul_assoc,integral_const_mul,mul_inv_cancel_left₀ hc.ne']
    unfold g total
    simp_rw [sum_mul]
    rw [integral_finsetSum _ (fun i _ => (B.int _ ((slice_B μ he i).mul hf)))]
    rw [integral_finsetSum (f:=fun i (w : Paths n) => f (w i)) _ (fun i _ => ((measurePreserving_eval
      (fun _ : Fin n => μ) i).integrable_comp_of_integrable (hf.int μ)).integrableOn)]
    exact sum_congr rfl fun i _ => (slice_integral he i hf).symm
  refine ⟨h,hp,he,hn,hb,of_bounded hb (fun x => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => slice_nn _ _ _ _)) ?_,hi⟩
  have ht := hi _ (B.const 1)
  simp only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    setIntegral_const,smul_eq_mul] at ht
  exact mul_left_cancel₀ hc.ne' (ht.symm.trans (mul_one c).symm)

theorem Cond.bound (a : Cond μ E h) (hf : B f) (hr : ∀ w ∈ E, total f w ≤ n*r) :
    (∫ x, f x ∂changeLaw μ h) ≤ r := by
  have ht := setIntegral_mono_on ((total_B hf n).int (law μ n)).integrableOn
    (integrable_const _).integrableOn a.meas hr
  rw [a.identity _ hf,setIntegral_const,smul_eq_mul,← mul_assoc] at ht
  rw [a.den.change]
  exact le_of_mul_le_mul_left ht (mul_pos a.pos (by exact_mod_cast a.size))

theorem Cond.deviation (a : Cond μ E h) (hf : B f) {b : ℝ}
    (hr : ∀ w ∈ E, |total f w - n*b| ≤ n*r) :
    |(∫ x, f x ∂changeLaw μ h)-b| ≤ r := by
  have h₁ := a.bound hf (r:=b+r) (fun w hw => by linarith [(abs_le.mp (hr w hw)).2])
  have h₂ := a.bound (hf.cm (-1)) (r:=r-b) (fun w hw => by
    rw [total,← mul_sum]
    have := (abs_le.mp (hr w hw)).1
    unfold total at this
    linarith)
  rw [integral_const_mul] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Paper3.Lap
