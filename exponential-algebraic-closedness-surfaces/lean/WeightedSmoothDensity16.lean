module
public import WeightedCompactTest15
public import WeightedDensityEquality15
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
/-- Uniform C∞ approximation with a single continuous compact majorant, using
the genuine finite-dimensional real topology of the complex vector space. -/
theorem compact_smooth_bank (f:C_c(Vec n,ℝ)):
    ∃g:ℕ→Vec n→ℝ,(∀m,ContDiff ℝ ∞ (g m)) ∧ (∀m,HasCompactSupport (g m)) ∧
      (∀x,Tendsto (fun m=>g m x) atTop (𝓝 (f x))) ∧
      ∃B:C_c(Vec n,ℝ),∀m x,‖g m x‖≤B x:=by
  obtain ⟨ρ,rs,rc,rsz,ones⟩:=compact_plateau (tsupport f) f.hasCompactSupport
  have sm:ContDiff ℝ ∞ ρ:=Complex.reCLM.contDiff.comp rs
  have exactf (x):ρ x*f x=f x:=by
    by_cases hx:x∈tsupport f
    · rw [ones x hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have uc:=f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  choose h hs app using fun m=>uc.exists_contDiff_dist_le (Fan.width_pos m)
  let g:=fun m x=>ρ x*h m x
  let B:=fun x=>ρ x*(‖f x‖+1)
  refine ⟨g,fun m=>sm.mul (hs m),fun _=>rc.mul_right,?_,⟨⟨_,sm.continuous.mul (f.continuous.norm.add_const 1)⟩,rc.mul_right⟩,?_⟩
  · intro x
    have ht:Tendsto (fun m=>h m x) atTop (𝓝 (f x)):=by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Fan.width_lim (fun m=>dist_nonneg) (fun m=>(app m x).le)
    simpa only [g,exactf] using ht.const_mul (ρ x)
  · intro m x;change ‖ρ x*h m x‖≤ρ x*(‖f x‖+1)
    rw [norm_mul,Real.norm_of_nonneg (rsz _).1]
    have w:Fan.width m≤1:=by unfold Fan.width;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le (h m x) (f x),dist_eq_norm (h m x) (f x),app m x]) (rsz _).1

theorem compact_pull_limit (μ:Measure (Vec n)) (M:Vec n→ℂ) (li:LocallyIntegrable M μ)
    (D:Vec n ≃ₜ Vec n) (f:C_c(Vec n,ℝ)) (g:ℕ→Vec n→ℝ) (sm:∀m,Continuous (g m))
    (lim:∀x,Tendsto (fun m=>g m x) atTop (𝓝 (f x))) (B:C_c(Vec n,ℝ)) (bd:∀m x,‖g m x‖≤B x):
    Tendsto (fun m=>∫x,(g m (D x):ℂ)*M x ∂μ) atTop (𝓝 (∫x,(f (D x):ℂ)*M x ∂μ)):=by
  let b:=fun x=>B (D x)*‖M x‖
  have lc:LocallyIntegrable (fun x=>‖M x‖) μ:=locallyIntegrable_iff.mpr fun K hc=>(li.integrableOn_isCompact hc).norm
  have bc:Integrable b μ:=lc.integrable_smul_left_of_hasCompactSupport (B.continuous.comp D.continuous) (B.hasCompactSupport.comp_homeomorph D)
  apply tendsto_integral_of_dominated_convergence b _ bc _ _
  · intro m;exact ((Complex.continuous_ofReal.comp ((sm m).comp D.continuous)).aestronglyMeasurable).mul li.aestronglyMeasurable
  · intro m;apply ae_of_all;intro x;rw [norm_mul,Complex.norm_real];exact mul_le_mul_of_nonneg_right (bd m _) (norm_nonneg _)
  · apply ae_of_all;intro x;exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (lim (D x))).mul_const _

theorem cov_continuous_test (μ:Measure (Vec n)) (M:Vec n→ℂ) (li:LocallyIntegrable M μ) (D:Vec n ≃ₜ Vec n) (c:ℂ)
    (law:∀h:Vec n→ℝ,ContDiff ℝ ∞ h→HasCompactSupport h→(∫x,(h x:ℂ)*M x ∂μ)=c*∫x,(h (D x):ℂ)*M x ∂μ)
    (f:C_c(Vec n,ℝ)):(∫x,(f x:ℂ)*M x ∂μ)=c*∫x,(f (D x):ℂ)*M x ∂μ:=by
  obtain ⟨g,sm,gk,lim,B,bd⟩:=compact_smooth_bank f
  have old:=compact_pull_limit μ M li (.refl _) f g (fun m=>(sm m).continuous) lim B bd
  have new:=(compact_pull_limit μ M li D f g (fun m=>(sm m).continuous) lim B bd).const_mul c
  exact tendsto_nhds_unique old (new.congr fun m=>(law _ (sm m) (gk m)).symm)
end EAC.ResultI.Weighted15
end
