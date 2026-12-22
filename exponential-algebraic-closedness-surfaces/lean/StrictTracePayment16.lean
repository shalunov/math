module
public import StrictTracePositiveGerm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Trace16
variable {d:ℕ} {I:Type} [Fintype I]
theorem upper_area_real (S:I→Set (Vec d)) (ms:∀i,MeasurableSet (S i)) (π:I→Vec d→Vec d)
    (df:∀i x,x∈S i→DifferentiableAt ℂ (π i) x)
    (F:Vec d→ℝ) (nf:∀y,0≤F y) (int:Integrable F) (N:ℝ) (nn:0≤N)
    (H:I→Vec d→ℂ) (hi:∀i,IntegrableOn (H i) (S i))
    (hd:∀i,ContinuousOn (fun x=>‖(fderiv ℂ (π i) x).det‖^2) (S i))
    (hc:∀i,ContinuousOn (H i) (S i)) (nd:∀i x,x∈S i→(fderiv ℂ (π i) x).det≠0)
    (cover:∀ᵐy:Vec d,0<F y→∃i x,x∈S i ∧ π i x=y ∧
      ‖(fderiv ℂ (π i) x).det‖^2 * F y≤N*‖H i x‖):
    ∫y,F y ≤ N * ∑i,∫x in S i,‖H i x‖:=by
  classical
  let J (i:I)(x:Vec d):=‖(fderiv ℂ (π i) x).det‖^2
  let G (i:I):=(S i).indicator (fun x=>N*‖H i x‖/J i x)
  have cp (i):ContinuousOn (fun x=>N*‖H i x‖/J i x) (S i):=(continuousOn_const.mul (hc i).norm).div (hd i)
    fun x hx=>pow_ne_zero _ (norm_ne_zero_iff.mpr (nd i x hx))
  have gm (i):Measurable (G i):=(cp i).measurable_piecewise continuous_zero.continuousOn (ms i)
  have gn (i x):0≤G i x:=indicator_nonneg (fun a _=>div_nonneg (mul_nonneg nn (norm_nonneg _)) (sq_nonneg _)) _
  have witness:∀ᵐ y:Vec d,0<F y→∃i x,x∈S i ∧ π i x=y ∧ F y≤G i x:=by
    filter_upwards [cover] with y cy pos
    obtain ⟨i,x,hx,eq,est⟩:=cy pos
    refine ⟨i,x,hx,eq,?_⟩
    dsimp only [G];rw [indicator_of_mem hx,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (nd i x hx))),mul_comm]
    exact est
  have bound:=upper_area S ms π df F (Eventually.of_forall nf) int.aemeasurable G gn gm witness
  have eq (i): (∫⁻x in S i,ENNReal.ofReal (J i x*G i x))=ENNReal.ofReal (N*∫x in S i,‖H i x‖):=by
    rw [←integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal ((hi i).norm.const_mul N) (.of_forall fun x=>mul_nonneg nn (norm_nonneg _))]
    apply setLIntegral_congr_fun (ms i);intro x hx
    dsimp only [G];rw [indicator_of_mem hx];congr 1;field_simp [J,nd i x hx]
  rw [←ofReal_integral_eq_lintegral_ofReal int (.of_forall nf)] at bound
  change ENNReal.ofReal (∫y,F y)≤∑i,∫⁻x in S i,ENNReal.ofReal (J i x*G i x) at bound
  simp_rw [eq] at bound
  rw [Finset.mul_sum]
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _=>mul_nonneg nn (integral_nonneg fun x=>norm_nonneg _))).mp
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg nn (integral_nonneg fun x=>norm_nonneg _))] using bound

theorem paying_root {A:Type} (S:Finset A) (N:ℕ) (card:S.card≤N) (f:A→ℂ) (non:0<‖∑z∈S,f z‖):
    ∃z∈S,‖∑a∈S,f a‖ ≤ (N:ℝ)*‖f z‖:=by
  classical
  have live:S.Nonempty:=by by_contra! bad;simp [bad] at non
  obtain ⟨z,hz,top⟩:=S.exists_max_image (fun a=>‖f a‖) live
  refine ⟨z,hz,(norm_sum_le ..).trans ?_⟩
  calc
    ∑a∈S,‖f a‖ ≤ ∑_∈S,‖f z‖:=Finset.sum_le_sum (fun a ha=>top a ha)
    _ ≤ _:=by rw [Finset.sum_const,nsmul_eq_mul];gcongr
end EAC.ResultI.StrictCone.Trace16
end
