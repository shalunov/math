module
public import WeightedLaplaceMass15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {e n:ℕ}

def envelope {e:ℕ} (A:Finset (Fin e)) (ε:Fin e→ℝ) (w:Vec e):ℝ:=∏i∈A,laplace (ε i) (w i).im

theorem laplace_nonneg {ε:ℝ} (ep:0<ε) (u:ℝ):0≤laplace ε u:=div_nonneg (Real.exp_pos _).le (by positivity)
theorem window_nonneg (R x:ℝ):0≤window R x:=by by_cases h:x∈Icc (-R) R <;> simp [window,h]
theorem window_meas (R:ℝ):Measurable (window R):=measurable_const.indicator measurableSet_Icc
theorem laplace_meas (ε:ℝ):Measurable (laplace ε):=by unfold laplace;fun_prop
theorem slot_meas {f:ℝ→ℝ} (hf:Measurable f) (R:ℝ):Measurable (slot R f):=(window_meas R |>.comp Complex.continuous_re.measurable).mul (hf.comp Complex.continuous_im.measurable)
theorem kernel_meas (R:ℝ) (A:Finset (Fin e)) (ε:Fin e→ℝ):Measurable (kernel R A ε):=by
  apply Finset.measurable_fun_prod;intro i _;apply Measurable.comp _ (measurable_pi_apply i)
  split <;> apply slot_meas <;> first | exact laplace_meas _ | exact window_meas _
theorem kernel_nonneg (R:ℝ) (A:Finset (Fin e)) (ε:Fin e→ℝ) (ep:∀i,0<ε i) (u:Vec e):0≤kernel R A ε u:=by
  apply Finset.prod_nonneg;intro i _;unfold kernelSlot slot;apply mul_nonneg (window_nonneg ..);split <;> first | exact laplace_nonneg (ep _) _ | exact window_nonneg ..
theorem kernel_on_box (R:ℝ) (A:Finset (Fin e)) (ε:Fin e→ℝ) (u:Vec e) (bd:‖u‖≤R):kernel R A ε u=envelope A ε u:=by
  unfold envelope
  unfold kernel
  rw [show (∏i∈A,laplace (ε i) (u i).im)=∏i:Fin e,(if i∈A then laplace (ε i) (u i).im else 1) by simp]
  apply Finset.prod_congr rfl;intro i _
  have ru:|((u i).re)|≤R:=(Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ i).trans bd)
  have iu:|((u i).im)|≤R:=(Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ i).trans bd)
  have r:(u i).re∈Icc (-R) R:=abs_le.mp ru
  have h:(u i).im∈Icc (-R) R:=abs_le.mp iu
  by_cases hi:i∈A <;>simp [kernelSlot,slot,window,hi,r,h]

theorem projected_exp_mass (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (p:Fin e→MvPolynomial (Fin n) ℂ) (K:Set (Vec n)) (compact:IsCompact K) (A:Finset (Fin e)):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀(π:Vec n→Vec e) (B:TraceBank S π) (ε:Fin e→ℝ), (∀i,0<ε i)→
      (∑'a:B.Index,∫⁻v in B.piece K a,bankJac p (B.g a.1 a.2) v^2*
        ENNReal.ofReal (envelope A ε (projected p (B.g a.1 a.2) v)))≤C:=by
  let F:Vec n→Vec e:=fun x j=>eval x (p j)
  obtain ⟨R₀,br⟩:=compact.exists_bound_of_continuousOn (continuous_pi (fun j=>(p j).continuous_eval)).continuousOn
  let R:=max 0 R₀
  have rp:0≤R:=le_max_left .. 
  obtain ⟨D,bd⟩:=trace_projected_kernel S pr up p
  let M:=∏i:Fin e,(2*R)*(if i∈A then 1 else 2*R)
  refine ⟨D*ENNReal.ofReal M,by finiteness,fun π B ε ep=>?_⟩
  let h:=fun u:Vec e=>ENNReal.ofReal (kernel R A ε u)
  have b:=bd π B K compact.isClosed.measurableSet h (ENNReal.measurable_ofReal.comp (kernel_meas ..))
  have i:(∫⁻u,h u)=ENNReal.ofReal M:=by
    obtain ⟨ig,vg⟩:=kernel_mass R rp A ε ep
    rw [←ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ (kernel_nonneg R A ε ep)),vg]
  rw [i] at b
  refine le_trans (le_of_eq (tsum_congr (fun a=>?_))) b
  apply setLIntegral_congr_fun (B.piece_meas compact.isClosed.measurableSet a)
  intro v hv;change _=_*ENNReal.ofReal (kernel R A ε _)
  have bd:‖projected p (B.g a.1 a.2) v‖≤R:=(br _ hv.2).trans (le_max_right ..)
  rw [kernel_on_box R A ε _ bd]
end EAC.ResultI.Weighted15.Fan
end
