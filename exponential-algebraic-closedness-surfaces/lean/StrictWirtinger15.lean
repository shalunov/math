module
public import StrictLogPrimitive15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
open scoped ComplexConjugate
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

def dZ (f : Vec d → ℂ) (x v : Vec d) : ℂ :=
  (fderiv ℝ f x v - Complex.I * fderiv ℝ f x (Complex.I • v))/2

theorem dZ_mul {f g : Vec d → ℂ} {x : Vec d} (v : Vec d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dZ (fun y => f y * g y) x v = dZ f x v * g x + f x * dZ g x v := by
  simp only [dZ,fderiv_fun_mul hf hg,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem dZ_holo {f : Vec d → ℂ} {x : Vec d} (v : Vec d)
    (hf : DifferentiableAt ℂ f x) : dZ f x v = fderiv ℂ f x v := by
  unfold dZ
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (fderiv ℂ f x v - Complex.I * fderiv ℂ f x (Complex.I • v))/2 = _
  rw [map_smul,smul_eq_mul]
  have h := Complex.I_mul_I
  linear_combination (norm := ring_nf) -(fderiv ℂ f x v / 2) * h

theorem dZ_conj_holo {f : Vec d → ℂ} {x : Vec d} (v : Vec d)
    (hf : DifferentiableAt ℂ f x) : dZ (fun y => conj (f y)) x v = 0 := by
  unfold dZ
  rw [show fderiv ℝ (fun y => conj (f y)) x =
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ f x).restrictScalars ℝ) from
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hf.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change (conj (fderiv ℂ f x v) - Complex.I * conj (fderiv ℂ f x (Complex.I • v)))/2 = 0
  rw [map_smul,smul_eq_mul,map_mul,Complex.conj_I]
  linear_combination (norm := ring_nf) (conj (fderiv ℂ f x v)/2) * Complex.I_mul_I

def logHeight (P : Fin n → ℂ) (g : Fin n → Vec d → ℂ) (x : Vec d) : ℂ :=
  ∑ i, (2*P i) * (Real.log ‖g i x‖ : ℂ)

theorem logHeight_deriv (P : Fin n → ℂ) (g : Fin n → Vec d → ℂ) (x : Vec d)
    (diff : ∀ i, DifferentiableAt ℂ (g i) x) (nz : ∀ i, g i x ≠ 0) :
    DifferentiableAt ℝ (logHeight P g) x ∧ ∀ v,
      dZ (logHeight P g) x v = ∑ i, P i * (fderiv ℂ (g i) x v / g i x) := by
  let L (i : Fin n) := fderiv ℝ (fun y => Real.log ‖g i y‖) x
  have hh (i : Fin n) : HasFDerivAt (fun y => (Real.log ‖g i y‖ : ℂ)) (Complex.ofRealCLM.comp (L i)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((realLogPrimitive (g i) x (diff i) (nz i)).differentiableAt.hasFDerivAt)
  have hd : HasFDerivAt (logHeight P g) (∑ i, (2*P i) • Complex.ofRealCLM.comp (L i)) x := by
    apply HasFDerivAt.fun_sum
    intro i hi
    exact (hh i).const_smul (2*P i)
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [dZ,hd.fderiv]
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [←wirtinger_log_abs_sq (g i) x v (diff i) (nz i)]
  dsimp [L]
  ring

end EAC.ResultI.StrictCone
end
