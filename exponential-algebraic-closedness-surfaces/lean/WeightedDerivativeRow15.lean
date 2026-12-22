module
public import WeightedMixedCofactor15
public import StrictCutoffFlux15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory MvPolynomial
open scoped ComplexConjugate ENNReal
namespace EAC.ResultI.Weighted15
open StrictCone (dZ dZ_holo axis cRad cRad_c1 cRad_fderiv radialCut_uniform radialCut_fderiv_outside cutoffRing)
variable {d r:ℕ}

def rowHead (f:Vec d→ℂ) (a:Vec d→Vec r) (x:Vec d):Vec (r+1):=Fin.cons (f x) (a x)
theorem rowHead_deriv (f:Vec d→ℂ) (a:Vec d→Vec r) {x:Vec d} (df:DifferentiableAt ℂ f x) (da:DifferentiableAt ℂ a x) (v:Vec d):
    fderiv ℂ (rowHead f a) x v=Fin.cons (fderiv ℂ f x v) (fderiv ℂ a x v):=by
  let L:Vec d→L[ℂ]Vec (r+1):=ContinuousLinearMap.pi (Fin.cons (fderiv ℂ f x) (fun j=>(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin r=>ℂ) j).comp (fderiv ℂ a x)))
  have h:HasFDerivAt (rowHead f a) L x:=by
    apply hasFDerivAt_pi.mpr;intro i;induction i using Fin.cases with
    | zero => simpa [L,rowHead] using df.hasFDerivAt
    | succ j => simpa [L,rowHead,Function.comp_def] using (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin r=>ℂ) j).hasFDerivAt.comp x da.hasFDerivAt
  rw [h.fderiv];ext i;induction i using Fin.cases <;> simp [L]

theorem rowHead_volume (f:Vec d→ℂ) (a:Vec d→Vec r) {x:Vec d} (df:DifferentiableAt ℂ f x) (da:DifferentiableAt ℂ a x) (v:Fin (r+1)→Vec d):
    hVolume (rowHead f a) x v=∑j,(-1:ℂ)^j.val*fderiv ℂ f x (v j)*hVolume a x (j.removeNth v):=by
  let A:Matrix (Fin (r+1)) (Fin (r+1)) ℂ:=fun i j=>fderiv ℂ (rowHead f a) x (v i) j
  change A.det=_
  rw [Matrix.det_succ_column_zero A];apply Finset.sum_congr rfl;intro j _
  have first:A j 0=fderiv ℂ f x (v j):=by simp [A,rowHead_deriv _ _ df da]
  rw [first];congr 1
  change (A.submatrix j.succAbove Fin.succ).det=Matrix.det (fun i k=>fderiv ℂ a x (v (j.succAbove i)) k)
  apply congrArg Matrix.det;ext i k
  change fderiv ℂ (rowHead f a) x (v (j.succAbove i)) k.succ=_
  rw [rowHead_deriv f a df da,Fin.cons_succ]

theorem hVolume_axis (f:Vec d→Vec d) (x:Vec d):hVolume f x axis=(fderiv ℂ f x).det:=by
  change Matrix.det (fun i j=>fderiv ℂ f x (axis i) j)=LinearMap.det _
  rw [←LinearMap.det_toMatrix',←Matrix.det_transpose (fderiv ℂ f x).toLinearMap.toMatrix'];rfl

def scalarDz (L:ℂ→L[ℝ]ℂ):ℂ:=(L 1-Complex.I*L Complex.I)/2
theorem scalarDz_rule (L:ℂ→L[ℝ]ℂ) (z:ℂ):(L z-Complex.I*L (Complex.I*z))/2=scalarDz L*z:=by
  have dec (w:ℂ):L w=w.re • L 1+w.im • L Complex.I:=by
    rw [←_root_.map_smul L,←_root_.map_smul L,←_root_.map_add L];congr 1
    simpa [Complex.real_smul] using w.re_add_im.symm
  rw [dec z,dec (Complex.I*z)]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,Complex.real_smul,Complex.ofReal_neg]
  unfold scalarDz
  conv_rhs => rw [←z.re_add_im]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

theorem scalar_comp_dZ (h:ℂ→ℂ) (f:Vec d→ℂ) (x v:Vec d) (dh:DifferentiableAt ℝ h (f x)) (df:DifferentiableAt ℂ f x):
    dZ (h∘f) x v=scalarDz (fderiv ℝ h (f x))*fderiv ℂ f x v:=by
  rw [dZ,(dh.hasFDerivAt.comp x (df.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change (_ - Complex.I*(fderiv ℝ h (f x)) (fderiv ℂ f x (Complex.I • v)))/2=_
  rw [map_smul,smul_eq_mul];apply scalarDz_rule

theorem scalar_mixed (h:ℂ→ℂ) (f:Vec d→ℂ) (a:Vec d→Vec r) (b:Vec d→Vec (r+1))
    (x:Vec d) (v:Fin (r+1)→Vec d) (dh:DifferentiableAt ℝ h (f x)) (df:DifferentiableAt ℂ f x) (da:DifferentiableAt ℂ a x):
    mixedBdry (h∘f) a b v x=scalarDz (fderiv ℝ h (f x))*hVolume (rowHead f a) x v*conj (hVolume b x v):=by
  unfold mixedBdry;rw [rowHead_volume f a df da v,Finset.mul_sum]
  congr 1;apply Finset.sum_congr rfl;intro j _;rw [scalar_comp_dZ _ _ _ _ dh df];ring

theorem radial_scalar_bound : ∃C:ℝ,0≤C ∧ ∀ε:ℝ,0<ε→∀z:ℂ,
    ‖scalarDz (fderiv ℝ (cRad ε) z)‖≤C/ε ∧ (z∉cutoffRing ε→scalarDz (fderiv ℝ (cRad ε) z)=0):=by
  obtain ⟨C,hC,bd⟩:=radialCut_uniform
  refine ⟨C,hC,fun ε ep z=>⟨?_,?_⟩⟩
  · unfold scalarDz
    rw [norm_div]
    have a:=bd ε ep z 1
    have b:=bd ε ep z Complex.I
    have t:=norm_sub_le (fderiv ℝ (cRad ε) z 1) (Complex.I*fderiv ℝ (cRad ε) z Complex.I)
    simp only [norm_mul,Complex.norm_I,one_mul,cRad_fderiv,Complex.norm_real] at t
    simp only [norm_one,Complex.norm_I,mul_one] at a b
    rw [cRad_fderiv,cRad_fderiv,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    linarith
  · intro out;simp [scalarDz,cRad_fderiv,radialCut_fderiv_outside ep z out]
end EAC.ResultI.Weighted15
end
