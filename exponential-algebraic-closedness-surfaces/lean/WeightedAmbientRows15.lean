module
public import WeightedIntrinsicFinite15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (dZ axis)
variable {d n r:ℕ}

def partialDz (L:Vec n→L[ℝ]ℂ) (j:Fin n):ℂ:=scalarDz (L.comp (ContinuousLinearMap.single ℝ (fun _:Fin n=>ℂ) j))

theorem vectorDz (L:Vec n→L[ℝ]ℂ) (v:Vec n):
    (L v-Complex.I*L (Complex.I • v))/2=∑j,partialDz L j*v j:=by
  let J:=ContinuousLinearMap.single ℝ (fun _:Fin n=>ℂ)
  have de (w:Vec n):L w=∑j,L (J j (w j)):=by
    rw [←_root_.map_sum];apply congrArg L
    change w=∑j,Pi.single j (w j)
    exact (Finset.univ_sum_single w).symm
  rw [de v,de (Complex.I • v),Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl;intro j _
  exact scalarDz_rule (L.comp (J j)) _

theorem compose_vectorDz (ψ:Vec n→ℂ) (g:Vec d→Vec n) (x v:Vec d)
    (ds:DifferentiableAt ℝ ψ (g x)) (dg:DifferentiableAt ℂ g x):
    dZ (ψ∘g) x v=∑j,partialDz (fderiv ℝ ψ (g x)) j*fderiv ℂ g x v j:=by
  rw [dZ,(ds.hasFDerivAt.comp x (dg.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change (_-Complex.I*(fderiv ℝ ψ (g x)) (fderiv ℂ g x (Complex.I • v)))/2=_
  rw [map_smul];exact vectorDz (fderiv ℝ ψ (g x)) (fderiv ℂ g x v)

theorem partial_bound (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (hs:HasCompactSupport ψ):
    ∃C:ℝ,0≤C ∧ ∀j x,‖partialDz (fderiv ℝ ψ x) j‖≤C:=by
  let K:=tsupport ψ
  obtain ⟨B,bd⟩:=hs.exists_bound_of_continuousOn (sm.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max 0 B,le_max_left ..,fun j x=>?_⟩
  by_cases h:x∈K
  · let L:=(fderiv ℝ ψ x).comp (ContinuousLinearMap.single ℝ (fun _:Fin n=>ℂ) j)
    have b:‖L‖≤max 0 B:=by
      exact ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_single_le_one ..))).trans ((bd x h).trans (le_max_right ..))
    have a:‖L 1‖≤max 0 B:=by simpa using (L.le_opNorm 1).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    have c:‖L Complex.I‖≤max 0 B:=by simpa using (L.le_opNorm Complex.I).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    change ‖(L 1-Complex.I*L Complex.I)/2‖≤_
    rw [norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    have t:=norm_sub_le (L 1) (Complex.I*L Complex.I)
    simp only [norm_mul,Complex.norm_I,one_mul] at t;linarith
  · rw [fderiv_of_notMem_tsupport ℝ h];simp [partialDz,scalarDz]

theorem graphBdry_expand (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (p:Fin r→MvPolynomial (Fin n) ℂ)
    (q:Fin (r+1)→MvPolynomial (Fin n) ℂ) (g:Vec (r+1)→Vec n) (x:Vec (r+1)) (ag:AnalyticAt ℂ g x):
    graphBdry ψ p q g x=∑j,partialDz (fderiv ℝ ψ (g x)) j*
      (fderiv ℂ (projected (Fin.cons (X j) p) g) x).det*conj (fderiv ℂ (projected q g) x).det:=by
  let a:=projected p g
  have da:DifferentiableAt ℂ a x:=(projected_analytic p ag).differentiableAt
  let f:=fun j (y:Vec (r+1))=>g y j
  have df (j):DifferentiableAt ℂ (f j) x:=(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).differentiableAt.comp x ag.differentiableAt
  have der j (v:Vec (r+1)):fderiv ℂ (f j) x v=fderiv ℂ g x v j:=by
    have h:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).hasFDerivAt.comp x ag.differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun L:Vec (r+1)→L[ℂ]ℂ=>L v) h
  have ev j:(fderiv ℂ (projected (Fin.cons (X j) p) g) x).det=∑i,(-1:ℂ)^i.val*fderiv ℂ g x (axis i) j*hVolume a x (i.removeNth axis):=by
    rw [←hVolume_axis,projected_cons];simp only [eval_X];change hVolume (rowHead (f j) a) x axis=_
    rw [rowHead_volume _ _ (df j) da];simp_rw [der]
  simp only [graphBdry,mixedBdry,hVolume_axis,compose_vectorDz _ _ _ _ (sm.differentiable one_ne_zero _) ag.differentiableAt,ev]
  rw [←Finset.sum_mul];congr 1
  simp only [Finset.mul_sum,Finset.sum_mul];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _;ring
end EAC.ResultI.Weighted15
end
