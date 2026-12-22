module
public import StrictRealizedOffWall16
public import WeightedRowGram15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
variable {p n:ℕ}
def lift (h:Vec p→ℝ)(x:Vec p):ℂ:=h x
def gradient (h:Vec p→ℝ)(x:Vec p):Vec p:=fun i=>dz i (lift h) x
def HermitianPair (M:Fin p→Fin p→Vec p→ℂ)(u v:Vec p→ℝ)(x:Vec p):ℝ:=
  (rowForm (fun i j=>M i j x) (gradient u x) (gradient v x)).re
def shellLevi (M:Fin p→Fin p→Vec p→ℂ)(v:Vec p→ℝ)(x:Vec p):ℝ:=
  (∑i,∑j,leviCoeff i j (lift v) x*M i j x).re
theorem bar_real (j:Fin p)(v:Vec p→ℝ):db j (lift v)=fun x=>conj (gradient v x j):=by
  funext x;change conj (dz j (fun y=>conj (v y:ℂ)) x)=_;simp [gradient,lift];rfl
theorem star_gradient_at (j:Fin p)(v:Vec p→ℝ){x:Vec p}(sv:ContDiffAt ℝ ∞ v x):
    ContDiffAt ℝ ∞ (db j (lift v)) x:=by
  rw [bar_real];apply Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x
  change ContDiffAt ℝ ∞ (dz j (lift v)) x
  rw [dz_wop];have ca:ContDiffAt ℝ ∞ (lift v) x:=Complex.ofRealCLM.contDiff.contDiffAt.comp x sv
  have dirc (w:Vec p):ContDiffAt ℝ ∞ (dir w (lift v)) x:=(ca.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((dirc _).add (contDiffAt_const.mul (dirc _))).div_const _
private theorem dz_local (j:Fin p){g h:Vec p→ℂ}{x:Vec p}(he:g=ᶠ[𝓝 x]h):dz j g x=dz j h x:=by
  rw [dz_eq,dz_eq];simp [StrictCone.dZ,he.fderiv_eq]
private theorem dz_zero_near (j:Fin p){g:Vec p→ℂ}{x:Vec p}(he:g=ᶠ[𝓝 x]0):dz j g x=0:=by
  rw [dz_local j he,dz_eq];simp [StrictCone.dZ]
theorem compact_stokes {μ:Measure (Vec (n+1))}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}
    (cl:∀j,RowClosed μ (fun i=>M i j))(li:∀i j,LocallyIntegrable (M i j) μ)
    (h v:Vec (n+1)→ℝ)(sm:ContDiff ℝ ∞ h)(hc:HasCompactSupport h)
    (sv:∀x∈tsupport h,ContDiffAt ℝ ∞ v x):
    (∫x,HermitianPair M h v x+h x*shellLevi M v x ∂μ)=0:=by
  let T:=fun (j:Fin (n+1))(x:Vec (n+1))=>(h x:ℂ)*db j (lift v) x
  have sh:Smooth (lift h):=Complex.ofRealCLM.contDiff.comp sm
  have outside {x:Vec (n+1)}(ho:x∉tsupport h):lift h=ᶠ[𝓝 x]0:=by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ho] with t ht;change (h t:ℂ)=0;rw [show h t=0 from ht,Complex.ofReal_zero]
  have tz j {x}(ho:x∉tsupport h):T j=ᶠ[𝓝 x]0:=by filter_upwards [outside ho] with t ht;change (h t:ℂ)*_=0;rw [show (h t:ℂ)=0 from ht,zero_mul]
  have st j:Smooth (T j):=by
    apply contDiff_iff_contDiffAt.mpr;intro x;by_cases hx:x∈tsupport h
    · exact sh.contDiffAt.mul (star_gradient_at j v (sv x hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (tz j hx)
  have ct j:HasCompactSupport (T j):=(hc.comp_left Complex.ofReal_zero).mul_right
  let Z:=fun (i j:Fin (n+1))(x:Vec (n+1))=>dz i (T j) x*M i j x
  have zi i j:Integrable (Z i j) μ:=(li i j).integrable_smul_left_of_hasCompactSupport (dz_smooth i (st j)).continuous (compact_dz i _ (ct j))
  have z:(∫x,∑i,∑j,Z i j x ∂μ)=0:=by
    simp_rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>zi i j)),integral_finsetSum _ (fun j _=>zi _ j)]
    rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro j _;exact cl j _ (st j) (ct j)
  have prod (i j x):dz i (T j) x=gradient h x i*conj (gradient v x j)+(h x:ℂ)*leviCoeff i j (lift v) x:=by
    by_cases hx:x∈tsupport h
    · rw [←show db j (lift v) x=conj (gradient v x j) from congrFun (bar_real ..) x]
      change dz i (fun y=>lift h y*db j (lift v) y) x=dz i (lift h) x*db j (lift v) x+lift h x*dz i (db j (lift v)) x
      rw [dz_eq,dz_eq,dz_eq];exact StrictCone.dZ_mul _ (sh.differentiable (by simp) _) ((star_gradient_at _ _ (sv _ hx)).differentiableAt (by simp))
    · rw [dz_zero_near _ (tz _ hx),show gradient h x i=0 from dz_zero_near _ (outside hx),image_eq_zero_of_notMem_tsupport hx];simp
  have eq x:(∑i,∑j,Z i j x).re=HermitianPair M h v x+h x*shellLevi M v x:=by
    simp only [HermitianPair,shellLevi,rowForm,Z,prod,add_mul,Finset.sum_add_distrib,Complex.add_re,mul_assoc,←Finset.mul_sum,Complex.re_ofReal_mul]
  have iz:Integrable (fun x=>∑i,∑j,Z i j x) μ:=integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>zi i j))
  simp_rw [←eq];change (∫x,RCLike.re ((fun x=>∑i,∑j,Z i j x) x) ∂μ)=0;rw [integral_re iz,z];rfl
end EAC.ResultI.Weighted15.Shell16
end
