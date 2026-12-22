module
public import WeightedCycleClosed15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n:ℕ}
def dir (v:Vec n) (f:Vec n→ℂ) (x:Vec n):ℂ:=fderiv ℝ f x v
def wop (s:ℂ) (v:Vec n) (f:Vec n→ℂ) (x:Vec n):ℂ:=(dir v f x+s*dir (Complex.I • v) f x)/2

theorem dir_smooth (v:Vec n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (dir v f):=
  (sm.fderiv_right (by simp)).clm_apply contDiff_const
theorem wop_smooth (s:ℂ) (v:Vec n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (wop s v f):=
  ((dir_smooth v sm).add (contDiff_const.mul (dir_smooth _ sm))).div_const _

theorem dir_commute (v w:Vec n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f) (x:Vec n):dir v (dir w f) x=dir w (dir v f) x:=by
  have df:DifferentiableAt ℝ (fderiv ℝ f) x:=((sm.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) _
  have d (u v:Vec n):dir u (dir v f) x=fderiv ℝ (fderiv ℝ f) x u v:=by
    unfold dir
    exact congrArg (fun L:Vec n→L[ℝ]ℂ=>L u) (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x df.hasFDerivAt).fderiv)
  rw [d,d];exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem dir_wop (s:ℂ) (v w:Vec n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f) (x:Vec n):
    dir v (wop s w f) x=(dir v (dir w f) x+s*dir v (dir (Complex.I • w) f) x)/2:=by
  have d (u:Vec n):DifferentiableAt ℝ (dir u f) x:=(dir_smooth u sm).differentiable (by simp) x
  have df:=((d w).hasFDerivAt.add ((d (Complex.I • w)).hasFDerivAt.const_mul s)).const_mul (2:ℂ)⁻¹
  have eq:wop s w f=fun y=>(2:ℂ)⁻¹*(dir w f y+s*dir (Complex.I • w) f y):=by funext y;rw [wop,div_eq_inv_mul]
  rw [dir,eq];have h:=congrArg (fun L:Vec n→L[ℝ]ℂ=>L v) df.fderiv
  simp only [Pi.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul] at h
  exact h.trans (by rw [div_eq_inv_mul];rfl)

theorem wop_commute (s t:ℂ) (v w:Vec n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):
    wop s v (wop t w f)=wop t w (wop s v f):=by
  funext x;unfold wop
  change (dir v (wop t w f) x+s*dir (Complex.I • v) (wop t w f) x)/2=(dir w (wop s v f) x+t*dir (Complex.I • w) (wop s v f) x)/2
  simp only [dir_wop _ _ _ sm];rw [dir_commute v w sm,dir_commute v (Complex.I • w) sm,dir_commute (Complex.I • v) w sm,dir_commute (Complex.I • v) (Complex.I • w) sm];ring

theorem dz_wop (j:Fin n) (f:Vec n→ℂ):dz j f=wop (-Complex.I) (axis j) f:=by
  funext x;rw [dz_eq];unfold StrictCone.dZ wop dir;ring
theorem db_wop (j:Fin n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):db j f=wop Complex.I (axis j) f:=by
  funext x;rw [db,dz_eq];unfold StrictCone.dZ wop dir
  rw [show fderiv ℝ (fun y=>conj (f y)) x=Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x) from (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x ((sm.differentiable (by simp)) x).hasFDerivAt).fderiv]
  simp [map_sub,map_mul,show (starRingEnd ℂ) 2=2 by exact (map_ofNat (starRingEnd ℂ) 2)]

theorem dz_smooth (j:Fin n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (dz j f):=dz_wop j f ▸ wop_smooth _ _ sm
theorem db_smooth (j:Fin n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (db j f):=db_wop j sm ▸ wop_smooth _ _ sm

theorem dzdz_comm (i j:Fin n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):dz i (dz j f)=dz j (dz i f):=by
  simp only [dz_wop];apply wop_commute _ _ _ _ sm
theorem dbdb_comm (i j:Fin n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):db i (db j f)=db j (db i f):=by
  rw [db_wop i (db_smooth _ sm),db_wop j (db_smooth _ sm),db_wop i sm,db_wop j sm];apply wop_commute _ _ _ _ sm
theorem dzdb_comm (i j:Fin n) {f:Vec n→ℂ} (sm:ContDiff ℝ ∞ f):dz i (db j f)=db j (dz i f):=by
  rw [db_wop j (dz_smooth _ sm),db_wop j sm,dz_wop,dz_wop];apply wop_commute _ _ _ _ sm

end EAC.ResultI.Weighted15
end
