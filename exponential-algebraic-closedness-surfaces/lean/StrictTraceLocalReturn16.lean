module
public import StrictMarkedTraceAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial MeasureTheory Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14 Return14 Toric16 Toric16.FiniteAtlas Toric16.General16
variable {d n:ℕ} {W:Set (Point n)} {D:Presentation (affine W) (d+1)}
abbrev E (d:ℕ):=Vec (d+1)
def pullFlux (P:Matrix (Fin (d+1)) (Fin n) ℂ) (c:Charts D) (e:ℝ):E d→ℂ:=
  testedFlux (markCut e (cutOrder c) (cutUnit c)) P (chartMonomial (order c) (units c))
theorem core_error (M:Model W (d+1)) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (no:¬OneFace W P) (c:Charts D):
    ∃K∈𝓝 (0:E d),IsCompact K ∧ K⊆closedBall 0 c.rad ∧
      ∀T⊆K,MeasurableSet T→(∀ᶠ e:ℝ in 𝓝[>] 0,IntegrableOn (pullFlux P c e) T) ∧
      Tendsto (fun e:ℝ=>∫x in T,‖pullFlux P c e x‖) (𝓝[>] 0) (𝓝 0):=by
  have center:0∈ball (0:E d) (2*c.rad):=mem_ball_self (by linarith [c.positive])
  obtain ⟨U,hu,op,est⟩:=absolute_mark_error P (order c) (units c)
    (fun i=>(c.unit_at _ _ center).1) (fun i=>(c.unit_at _ _ center).2) (no_face M c P no) (cutOrder c) (cutUnit c)
    (fun i=>(cutUnit_good c i center).1) (fun i=>(cutUnit_good c i center).2)
  obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp hu
  let t:=min (r/2) c.rad
  have small:closedBall (0:E d) t⊆U:=(closedBall_subset_ball (lt_of_le_of_lt (min_le_left ..) (half_lt_self rp))).trans inc
  exact ⟨_,closedBall_mem_nhds _ (lt_min (half_pos rp) c.positive),isCompact_closedBall _ _,closedBall_subset_closedBall (min_le_right ..),
    fun T incl=>est T (incl.trans small)⟩

def active (c:Charts D):Set (E d):={t|t∈ball 0 (2*c.rad) ∧ Torus t ∧ (fderiv ℂ (c.base D.projection) t).det≠0}
theorem base_analytic (c:Charts D) {t:E d} (ht:t∈ball 0 (2*c.rad)) (tor:Torus t):
    AnalyticAt ℂ (c.base D.projection) t:=(D.proj_an _).comp (c.orig_an _ ht (c.genuine t ht tor).1)
theorem jcont (c:Charts D) {t:E d} (ht:t∈ball 0 (2*c.rad)) (tor:Torus t):
    ContinuousAt (fun x=>(fderiv ℂ (c.base D.projection) x).det) t:=
  ContinuousLinearMap.continuous_det.continuousAt.comp (((base_analytic c ht tor).contDiffAt (n:=⊤)).continuousAt_fderiv (by simp))
theorem active_open (c:Charts D):IsOpen (active c):=by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact (tor_near c ht.1 ht.2.1).and ((jcont c ht.1 ht.2.1).eventually_ne ht.2.2) |>.mono
    (fun _ h=>⟨h.1.1,h.1.2,h.2⟩)

theorem flux_cont (c:Charts D) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (e:ℝ) {t:E d} (ht:t∈active c):ContinuousAt (pullFlux P c e) t:=by
  let g:=chartMonomial (order c) (units c)
  have ag (i):AnalyticAt ℂ (g i) t:=chartMonomial_analytic _ _ t ht.2.1 (fun k=>(c.unit_at _ _ ht.1).1) i
  have ng (i):g i t≠0:=mul_ne_zero (c.unit_at _ _ ht.1).2 (mon_torus _ ht.2.1 i)
  let φ:=markCut e (cutOrder c) (cutUnit c)
  have cut:ContDiffAt ℝ 1 φ t:=(wholeCut_c1 e).contDiffAt.comp t
    (contDiffAt_pi.mpr fun i=>((chartMonomial_analytic _ _ t ht.2.1 (fun k=>(cutUnit_good c k ht.1).1) i).contDiffAt (n:=1)).restrict_scalars ℝ)
  have der:=cut.continuousAt_fderiv (by simp)
  have dc(j):ContinuousAt (fun y=>dZ φ y (axis j)) t:=((der.clm_apply continuousAt_const).sub (continuousAt_const.mul (der.clm_apply continuousAt_const))).div_const _
  have cf(j):ContinuousAt (cofactorFlux P g axis j) t:=(analytic_cofactor_flux P g axis j t ag ng).continuousAt
  change ContinuousAt (fun y=>∑j,(-1:ℂ)^j.val*dZ φ y (axis j)*cofactorFlux P g axis j y) t
  fun_prop (disch := assumption)

theorem pullFlux_value (c:Charts D) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (e:ℝ) (ep:0<e) {t:E d}
    (ht:t∈active c) (good:c.base D.projection t∈unramified D.L):
    let π:=c.base D.projection
    let r:=D.root (c.orig t)
    let z:=coordsAlong D.Z (rootSheet D.p (π t) r)
    pullFlux P c e t=(‖(fderiv ℂ π t).det‖^2:ℝ)*testedFlux (baseCut D.L e) P z (π t):=by
  dsimp only
  let π:=c.base D.projection
  let z:=coordsAlong D.Z (rootSheet D.p (π t) (D.root (c.orig t)))
  have near:=tor_near c ht.1 ht.2.1
  have mem:∀ᶠ y in 𝓝 t,c.orig y∈affine W:=near.mono fun y hy=>tmem (c.genuine y hy.1 hy.2).2
  obtain ⟨_,az,eq⟩:=presentation_germ D c.orig t (c.orig_an t ht.1 (c.genuine t ht.1 ht.2.1).1) mem good.1
  have ec:markCut e (cutOrder c) (cutUnit c)=ᶠ[𝓝 t] (baseCut D.L e ∘ π):=
    near.mono fun y hy=>(congrArg (wholeCut e) (mark_eq c hy.1 hy.2)).symm
  have eg (i):chartMonomial (order c) (units c) i=ᶠ[𝓝 t] z i ∘ π:=by
    filter_upwards [near,eq i] with y hy ey;exact (cx_eq c hy.1 hy.2 i).symm.trans ey
  have dz (j):dZ (markCut e (cutOrder c) (cutUnit c)) t (axis j)=dZ (baseCut D.L e ∘ π) t (axis j):=by rw [dZ,dZ,ec.fderiv_eq]
  have change':pullFlux P c e t=testedFlux (baseCut D.L e ∘ π) P (fun i=>z i ∘ π) t:=by
    unfold pullFlux testedFlux;apply Finset.sum_congr rfl;intro j _;rw [dz,cof_germ P eg axis j]
  exact change'.trans (testedFlux_change _ P z π t ((base_cut_test D.L ep).1.differentiable (by simp) _) (fun i=>(az i).differentiableAt)
    (base_analytic c ht.1 ht.2.1).differentiableAt)
end EAC.ResultI.StrictCone.Trace16
end
