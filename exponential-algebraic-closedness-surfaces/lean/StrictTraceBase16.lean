module
public import StrictTraceError16
public import StrictNormalizedCharts15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
variable {d m:ℕ}
def baseMarks (L:Normal14.BP d) (x:Vec d):Vec ((d+d)+1):=
  Fin.cons (MvPolynomial.eval x L) (Fin.append x (fun j=>(x j)⁻¹))
def baseCut (L:Normal14.BP d) (e:ℝ) (x:Vec d):ℂ:=wholeCut e (baseMarks L x)
def unramified (L:Normal14.BP d):Set (Vec d):={x|MvPolynomial.eval x L ≠ 0 ∧ Torus x}
theorem marks_poly (L:Normal14.BP d) (x:Vec d):baseMarks L x 0=MvPolynomial.eval x L:=rfl
theorem marks_coord (L:Normal14.BP d) (x:Vec d) (i:Fin d):baseMarks L x (i.castAdd d).succ=x i:=by
  simp [baseMarks]
theorem marks_inv (L:Normal14.BP d) (x:Vec d) (i:Fin d):baseMarks L x (i.natAdd d).succ=(x i)⁻¹:=by
  simp only [baseMarks,Fin.cons_succ,Fin.append_right]
theorem baseMarks_analytic (L:Normal14.BP d) (x:Vec d) (tx:Torus x):AnalyticAt ℂ (baseMarks L) x:=by
  apply analyticAt_pi_iff.mpr
  intro k
  cases k using Fin.cases with
  | zero=>exact polynomial_analytic L x
  | succ i=>
    cases i using Fin.addCases with
    | left i=>simp only [marks_coord];exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) i).analyticAt _
    | right i=>simp only [marks_inv];exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) i).analyticAt _).inv (tx i)

theorem mark_zero (x:Vec m) {e:ℝ} (ep:0<e) (i:Fin m) (low:‖x i‖≤e):wholeCut e x=0:=by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change ((radialCut e _:ℝ):ℂ)=0;rw [radialCut_low ep _ low,Complex.ofReal_zero]

theorem cut_supported (L:Normal14.BP d) {e:ℝ} (ep:0<e):
    tsupport (baseCut L e) ⊆ unramified L:=by
  intro x hx
  constructor
  · intro z
    apply (not_not_intro hx)
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have c:ContinuousAt (fun y=>‖MvPolynomial.eval y L‖) x:=(polynomial_analytic L x).continuousAt.norm
    filter_upwards [c.eventually_lt continuousAt_const (by simpa [z] using ep)] with y hy
    exact mark_zero _ ep 0 (by simpa only [marks_poly] using hy.le)
  · intro i z
    apply (not_not_intro hx)
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [(continuous_apply i).norm.continuousAt.eventually_lt continuousAt_const
      (show ‖x i‖<e by simpa [z] using ep)] with y hy
    exact mark_zero _ ep (i.castAdd d).succ (by simpa only [marks_coord] using hy.le)

theorem base_cut_test (L:Normal14.BP d) {e:ℝ} (ep:0<e):
    ContDiff ℝ 1 (baseCut L e) ∧ HasCompactSupport (baseCut L e) ∧
    tsupport (baseCut L e) ⊆ unramified L ∧ ∀x,0≤(baseCut L e x).re ∧ ‖baseCut L e x‖≤1:=by
  have sub:=cut_supported L ep
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x=>?_),(isCompact_closedBall (0:Vec d) e⁻¹).of_isClosed_subset (isClosed_tsupport _) ?_,sub,?_⟩
  · by_cases hx:x∈tsupport (baseCut L e)
    · exact (wholeCut_c1 e).contDiffAt.comp x (((baseMarks_analytic L x (sub hx).2).contDiffAt (n:=1)).restrict_scalars ℝ)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr ep.le)).mpr
    intro i
    by_contra! large
    apply hx
    apply mark_zero _ ep (i.natAdd d).succ
    rw [marks_inv,norm_inv]
    exact (inv_le_comm₀ ((inv_pos.mpr ep).trans large) ep).mpr large.le
  · intro x
    have eq:baseCut L e x = ((∏i,radialCut e (baseMarks L x i):ℝ):ℂ):=by
      simp only [baseCut,wholeCut,cRad,Complex.ofReal_prod]
    exact ⟨eq ▸ (show 0≤(∏i,radialCut e (baseMarks L x i):ℝ) from Finset.prod_nonneg fun i _=>(radialCut_bounds ..).1),wholeCut_norm_le ..⟩

theorem cut_eventually_one (L:Normal14.BP d) {x:Vec d} (hx:x∈unramified L):
    ∀ᶠ e:ℝ in 𝓝[>] 0,baseCut L e=ᶠ[𝓝 x] fun _=>1:=by
  apply mark_eventually_flat (fun i y=>baseMarks L y i)
  · intro i;cases i using Fin.cases with
    | zero=>exact hx.1
    | succ j=>
      cases j using Fin.addCases with
      | left j=>simpa only [marks_coord] using hx.2 j
      | right j=>rw [marks_inv];exact inv_ne_zero (hx.2 j)
  · intro i;exact (continuousAt_pi.mp (baseMarks_analytic L x hx.2).continuousAt) i
end EAC.ResultI.StrictCone.Trace16
end
