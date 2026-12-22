module
public import WeightedSimpleProjectionLimit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem integrable_limit {H χ:Plane→ℝ}{T:Set Plane}(op:IsOpen T)(ch:ContinuousOn H T)
    (ss:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(s:tsupport χ⊆T)(v:Plane):
    Integrable (fun p=>H p*curveLevi χ p v):=by
  have ⟨lc,lh⟩:=curvature_test ss hc v
  have cont:Continuous (fun p=>H p*curveLevi χ p v):=by
    apply continuous_iff_continuousAt.mpr;intro p
    by_cases h:p∈T
    · exact ((ch p h).continuousAt (op.mem_nhds h)).mul lc.continuousAt
    · have eq:(fun p=>H p*curveLevi χ p v)=ᶠ[𝓝 p] (fun _=>0):=by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (show p∉tsupport χ from fun k=>h (s k))] with p np
        simp [levi_off np v]
      exact continuousAt_const.congr_of_eventuallyEq eq
  exact cont.integrable_of_hasCompactSupport (lh.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
theorem add_levi {χ ψ:Plane→ℝ}(ch:ContDiff ℝ 2 χ)(ph:ContDiff ℝ 2 ψ)(p v:Plane):
    curveLevi (χ+ψ) p v=curveLevi χ p v+curveLevi ψ p v:=by
  let f:Fin 2→Plane→ℝ:=![χ,ψ]
  have ff(i):ContDiff ℝ 2 (f i):=by fin_cases i;exact ch;exact ph
  simpa only [Fin.sum_univ_two,f,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Pi.add_def] using curveLevi_sum f ff p v
theorem signed_from_positive {F:ℝ→Plane→ℂ}{U T:Set Plane}(B:(Y:ℝ)→PatchBank (F Y) (regularCurve (F Y) U))
    (D:ℝ→ℝ)(H:Plane→ℝ)(c:ℂ)(v:Fin 2→ℝ){s:ℝ}(sp:0<s)(op:IsOpen T)(inc:closedBall (planeCenter v) (3*s)⊆T)(ch:ContinuousOn H T)
    (weak:∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀p,0≤χ p)→tsupport χ⊆closedBall (planeCenter v) (3*s)→WeakRead B D H c χ)
    {χ:Plane→ℝ}(ss:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(su:tsupport χ⊆closedBall (planeCenter v) s):
    WeakRead B D H c χ:=by
  let g:=enclosingTest v s sp
  obtain ⟨K,bd⟩:=hc.exists_bound_of_continuous ss.continuous
  have kp:0≤K:=(norm_nonneg _).trans (bd (0:Plane))
  let ψ:=fun p:Plane=>K*g p
  have cs:ContDiff ℝ 2 ψ:=contDiff_const.mul g.contDiff
  have cp:HasCompactSupport ψ:=g.hasCompactSupport.mul_left
  have nn(p):0≤ψ p:=mul_nonneg kp g.nonneg
  have ps:tsupport ψ⊆closedBall (planeCenter v) (3*s):=tsupport_mul_subset_right.trans (by rw [g.tsupport_eq];rfl)
  have χs:=su.trans (closedBall_subset_closedBall (by linarith:s≤3*s))
  have fs:tsupport (χ+ψ)⊆closedBall (planeCenter v) (3*s):=(tsupport_binop_subset (·+·) (zero_add (0:ℝ)) χ ψ).trans (union_subset χs ps)
  have fn(p):0≤(χ+ψ) p:=by
    by_cases m:p∈tsupport χ
    · have one:g p=1:=g.one_of_mem_closedBall (closedBall_subset_closedBall (by change s≤2*s;linarith) (su m))
      change 0≤χ p+K*g p;rw [one,mul_one];have b:=bd p;rw [Real.norm_eq_abs] at b;linarith [(abs_le.mp b).1]
    · simp only [Pi.add_apply,image_eq_zero_of_notMem_tsupport m,zero_add];exact nn p
  have one:=weak (χ+ψ) (ss.add cs) (hc.add cp) fn fs
  have two:=weak _ cs cp nn ps
  have sep(Y)(a:Integrable (fun x=>(χ+ψ) ((B Y).point x)*‖read c ((B Y).vel x)‖^2) (B Y).paramVolume)
      (b:Integrable (fun x=>ψ ((B Y).point x)*‖read c ((B Y).vel x)‖^2) (B Y).paramVolume):
      Integrable (fun x=>χ ((B Y).point x)*‖read c ((B Y).vel x)‖^2) (B Y).paramVolume ∧
      projectedRead (B Y) c (χ+ψ)-projectedRead (B Y) c ψ=projectedRead (B Y) c χ:=by
    have sub:=a.sub b
    have eq: (fun x=>(χ+ψ) ((B Y).point x)*‖read c ((B Y).vel x)‖^2-ψ ((B Y).point x)*‖read c ((B Y).vel x)‖^2)=
      (fun x=>χ ((B Y).point x)*‖read c ((B Y).vel x)‖^2):=by funext x;simp only [Pi.add_apply,add_mul,add_sub_cancel_right]
    exact ⟨eq ▸ sub,by unfold projectedRead;rw [←integral_sub a b,eq]⟩
  have fseq:=one.1.and two.1
  refine ⟨fseq.mono fun Y q=>(sep Y q.1 q.2).1,?_⟩
  have join:=one.2.sub two.2
  have eq:limitAct H c (χ+ψ)-limitAct H c ψ=limitAct H c χ:=by
    have iχ:=integrable_limit op ch ss hc (χs.trans inc) (-c,1)
    have iψ:=integrable_limit op ch cs cp (ps.trans inc) (-c,1)
    unfold limitAct;simp only [add_levi ss cs,mul_add,integral_add iχ iψ];ring
  rw [eq] at join
  apply join.congr';filter_upwards [fseq] with Y q
  change _ / _ - _ / _ = _
  rw [←sub_div,(sep Y q.1 q.2).2]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
