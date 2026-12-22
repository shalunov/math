module
public import StrictPrintedOldPlaces16
public import StrictQuantifiedLevelGraph16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone Block16
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem physical_old_disc (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F)
    (t:ℂ)(x:ℂ→Vec n){O:Set ℂ}(op:IsOpen O)(zero:(0:ℂ)∈O)(an:AnalyticOnNhd ℂ x O)
    (on:∀s∈O,x s∈addClosure V ∧ L.live (EAC.graph (x s)) ∧ L.vanishes (EAC.graph (x s))):
    ∃p:OldArc (addRead q A) (mulRead q A),p.clock=t ∧∀s∈O,
      (∀j,p.η s (oldSlot q A j)=signals (EAC.graph (x s)) (labels A j)) ∧
      (∀c:OldRing q A,AnalyticAt ℂ (fun z=>p.η z c) s):=by
  classical
  have has(s:ℂ)(hs:s∈O):∃η:OldRing q A→ₐ[ℂ]ℂ,∀j,η (oldSlot q A j)=signals (EAC.graph (x s)) (labels A j):=
    printed_old_place hq hc A L _ (expo_torus _) (on s hs).1 (on s hs).2.1 (on s hs).2.2
  let η(s:ℂ):OldRing q A→ₐ[ℂ]ℂ:=if h:s∈O then (has s h).choose else (has 0 zero).choose
  have slot(s:ℂ)(h:s∈O)(j):η s (oldSlot q A j)=signals (EAC.graph (x s)) (labels A j):=by
    simpa only [η,dif_pos h] using (has s h).choose_spec j
  have sur:Function.Surjective (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)):=by
    rw [←AlgHom.range_eq_top,←Algebra.adjoin_range_eq_range_aeval,oldSlot_generates]
  have hol(s:ℂ)(h:s∈O)(c:OldRing q A):AnalyticAt ℂ (fun z=>η z c) s:=by
    obtain ⟨P,rfl⟩:=sur c
    have a:=an s h
    have eg:AnalyticAt ℂ (fun z=>EAC.expo (x z)) s:=analyticAt_pi_iff.mpr (fun i=>((analyticAt_pi_iff.mp a) i).cexp)
    have sl(j:Slots n k):AnalyticAt ℂ (fun z=>signals (EAC.graph (x z)) (labels A j)) s:=
      analytic_signal (a.prod eg) (expo_torus _) (labels A j)
    apply (analytic_eval_family (f:=fun z=>signals (EAC.graph (x z))∘labels A) sl P).congr
    filter_upwards [op.mem_nhds h] with y hy
    rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact congrArg (fun f=>MvPolynomial.eval f P) (funext (slot y hy)).symm
  refine ⟨⟨η,hol 0 zero,t,?_⟩,rfl,fun s hs=>⟨slot s hs,hol s hs⟩⟩
  intro j;apply arc_log
  have e(s:ℂ)(hs:s∈O):η s (mulRead q A j)*Complex.exp (-(η s (addRead q A j)))=1:=by
    rw [mulRead,addRead,slot s hs,slot s hs]
    change chi (A j) (expo (x s))*Complex.exp (-(lin (A j) (x s)))=1
    rw [chi_expo,←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  filter_upwards [op.mem_nhds zero] with y hy;exact (e y hy).trans (e 0 zero).symm
end EAC.ResultI.Weighted15.Leaf16.Spread
end
