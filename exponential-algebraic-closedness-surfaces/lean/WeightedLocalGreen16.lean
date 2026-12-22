module
public import WeightedGlobalPhysicalCut16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem line_green {χ g:ℂ→ℝ}(sc:ContDiff ℝ 2 χ)(cs:HasCompactSupport χ)
    (cs2:∀z∈tsupport χ,ContDiffAt ℝ 2 g z):
    Integrable (fun z=>testLap χ z*g z) ∧ Integrable (fun z=>χ z*testLap g z) ∧
    (∫z,testLap χ z*g z)=∫z,χ z*testLap g z:=by
  have dc(v):ContDiff ℝ 1 (dir χ v):=(sc.contDiff_fderiv_apply (m:=1) (by decide)).comp (contDiff_id.prodMk contDiff_const)
  have dg(v)(z)(zm:z∈tsupport χ):ContDiffAt ℝ 1 (dir g v) z:=by
    exact ((cs2 z zm).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have one(v):=test_by_parts (dc v) (cs.fderiv_apply ℝ v) (u:=g) (fun z hz=>(cs2 z (tsupport_fderiv_apply_subset ℝ v hz)).of_le (by decide)) v
  have two(v):=test_by_parts (sc.of_le (by decide)) cs (dg v) v
  have res(v):(∫z,dir (dir χ v) v z*g z)=∫z,χ z*dir (dir g v) v z:=by rw [(one v).2.2,(two v).2.2,neg_neg]
  simp only [testLap,add_mul,mul_add]
  exact ⟨(one 1).1.add (one I).1,(two 1).2.1.add (two I).2.1,by rw [integral_add (one 1).1 (one I).1,integral_add (two 1).2.1 (two I).2.1,res,res]⟩
variable {F:PhysPlane→ℂ}{p:PhysPlane}{S:Set PhysPlane}
def pairLevi (u χ:PhysPlane→ℝ)(q v:PhysPlane):ℝ:=u q*curveLevi χ q v
def Green (B:PatchBank F S)(u χ:PhysPlane→ℝ):Prop:=
  Integrable (B.readL (pairLevi u χ)) B.paramVolume ∧ Integrable (B.readL (pairLevi χ u)) B.paramVolume ∧
  (∫x,B.readL (pairLevi u χ) x ∂B.paramVolume)=∫x,B.readL (pairLevi χ u) x ∂B.paramVolume
theorem local_green (A:FullPointNormalization F p)(B:PatchBank F S)(all:allRegular F S p)(u:PhysPlane→ℝ)(uc:ContDiff ℝ 2 u):
    ∃O:Set PhysPlane,IsOpen O∧p∈O∧∀χ:PhysPlane→ℝ,ContDiff ℝ 2 χ→tsupport χ⊆O→Green B u χ:=by
  obtain ⟨C⟩:=test_collar A (analyticAt_const (v:=(0:ℂ)) (x:=p))
  obtain ⟨O,oo,om,co,j⟩:=local_signed_join A B all C
  refine ⟨O,oo,om,?_⟩;intro χ sc sup
  have s':tsupport χ⊆C.O:=sup.trans co
  have s:support χ⊆C.O:=(subset_tsupport χ).trans s'
  have pl(i):=line_green (C.pull sc s i).1 (C.pull sc s i).2.1 (g:=u∘A.branch i) (fun z hz=>uc.contDiffAt.comp z (((A.analytic_br i z (C.sub i (ball_subset_closedBall ((C.pull sc s i).2.2 hz)))).contDiffAt (n:=2)).restrict_scalars ℝ))
  have e(i)(z):testLap (χ∘A.branch i) z*(u∘A.branch i) z=pairLevi u χ (A.branch i z) (deriv (A.branch i) z):=by
    by_cases zm:z∈A.D i
    · rw [testLap_curve (A.analytic_br i z zm) sc];exact mul_comm _ _
    · have out:z∉tsupport (χ∘A.branch i):=fun m=>zm (C.sub i (ball_subset_closedBall ((C.pull sc s i).2.2 m)))
      have bo:A.branch i z∉tsupport χ:=fun h=>zm (C.sub i (by rw [mem_closedBall,dist_zero_right];exact ((C.lift i z (s' h)).trans (half_lt_self (C.pos i))).le))
      simp [pairLevi,levi_off bo,lap_off out]
  have h(i)(z):(χ∘A.branch i) z*testLap (u∘A.branch i) z=pairLevi χ u (A.branch i z) (deriv (A.branch i) z):=by
    by_cases zm:z∈A.D i
    · rw [testLap_curve (A.analytic_br i z zm) uc];rfl
    · have no:χ (A.branch i z)=0:=by
        by_contra nz;exact zm (C.sub i (by rw [mem_closedBall,dist_zero_right];exact ((C.lift i z (s nz)).trans (half_lt_self (C.pos i))).le))
      simp [comp_def,pairLevi,no]
  have mk(v w:PhysPlane→ℝ)(vc:ContDiff ℝ 2 v)(wc:ContDiff ℝ 2 w):AEStronglyMeasurable (B.readL (pairLevi v w)) B.paramVolume:=
    B.meas_physical ((vc.continuous.measurable.comp measurable_fst).mul (levi_meas wc))
  have L:=j (pairLevi u χ) (mul_weight (levi_weight χ) u) (fun q o v=>by simp [pairLevi,levi_off (show q∉tsupport χ from fun z=>o (sup z))]) (mk _ _ uc sc) (fun i=>(pl i).1.congr (ae_of_all _ (e i)))
  have H:=j (pairLevi χ u) (mul_weight (levi_weight u) χ) (fun q o v=>by simp [pairLevi,image_eq_zero_of_notMem_tsupport (show q∉tsupport χ from fun z=>o (sup z))]) (mk _ _ sc uc) (fun i=>(pl i).2.1.congr (ae_of_all _ (h i)))
  refine ⟨L.1,H.1,?_⟩;rw [L.2,H.2];apply Finset.sum_congr rfl;intro i _
  simpa only [funext (e i),funext (h i)] using (pl i).2.2
end EAC.ResultI.Weighted15.Divisor16
end
