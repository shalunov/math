module
public import StrictFastFourPrice16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan StrictCone StrictCone.Freeze15 Block16
variable {n:ℕ}{V:Set (Point n)}
theorem positive_mixed_source (w:WeightedContact V){v:Fin 2→ℝ}(vb:v∈w.box){r:ℝ}(rp:0<r)
    (ib:closedBall (imagCenter v) (8*r)⊆w.O)(c:ℂ):
    letI:Nonempty (Fin w.P.m):=⟨w.i⟩;letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
    ∃χ:Plane→ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧(∀x,0≤χ x)∧(∀x,χ x≤1)∧tsupport χ⊆closedBall (planeCenter v) (r/2) ∧
    ∃a:ℝ,0<a ∧ ∀ᶠτ:ℝ in 𝓝[>]0,∃Q:Plane→ℝ,ContDiff ℝ ∞ Q ∧
      (∀x∈closedBall (planeCenter v) (r/2),|Q x-principalHeight w w.Q.row x|≤τ*Real.log w.Q.m) ∧
      a≤∑j:Fin 4,∫x:Plane,principalHeight w w.P.row x*curveLevi (fun z=>Q z*coeff c χ z j) x (-(steps c j),1):=by
  classical
  letI:Nonempty (Fin w.P.m):=⟨w.i⟩;letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
  let C:=planeCenter v;let K:=closedBall C (r/2);let W:=closedBall C (2*r)
  have kc:IsCompact K:=isCompact_closedBall ..;have wc:IsCompact W:=isCompact_closedBall ..
  have kw:K⊆W:=closedBall_subset_closedBall (by linarith)
  have inO:∀x∈W,pairVec x∈w.O:=by
    intro x hx;apply ib
    have hdist:dist (pairVec x) (imagCenter v)=dist x C:=by rw [←pairVec_center v,pair_dist_eq]
    rw [mem_closedBall,hdist];exact (show dist x C≤2*r from hx).trans (by linarith)
  let hs:=principalHeight w w.P.row;let hq:=principalHeight w w.Q.row
  let lp:=Real.log w.P.m;let lq:=Real.log w.Q.m
  have np:0≤lp:=Real.log_nonneg (by exact_mod_cast (show 1≤w.P.m from Nat.zero_lt_of_lt w.i.isLt))
  have nq:0≤lq:=Real.log_nonneg (by exact_mod_cast (show 1≤w.Q.m from Nat.zero_lt_of_lt w.l.isLt))
  have hc:ContinuousOn hs W:=fun x hx=>(principal_continuous w w.P.row (inO x hx)).continuousWithinAt
  obtain ⟨χ,cs,cc,cn,cu,sk,p,q,sm,bound,a,ap,gain⟩:=smooth_actual_gain w vb rp ib c
  simp only [Fintype.card_fin] at bound
  obtain ⟨h,hp,hb⟩:=compact_max wc hs hc
  let κ:ContDiffBump C:=⟨r/2,r,by positivity,by linarith⟩
  have ks:tsupport (κ:Plane→ℝ)⊆W:=by rw [κ.tsupport_eq];apply closedBall_subset_closedBall;change r≤2*r;linarith
  have cap(j:Fin 4):∃D≥0,∀ε>0,ε≤1→(∫x in K,|curveLevi (p ε) x (-(steps c j),1)|)≤D:=by
    obtain ⟨D,dp,bud⟩:=local_curvature_budget κ κ.contDiff κ.hasCompactSupport (fun _=>κ.nonneg) (-(steps c j),1) kc.measurableSet (fun x hx=>(κ.one_of_mem_closedBall hx).ge) (h+lp) (add_nonneg hp np)
    refine ⟨D,dp,?_⟩;intro ε ep e1;apply bud _ (sm ε).1
    · intro x hx
      have dd:|p ε x-hs x|≤ε*lp:=(bound ε ep x (ks hx)).1
      calc |p ε x|≤|p ε x-hs x|+|hs x|:=by simpa only [sub_add_cancel] using abs_add_le (p ε x-hs x) (hs x)
           _≤ε*lp+h:=add_le_add dd (hb x (ks hx))
           _≤_:=by nlinarith [mul_le_mul_of_nonneg_right e1 np]
    · intro x hx;exact (bound ε ep x (ks hx)).2.2 _
  have low:=four_price kc χ cs cc sk c p q hs hq (hc.mono kw) sm np nq (fun ε ep x hx=>⟨(bound ε ep x (kw hx)).1,(bound ε ep x (kw hx)).2.1⟩) cap ap gain
  refine ⟨χ,cs,cc,cn,cu,sk,a/2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,low] with τ tp lo
  exact ⟨q τ,(sm τ).2,fun x hx=>(bound τ tp x (kw hx)).2.1,lo⟩
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
