module
public import ECCountPointMinorRead16
@[expose] public section
noncomputable section
open Set Algebra Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem actual_slow_minor (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (A:Rows k n)(ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃j:Fin 2,∃d N:OldRing q A,d≠0 ∧ N≠0 ∧∃r>0,∀t∈ball (0:ℂ) r,t≠0→∀x∈ball (imagCenter v) r,
      ∀φ:OldRing q A→ₐ[ℂ]ℂ,Fits A φ (restored w t x)→φ d≠0→
        φ N=φ d*t^axisPower w j*fderiv ℂ (fixedMark w A (rawSlow A L.eqn) t) x (axis2 j):=by
  obtain ⟨D,j,dn,nn⟩:=true_principal_minor hq sf st w base A ai sat kp kn lo hi L pf ker
  obtain ⟨r0,rp,box⟩:=original_sheet_box sf w base v vi
  obtain ⟨_,_,r1,sp,mark⟩:=ambient_neighborhood w _ vi A ord (rawSlow A L.eqn)
  let r:=min r0 r1
  refine ⟨j,_,_,dn,nn,r,lt_min rp sp,?_⟩
  intro t ht nt x hx φ ft nz
  have ht0:=ball_subset_ball (min_le_left r0 r1) ht
  have hx0:=ball_subset_ball (min_le_left r0 r1) hx
  have ht1:=ball_subset_ball (min_le_right r0 r1) ht
  have hx1:=ball_subset_ball (min_le_right r0 r1) hx
  apply read_minor_at hq sf.1.1 w A L.eqn t nt x j _ (box t ht0 nt x hx0).2.1 (mark t ht1 nt x hx1).1.differentiableAt D φ ft nz
  filter_upwards [isOpen_ball.mem_nhds hx0] with y hy
  exact ⟨(box t ht0 nt y hy).1,(box t ht0 nt y hy).2.2⟩
end EAC.ResultI.Weighted15.Block16
end
