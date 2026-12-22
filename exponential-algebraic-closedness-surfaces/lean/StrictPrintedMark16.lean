module
public import StrictFreeClockRead16
public import StrictOldMarkNeighborhood16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Polynomial Algebra Metric Real MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15 Phase15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def castNone : (Fin n⊕Fin 0)→Slots n k:=Sum.elim (fun i=>.inl (.inl i)) Fin.elim0
/-- Retain the *ambient* printed polynomial. Its class in the old quotient is
zero, so choosing an arbitrary polynomial representative of its class would
not retain the derivative of the defining equation. -/
def rawSlow (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k):Presentation n k:=
  Polynomial.C (∑a∈f.coeff.support,rename castNone (slotPoly (noneRows n) (f.coeff a))*MvPolynomial.X (.inr (.inr a)))
theorem rawSlow_read (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(x:Vec n)(t:ℂ):
    ambientRead A (rawSlow A f) t x=physicalCut (noneRows n) A f (EAC.graph x):=by
  rw [ambientRead,rawSlow,Polynomial.eval₂_C];unfold physicalCut
  rw [map_sum];apply Finset.sum_congr rfl;intro a _
  rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_rename]
  have eq:(signals (EAC.graph x) ∘ labels A)∘castNone=EAC.joint (noneRows n) (EAC.graph x):=by
    funext i;rcases i with i|i;rfl;exact i.elim0
  rw [eq];congr 1
  change chi (rowProd a A) (expo x)=chi a (monMap A (expo x))
  exact congrFun (mon_comp (fun _:Fin 1=>a) A (expo_torus x)) 0
theorem ambient_neighborhood (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(P:Presentation n k):
    ∃C≥0,∃r>0,∀t∈ball (0:ℂ) r,t≠0→∀z∈ball v r,
      let g:=fixedMark w A P t;let T:=exp (C*scale w.a (t,z));
      AnalyticAt ℂ g z ∧ ‖g z‖≤T ∧ ‖fderiv ℂ g z‖≤T/r ∧ ‖fderiv ℂ (fderiv ℂ g) z‖≤2*T/r^2:=by
  obtain ⟨C,cp,h⟩:=ambient_moderate w v vo A ord P
  have bd:=eventually_nhdsWithin_iff.mp h
  obtain ⟨s,sp,sd⟩:=Metric.eventually_nhds_iff_ball.mp bd
  obtain ⟨l,lp,hl⟩:=physical_product_near (w.hol v vo)
  let r:=min s l/4
  have rp:0<r:=by dsimp [r];positivity
  have rs:4*r≤s:=by dsimp [r];linarith [min_le_left s l]
  have rl:4*r≤l:=by dsimp [r];linarith [min_le_right s l]
  refine ⟨C,cp,r,rp,?_⟩
  intro t ht tn z hz
  let g:=fixedMark w A P t
  let T:=exp (C*scale w.a (t,z))
  have ts:dist t 0<s:=(mem_ball.mp ht).trans_le (by linarith)
  have tl:t∈ball (0:ℂ) l:=ball_subset_ball (by linarith) ht
  have ab:AnalyticOnNhd ℂ g (ball v (4*r)):=fun y hy=>mark_analytic w tn (hl t tl y (ball_subset_ball rl hy)) A P
  have vb:∀y∈ball v (4*r),‖g y‖≤T:=by
    intro y hy
    have mem:(t,y)∈ball ((0:ℂ),v) s:=by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ts,(mem_ball.mp hy).trans_le rs⟩
    exact sd (t,y) mem tn
  have b4:z∈ball v (4*r):=ball_subset_ball (by linarith) hz
  exact ⟨ab z b4,vb z b4,bounded_two_derivatives rp ab vb z hz⟩
end EAC.ResultI.Weighted15.Block16
end
