module
public import StrictOldMarkDerivatives16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.Weighted15.Leaf16
variable {n k:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def fixedMark (w:WeightedContact V)(A:Rows k n)(P:Presentation n k)(t:ℂ)(z:Vec 2):ℂ:=
  ambientRead A P t (reading w (t,z))
theorem actual_mark_neighborhood (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a){m:ℕ}(f:Fin m→Polynomial (OldRing q A)):
    ∃P:Fin m→Presentation n k,∃C≥0,∃r>0,
      (∀t∈ball (0:ℂ) r,t≠0→∀z∈ball v r,∀j,
        let g:=fixedMark w A (P j) t;let T:=exp (C*scale w.a (t,z));
        AnalyticAt ℂ g z ∧ ‖g z‖≤T ∧ ‖fderiv ℂ g z‖≤T/r ∧ ‖fderiv ℂ (fderiv ℂ g) z‖≤2*T/r^2) ∧
      ∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),(∀i,η (oldSlot q A i)=signals (EAC.graph x) (labels A i))→
        ∀j,(f j).eval₂ η.toRingHom t=ambientRead A (P j) t x:=by
  obtain ⟨P,C,cp,h,read⟩:=physical_marks w v vo A ord f
  have bd:=eventually_nhdsWithin_iff.mp h
  obtain ⟨s,sp,sd⟩:=Metric.eventually_nhds_iff_ball.mp bd
  obtain ⟨l,lp,hl⟩:=physical_product_near (w.hol v vo)
  let r:=min s l/4
  have rp:0<r:=by dsimp [r];positivity
  have rs:4*r≤s:=by dsimp [r];linarith [min_le_left s l]
  have rl:4*r≤l:=by dsimp [r];linarith [min_le_right s l]
  refine ⟨P,C,cp,r,rp,?_,read⟩
  intro t ht tn z hz j
  let g:=fixedMark w A (P j) t
  let T:=exp (C*scale w.a (t,z))
  have ts:dist t 0<s:=(mem_ball.mp ht).trans_le (by linarith)
  have tl:t∈ball (0:ℂ) l:=ball_subset_ball (by linarith) ht
  have ab:AnalyticOnNhd ℂ g (ball v (4*r)):=fun y hy=>mark_analytic w tn (hl t tl y (ball_subset_ball rl hy)) A (P j)
  have vb:∀y∈ball v (4*r),‖g y‖≤T:=by
    intro y hy
    have mem:(t,y)∈ball ((0:ℂ),v) s:=by
      rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ts,(mem_ball.mp hy).trans_le rs⟩
    exact sd (t,y) mem tn j
  have b4:z∈ball v (4*r):=ball_subset_ball (by linarith) hz
  exact ⟨ab z b4,vb z b4,bounded_two_derivatives rp ab vb z hz⟩
end EACJensen16.OldGrowth
end
