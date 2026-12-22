module
public import StrictPrintedMark16
public import StrictOriginalPriorRegion16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Polynomial Algebra Metric Real MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def priorGuard (A:Rows k n)(v:baseRing q (noneRows n)):Presentation n k:=
  Polynomial.C (rename castNone (slotPoly (noneRows n) v))
def guardPoly (A:Rows k n)(v:baseRing q (noneRows n)):Polynomial (OldRing q A):=
  Polynomial.C (MvPolynomial.aeval (oldSlot q A) (rename castNone (slotPoly (noneRows n) v)))
theorem castNone_values (A:Rows k n)(p:Point n):(signals p∘labels A)∘castNone=EAC.joint (noneRows n) p:=by
  funext i;rcases i with i|i;rfl;exact i.elim0
theorem priorGuard_read (A:Rows k n)(v:baseRing q (noneRows n))(t:ℂ)(x:Vec n):
    ambientRead A (priorGuard A v) t x=MvPolynomial.eval (EAC.joint (noneRows n) (EAC.graph x)) (slotPoly (noneRows n) v):=by
  rw [ambientRead,priorGuard,Polynomial.eval₂_C,eval_rename]
  rw [castNone_values]
theorem guardPoly_read (A:Rows k n)(v:baseRing q (noneRows n))(t:ℂ)(x:Vec n)(η:OldRing q A→ₐ[ℂ]ℂ)(ft:Fits A η x):
    (guardPoly A v).eval₂ η.toRingHom t=ambientRead A (priorGuard A v) t x:=by
  rw [guardPoly,Polynomial.eval₂_C,ambientRead,priorGuard,Polynomial.eval₂_C]
  change η (MvPolynomial.aeval _ _)=_
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval,funext ft];rfl
theorem guardPoly_nonzero (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(v:baseRing q (noneRows n))(vn:v≠0):guardPoly A v≠0:=by
  intro z
  have ge:=Polynomial.C_injective (z.trans Polynomial.C_0.symm)
  obtain ⟨p,pm,live⟩:=physical_nonzero hq hc _ v vn
  have h:=(old_equations hc hq A _).mp ge p pm
  rw [eval_rename,castNone_values] at h;exact live h
theorem live_on_collar (hq:Generic V q)(hc:ClosedG V)(w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F):
    ∃C≥0,∃r>0,∀t∈ball (0:ℂ) r,t≠0→∀x∈ball v (r/2),∀K:ℝ,1≤K→K⁻¹≤r/2→
      exp (C*scale w.a (t,x))/r≤K→K⁻¹≤‖fixedMark w A (priorGuard A L.guard) t x‖→
      ∀z∈ball x (1/(4*K^3)),L.live (EAC.graph (restored w t z)):=by
  obtain ⟨C,cp,r,rp,bd⟩:=ambient_neighborhood w v vi A ord (priorGuard A L.guard)
  refine ⟨C,cp,r,rp,?_⟩;intro t ht tn x hx K kp kr b low z hz
  let f:=fixedMark w A (priorGuard A L.guard) t
  have pos:0<K:=zero_lt_one.trans_le kp
  have sub:ball x K⁻¹⊆ball v r:=by
    intro y hy;apply mem_ball.mpr;linarith [mem_ball.mp hy,mem_ball.mp hx,dist_triangle y x v]
  have small:dist z x<1/(4*K^3):=mem_ball.mp hz
  have ks:K≤K^3:=by simpa only [pow_one] using pow_le_pow_right₀ kp (show 1≤3 by decide)
  have zi:z∈ball x K⁻¹:=by apply mem_ball.mpr;apply small.trans;rw [←one_div K];apply div_lt_div_of_pos_left zero_lt_one pos;linarith
  have lx:dist (f z) (f x)≤K*dist z x:=by
    simpa only [dist_eq_norm] using (convex_ball x K⁻¹).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy=>(bd t ht tn y (sub hy)).1.differentiableAt) (fun y hy=>(bd t ht tn y (sub hy)).2.2.1.trans b)
      (mem_ball_self (inv_pos.mpr pos)) zi
  have tight:K*(1/(4*K^3))<K⁻¹:=by rw [←one_div K];field_simp;nlinarith [mul_le_mul_of_nonneg_left kp (sq_nonneg K),sq_pos_of_pos pos]
  intro vanish;have vz:f z=0:=(priorGuard_read A L.guard t _).trans vanish
  rw [vz,dist_zero_left] at lx
  exact (not_lt_of_ge low) (lx.trans_lt ((mul_lt_mul_of_pos_left small pos).trans tight))
end EAC.ResultI.Weighted15.Block16
end
