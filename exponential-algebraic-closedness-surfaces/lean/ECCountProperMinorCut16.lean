module
public import ECCountActualSlowMinor16
@[expose] public section
noncomputable section
open Set Algebra Filter Topology Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem actual_minor_cut (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (A:Rows k n)(ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃j:Fin 2,∃cut:Polynomial (OldRing q A),cut≠0 ∧∃p:Presentation n k,
      (∀(φ:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),Fits A φ x→cut.eval₂ φ.toRingHom t=ambientRead A p t x) ∧
      ∃c≥0,∃r>0,∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→∀x∈ball (imagCenter v) r,
        fixedMark w A (rawSlow A L.eqn) t x=0→fixedMark w A (priorGuard A L.guard) t x≠0→
        ‖fixedMark w A p t x‖≤exp (c*scale w.a (t,x))^2*‖fderiv ℂ (fixedMark w A (rawSlow A L.eqn) t) x (axis2 j)‖:=by
  obtain ⟨j,d,N,dn,nn,r,rr,ident⟩:=actual_slow_minor hq sf st w base A ai sat kp kn lo hi L pf ker ord v vi
  let cut:=Polynomial.C (d*N)
  obtain ⟨p,rep⟩:=old_mark_rep A cut
  obtain ⟨pd,rd⟩:=old_mark_rep A (Polynomial.C d)
  obtain ⟨c,cp,s,sp,up⟩:=ambient_neighborhood w _ vi A ord pd
  obtain ⟨b,bp,box⟩:=original_sheet_box sf w base v vi
  refine ⟨j,cut,Polynomial.C_ne_zero.mpr (mul_ne_zero dn nn),p,rep,c,cp,min r (min s b),lt_min rr (lt_min sp bp),?_⟩
  intro t ht nt small x hx root guard
  have ht0:=ball_subset_ball (min_le_left r (min s b)) ht
  have hx0:=ball_subset_ball (min_le_left r (min s b)) hx
  have ht1:=ball_subset_ball ((min_le_right r (min s b)).trans (min_le_left s b)) ht
  have hx1:=ball_subset_ball ((min_le_right r (min s b)).trans (min_le_left s b)) hx
  have ht2:=ball_subset_ball ((min_le_right r (min s b)).trans (min_le_right s b)) ht
  have hx2:=ball_subset_ball ((min_le_right r (min s b)).trans (min_le_right s b)) hx
  let X:=restored w t x
  have lv:L.live (EAC.graph X):=by
    change ambientRead A (priorGuard A L.guard) t X≠0 at guard
    rwa [priorGuard_read] at guard
  have zero:L.vanishes (EAC.graph X):=(rawSlow_read A L.eqn X t).symm.trans root
  obtain ⟨φ,ft⟩:=printed_old_place hq sf.1.1 A L (EAC.graph X) (expo_torus X) (box t ht2 nt x hx2).1 lv zero
  have out:fixedMark w A p t x=φ d*φ N:=by
    change ambientRead A p t X=_
    rw [←rep φ X t ft];simp [cut]
  have dr:fixedMark w A pd t x=φ d:=by
    change ambientRead A pd t X=_
    rw [←rd φ X t ft,Polynomial.eval₂_C];rfl
  have db:= (up t ht1 nt x hx1).2.1
  rw [dr] at db
  rw [out]
  by_cases nz:φ d=0
  · rw [nz,zero_mul,_root_.norm_zero];positivity
  · rw [ident t ht0 nt x hx0 φ ft nz,norm_mul,norm_mul,norm_mul,norm_pow]
    have pw:‖t‖^axisPower w j≤1:=pow_le_one₀ (norm_nonneg _) small
    calc
      _ ≤ exp (c*scale w.a (t,x)) * ((exp (c*scale w.a (t,x)) * 1) * _) :=by gcongr
      _ = _ :=by ring
end EAC.ResultI.Weighted15.Block16
end
