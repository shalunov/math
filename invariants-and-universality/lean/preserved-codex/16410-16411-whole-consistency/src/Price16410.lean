import DouchaAmbientSpliceBudget16410

/-! Three rational charges on one internal denominator. This permits
splicing a mixed edge without changing the prefix budget comparison. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem price_refl (q : Radius M) : q.le q := by
  obtain ⟨A,p⟩ := M.cartesian q.num q.den
  exact ⟨A,A,p,p,M.refl_bound A⟩

theorem price_three (a b c : Radius M) :
    ∃ D A B C, M.mem D M.omega ∧ D ≠ M.empty ∧ FiniteSet M A ∧ FiniteSet M B ∧
      FiniteSet M C ∧ TokenMass M A D a.num a.den ∧ TokenMass M B D b.num b.den ∧
      TokenMass M C D c.num c.den := by
  have a0 : TapeMass M a.den a.num (M.ordered a.num a.den) :=
    tape_mass_radius _ (token_mass_exact_denom (token_equinum_refl _))
  obtain ⟨_,_,_,_,kw,p,e,dw,dp,fb,b1⟩ :=
    two_mass_add_reprice a.denNat a.denPos (.inr (positive_code b))
  obtain ⟨_,_,fa,a1⟩ := tape_mass_change_denom a0 (token_finite_nat a.numNat) kw p e
  obtain ⟨_,_,D,C,jw,q,t,hw,hp,fc,c2⟩ := two_mass_add_reprice dw dp (.inr (positive_code c))
  obtain ⟨A,_,fa',a2⟩ := tape_mass_change_denom a1 fa jw q t
  obtain ⟨B,_,fb',b2⟩ := tape_mass_change_denom b1 fb jw q t
  exact ⟨D,A,B,C,hw,hp,fa',fb',fc,tape_mass_radius_exact a2,
    tape_mass_radius_exact b2,tape_mass_radius_exact c2⟩

theorem price_add {a b t : Radius M} {A B T D : M.obj}
    (fa : FiniteSet M A) (fb : FiniteSet M B)
    (ma : TokenMass M A D a.num a.den) (mb : TokenMass M B D b.num b.den)
    (p : Tagged M A B T) (e : a.sum b t) :
    TokenMass M T D t.num t.den :=
  token_mass_cost_add fa fb a.denNat b.denNat ma mb p (radius_sum_costSum _ _ _ e)

theorem price_mono_left {a b c s t : Radius M} (le : a.le b)
    (u : a.sum c s) (v : b.sum c t) : s.le t := by
  obtain ⟨_,_,_,_,w,p,fa,fb,fc,ma,mb,mc⟩ := price_three a b c
  obtain ⟨_,_,x⟩ := finite_tagged_sum fa fc
  obtain ⟨_,_,y⟩ := finite_tagged_sum fb fc
  exact token_mass_monotone w p (price_add fa fc ma mc x u) (price_add fb fc mb mc y v)
    (tagged_atMost x y (token_mass_reflect_order fa fb ma mb le) (M.refl_bound _))

theorem price_mono_right {a b c s t : Radius M} (le : b.le c)
    (u : a.sum b s) (v : a.sum c t) : s.le t := by
  obtain ⟨_,_,_,_,w,p,fa,fb,fc,ma,mb,mc⟩ := price_three a b c
  obtain ⟨_,_,x⟩ := finite_tagged_sum fa fb
  obtain ⟨_,_,y⟩ := finite_tagged_sum fa fc
  exact token_mass_monotone w p (price_add fa fb ma mb x u) (price_add fa fc ma mc y v)
    (tagged_atMost x y (M.refl_bound _) (token_mass_reflect_order fb fc mb mc le))

theorem price_assoc {a b c ab bc s t : Radius M} (u : a.sum b ab)
    (v : b.sum c bc) (i : ab.sum c s) (j : a.sum bc t) :
    s.le t ∧ t.le s := by
  obtain ⟨_,_,_,_,w,p,fa,fb,fc,ma,mb,mc⟩ := price_three a b c
  obtain ⟨_,fab,x⟩ := finite_tagged_sum fa fb
  obtain ⟨_,fbc,y⟩ := finite_tagged_sum fb fc
  obtain ⟨_,_,l⟩ := finite_tagged_sum fab fc
  obtain ⟨_,_,r⟩ := finite_tagged_sum fa fbc
  have e := tagged_reassociate x y l r
  have ms := price_add fab fc (price_add fa fb ma mb x u) mc l i
  have mt := price_add fa fbc ma (price_add fb fc mb mc y v) r j
  exact ⟨token_mass_monotone w p ms mt (small_of_equinum e),
    token_mass_monotone w p mt ms (sym_bound e)⟩

end IU16410.DouchaMixed
