import SeparatedGroup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

def Strict (q r : Radius M) := q.le r ∧ ¬r.le q

variable {q r s a b c : Radius M}

theorem strict_iff : Strict q r ↔ CostLT M q.num q.den r.num r.den := by
  refine ⟨fun h => cost_lt_of_radius_lt q r h.1 h.2,?_⟩
  rintro ⟨L,R,l,t,e,n⟩
  refine ⟨⟨L,R,l,t,e⟩,?_⟩
  rintro ⟨A,B,u,v,h⟩
  have x := M.laws.ext A R (fun z => (u z).trans (t z).symm)
  have y := M.laws.ext B L (fun z => (v z).trans (l z).symm)
  subst A B
  exact n h

theorem Strict.between (p : Strict q r) : ∃ b, Strict q b ∧ Strict b r := by
  obtain ⟨b,h,l,n⟩ := cost_round q.numNat q.denNat r (strict_iff.mp p)
  exact ⟨b,strict_iff.mpr h,l,n⟩

theorem Strict.sum (p : Strict a q) (t : Strict b r) (f : a.sum b c)
    (h : q.sum r s) : Strict c s :=
  strict_iff.mpr (cost_lt_add q r s a.denNat b.denNat b.denPos
    (radius_sum_costSum a b c f) h (strict_iff.mp p) (strict_iff.mp t))

theorem smaller_radius (q : Radius M) : ∃ r, Strict r q := by
  obtain ⟨_,D⟩ := dyadic_denominators (M := M)
  obtain ⟨i,hi,_,le,n⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 q
  exact ⟨dyadicRadius D i hi,le,n⟩

theorem meet_radius (p q : Radius M) : ∃ r : Radius M, r.le p ∧ r.le q := by
  rcases radius_le_total p q with h|h
  · exact ⟨p,radius_self _,h⟩
  · exact ⟨q,h,radius_self _⟩

/-- The first numerator block injects into the actual summed numerator.
    Reassociate and interchange factors in the denominator comparison. -/
theorem sum_lower (h : q.sum r s) : q.le s := by
  obtain ⟨A,B,C,D,a,_,t,d,u,v⟩ := h
  have sub : M.AtMost A C := by
    obtain ⟨R,z⟩ := M.relate A C (M.env M.empty)
      (fun f => f 1 = M.ordered (f 2) (f 0)) (by sets16410)
    change M.Rel A C R (fun x y => y = M.ordered M.empty x) at z
    exact disjoint_codes z (fun _ hx => ⟨_,(t _).mpr (.inl ⟨_,hx,rfl⟩),rfl⟩)
      (fun _ _ _ _ _ _ l k => (ordered_inj (l.symm.trans k)).2)
  obtain ⟨L,l⟩ := M.cartesian q.num s.den
  obtain ⟨R,p⟩ := M.cartesian s.num q.den
  obtain ⟨T,y⟩ := M.cartesian q.num D
  obtain ⟨H,j⟩ := M.cartesian q.num q.den
  obtain ⟨I,k⟩ := M.cartesian H r.den
  obtain ⟨J,b⟩ := M.cartesian A q.den
  have c := product_associate j d k y
  have e := product_exchange_middle j a k b
  exact ⟨L,R,l,p,ZFCModel.trans (product_atMost l y (M.refl_bound _) (sym_bound v))
    (ZFCModel.trans (sym_bound c) (ZFCModel.trans (small_of_equinum e)
      (product_atMost b p (ZFCModel.trans sub (small_of_equinum u)) (M.refl_bound _))))⟩

end IU1796.History
