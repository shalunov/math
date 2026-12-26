import SINDyadic16410

/-! The checked dyadic radii are genuinely arbitrarily small for the
original cross-multiplication order, not just for the ordinal
denominator ordering. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def dyadicRadius {f : M.obj} (D : DyadicDenominators M f) (n : M.obj)
    (hn : M.mem n M.omega) : Radius M :=
  ⟨M.one,M.app f n,M.laws.infinity.1.2 _ M.laws.infinity.1.1,(D.map.2 _ hn).1,
    M.succ_ne _,dyadic_positive D hn⟩

private theorem product_same {A B P Q : M.obj} (hp : M.Product A B P) (hq : M.Product A B Q) :
    P = Q := M.laws.ext _ _ fun z => (hp z).trans (hq z).symm

private theorem row_injection {A B P a : M.obj} (hp : M.Product A B P) (ha : M.mem a A) :
    M.AtMost B P := by
  obtain ⟨r,hr⟩ := M.relate B P (M.env a) (fun s => s 1 = M.ordered (s 2) (s 0)) (by sets16410)
  exact disjoint_codes hr (fun x hx => ⟨_,(hp _).mpr ⟨a,x,ha,hx,rfl⟩,rfl⟩)
    (fun _ _ _ _ _ _ h k => (ordered_inj (h.symm.trans k)).2)

private theorem singleton_product {B P : M.obj} (hp : M.Product M.one B P) : M.AtMost P B := by
  obtain ⟨r,hr⟩ := M.relate P B (M.env M.empty)
    (fun s => s 0 = M.ordered (s 2) (s 1)) (by sets16410)
  refine disjoint_codes hr (fun x hx => ?_) (fun _ _ _ _ _ _ p q => p.trans q.symm)
  obtain ⟨z,y,hz,hy,e⟩ := (hp x).mp hx
  rcases (M.mem_succ M.empty z).mp hz with h|rfl
  · exact (M.laws.empty_spec _ h).elim
  · exact ⟨y,hy,e⟩

private theorem dyadic_lt_of_den {f n : M.obj} (D : DyadicDenominators M f)
    (hn : M.mem n M.omega) (q : Radius M) (lt : M.mem q.den (M.app f n)) :
    (dyadicRadius D n hn).le q ∧ ¬q.le (dyadicRadius D n hn) := by
  let d := M.app f n
  obtain ⟨A,hA⟩ := M.cartesian M.one q.den
  obtain ⟨B,hB⟩ := M.cartesian q.num d
  have posN : M.mem M.empty q.num := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 q.numNat with same|h|h
    · exact (q.numPos same.symm).elim
    · exact h
    · exact (M.laws.empty_spec _ h).elim
  have sd : M.AtMost q.den d := sub_bound (M.omega_ord.2.1 _ (D.map.2 n hn).1 _ lt)
  have bD : M.AtMost d B := row_injection hB posN
  have aD : M.AtMost A q.den := singleton_product hA
  refine ⟨⟨A,B,hA,hB,ZFCModel.trans aD (ZFCModel.trans sd bD)⟩,?_⟩
  rintro ⟨P,Q,hP,hQ,bad⟩
  have p : P = B := product_same hP hB
  have q : Q = A := product_same hQ hA
  subst P Q
  exact smaller (M.finite_card (D.map.2 n hn).1) lt (ZFCModel.trans bD (ZFCModel.trans bad aD))

/-- The internal dyadic radii are coinitial in all the original positive
rational radii, and the index may start above any prescribed internal
finite level. Both inequalities use the actual Radius.le. -/
theorem dyadic_radius_coinitial {f a : M.obj} (D : DyadicDenominators M f)
    (ha : M.mem a M.omega) (q : Radius M) :
    ∃ n, ∃ hn : M.mem n M.omega,
      (a = n ∨ M.mem a n) ∧ (dyadicRadius D n hn).le q ∧ ¬q.le (dyadicRadius D n hn) := by
  rcases M.omega_ord.2.2 _ _ ha q.denNat with eq|h|h
  · exact ⟨q.den,q.denNat,.inl eq,dyadic_lt_of_den D q.denNat q (D.lower _ q.denNat)⟩
  · exact ⟨q.den,q.denNat,.inr h,dyadic_lt_of_den D q.denNat q (D.lower _ q.denNat)⟩
  · exact ⟨a,ha,.inl rfl,dyadic_lt_of_den D ha q
      (M.omega_ord.2.1 _ (D.map.2 a ha).1 _ (D.lower _ ha) _ h)⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dyadic_radius_coinitial
