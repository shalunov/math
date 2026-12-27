import InternalSuprema1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c r s t : Radius M}

def Times (a b c : Radius M) :=
  ∃ A B, M.Product a.num b.num A ∧ M.Product a.den b.den B ∧
    M.Equinum A c.num ∧ M.Equinum B c.den

def TimesCode (M : ZFCModel.{0}) (u v w : M.obj) :=
  ∃ a b c d e f A B, u = M.ordered a b ∧ v = M.ordered c d ∧ w = M.ordered e f ∧
    M.Product a c A ∧ M.Product b d B ∧ M.Equinum A e ∧ M.Equinum B f

theorem times_iff : TimesCode M (frac a) (frac b) (frac c) ↔ Times a b c := by
  constructor
  · rintro ⟨_,_,_,_,_,_,A,B,u,v,w,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    obtain ⟨rfl,rfl⟩ := ordered_inj w
    exact ⟨A,B,h⟩
  · rintro ⟨A,B,h⟩
    exact ⟨_,_,_,_,_,_,A,B,rfl,rfl,rfl,h⟩

theorem product_point {A B P : M.obj} (p : M.Product A B P)
    (ha : A ≠ M.empty) (hb : B ≠ M.empty) : ∃ z, M.mem z P := by
  have ne {Y : M.obj} (h : Y ≠ M.empty) : ∃ y, M.mem y Y := by
    apply Classical.byContradiction
    intro n
    exact h (M.laws.ext _ _ (fun z => ⟨fun e => (n ⟨z,e⟩).elim,fun e => (M.laws.empty_spec _ e).elim⟩))
  obtain ⟨x,hx⟩ := ne ha
  obtain ⟨y,hy⟩ := ne hb
  exact ⟨_,prod_hit p hx hy⟩

theorem times_exists (a b : Radius M) : ∃ c, Times a b c := by
  obtain ⟨A,p⟩ := M.cartesian a.num b.num
  obtain ⟨B,q⟩ := M.cartesian a.den b.den
  obtain ⟨i,hi,u⟩ := finite_radius_product a.numNat b.numNat p
  obtain ⟨j,hj,v⟩ := finite_radius_product a.denNat b.denNat q
  have pos {Y Z : M.obj} (w : M.Equinum Y Z) (z : ∃ y, M.mem y Y) : Z ≠ M.empty := by
    obtain ⟨f,m,_⟩ := w
    obtain ⟨y,hy⟩ := z
    intro e
    exact M.laws.empty_spec _ (e ▸ (m.2 _ hy).1)
  exact ⟨⟨i,j,hi,hj,pos u (product_point p a.numPos b.numPos),
    pos v (product_point q a.denPos b.denPos)⟩,A,B,p,q,u,v⟩

theorem product_cross {L P A B : M.obj} (h : Times a b c) (k : Times r s t)
    (x : M.Product a.num r.den A) (y : M.Product b.num s.den B)
    (z : M.Product A B P) (l : M.Product c.num t.den L) : M.Equinum P L := by
  obtain ⟨U,_,u,_,e,_⟩ := h
  obtain ⟨_,V,_,v,_,f⟩ := k
  obtain ⟨D,d⟩ := M.cartesian U V
  exact equinum_transitive (quad_interleave x y u v z d) (product_equinum d l e f)

theorem Strict.mul (x : Strict a r) (y : Strict b s) (h : Times a b c) (k : Times r s t) :
    Strict c t := by
  obtain ⟨A,A',p,p',l,n⟩ := strict_iff.mp x
  obtain ⟨B,B',q,q',w,_⟩ := strict_iff.mp y
  obtain ⟨D,d⟩ := M.cartesian A B
  obtain ⟨I,i⟩ := M.cartesian A B'
  obtain ⟨E,e⟩ := M.cartesian A' B'
  obtain ⟨L,u⟩ := M.cartesian c.num t.den
  obtain ⟨H,v⟩ := M.cartesian t.num c.den
  have f := product_cross h k p q d u
  have g := product_cross k h p' q' e v
  have strict := product_strict_right i e (finite_radius_product r.numNat a.denNat p')
    (finite_radius_product s.numNat b.denNat q') (product_point q' s.numPos b.denPos) ⟨l,n⟩
  exact strict_iff.mpr ⟨L,H,u,v,ZFCModel.trans (sym_bound f)
    (ZFCModel.trans (product_atMost d e l w) (small_of_equinum g)),fun m =>
      strict.2 (ZFCModel.trans (small_of_equinum g) (ZFCModel.trans m (ZFCModel.trans
        (sym_bound f) (product_atMost d i (M.refl_bound _) w))))⟩

end IU1796.History
