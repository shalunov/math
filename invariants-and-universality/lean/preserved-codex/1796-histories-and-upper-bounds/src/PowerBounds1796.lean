import PowerRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n : M.obj} {a b c : Radius M}

def AtLeastOne (a : Radius M) := M.AtMost a.den a.num

theorem AtLeastOne.mul (x : AtLeastOne a) (y : AtLeastOne b) (u : Times a b c) :
    AtLeastOne c := by
  obtain ⟨A,B,p,q,l,r⟩ := u
  exact ZFCModel.trans (sym_bound r) (ZFCModel.trans (product_atMost q p x y) (small_of_equinum l))

theorem Times.bound (h : Times a b c) (v : AtLeastOne b) : a.le c := by
  obtain ⟨A,B,p,q,l,r⟩ := h
  obtain ⟨J,j⟩ := M.cartesian a.num a.den
  obtain ⟨Z,z⟩ := M.cartesian a.num B
  obtain ⟨I,i⟩ := M.cartesian J b.den
  obtain ⟨H,k⟩ := M.cartesian J b.num
  obtain ⟨E,e⟩ := M.cartesian A a.den
  obtain ⟨L,u⟩ := M.cartesian a.num c.den
  obtain ⟨D,d⟩ := M.cartesian c.num a.den
  exact ⟨L,D,u,d,ZFCModel.trans (product_atMost u z (M.refl_bound _) (sym_bound r))
    (ZFCModel.trans (sym_bound (product_associate j q i z))
    (ZFCModel.trans (product_atMost i k (M.refl_bound _) v)
    (ZFCModel.trans (small_of_equinum (product_exchange_middle j p k e))
      (product_atMost e d (small_of_equinum l) (M.refl_bound _)))))⟩

theorem RowPowers.positive (p : RowPowers M Q T U) (q : Fractions M Q)
    (a : Radius M) (h : AtLeastOne a) (n : M.obj) (hn : M.mem n M.omega) :
    ∃ b : Radius M, raised M U a n = frac b ∧ AtLeastOne b := by
  let f := M.app U (frac a)
  have m := p.row q a
  have aux : ∀ i, M.mem i M.omega → ∃ b c z, M.atPair f i z ∧ z = M.ordered b c ∧ M.AtMost c b := by
    refine M.induct (M.env f) (fun s => ∃ b c z, M.atPair (s 1) (s 0) z ∧
      z = M.ordered b c ∧ M.AtMost c b) (by sets16410)
      ⟨_,_,_,(p.2.2 _ (q.has a)).1,rfl,M.refl_bound M.one⟩ ?_
    rintro i hi ⟨x,y,z,k,e,j⟩
    change M.atPair f i z at k
    change z = M.ordered x y at e
    obtain ⟨b,hb⟩ := (q _).mp (m.2 _ hi).1
    obtain ⟨c,hc⟩ := (q _).mp (m.2 _ (M.laws.infinity.1.2 _ hi)).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (hb.trans ((map_at m k).trans e))
    have v := h.mul (b := b) j (p.step q hi hb.symm hc.symm)
    exact ⟨_,_,_,(m.2 _ (M.laws.infinity.1.2 _ hi)).2,hc.symm,v⟩
  obtain ⟨x,y,z,k,e,b⟩ := aux n hn
  obtain ⟨r,d⟩ := (q _).mp (m.2 _ hn).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (d.trans ((map_at m k).trans e))
  exact ⟨r,d.symm,b⟩

theorem RowPowers.lower (p : RowPowers M Q T U) (q : Fractions M Q)
    (a : Radius M) (h : AtLeastOne a) (n : M.obj) (hn : M.mem n M.omega) (nz : n ≠ M.empty) :
    ∃ b : Radius M, raised M U a n = frac b ∧ a.le b := by
  obtain ⟨i,hi,rfl⟩ := (M.pred n hn).resolve_left nz
  obtain ⟨b,hb,v⟩ := p.positive q a h i hi
  obtain ⟨c,hc,_⟩ := p.positive q a h _ hn
  exact ⟨c,hc,(p.step q hi hb hc).bound v⟩

end IU1796.History
