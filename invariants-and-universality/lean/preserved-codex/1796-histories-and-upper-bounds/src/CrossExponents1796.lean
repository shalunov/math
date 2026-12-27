import IterateRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U i j m n : M.obj} {a b c d r s x y : Radius M}

theorem Tables.cross (e : Tables M Q T U)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (hm : M.mem m M.omega) (hn : M.mem n M.omega)
    (p : raised M U a i = frac b) (q : raised M U a m = frac c)
    (h : raised M U b j = frac x) (k : raised M U c n = frac y)
    (l : ∀ A B, M.Product i j A → M.Product m n B → M.AtMost A B) :
    ((unitRadius M).le a → x.le y) ∧ (a.le (unitRadius M) → y.le x) := by
  obtain ⟨v,A,hv,t,u,o⟩ := e.tower hi hj p
  obtain ⟨w,B,hw,g,z,d⟩ := e.tower hm hn q
  exact e.order hv hw (ZFCModel.trans (sym_bound u) (ZFCModel.trans (l _ _ t g)
    (small_of_equinum z))) (o.trans h) (d.trans k)

theorem Tables.commute (e : Tables M Q T U)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (p : raised M U a i = frac b) (q : raised M U a j = frac c)
    (h : raised M U b j = frac x) (k : raised M U c i = frac y) : x = y := by
  obtain ⟨v,A,hv,t,u,o⟩ := e.tower hi hj p
  obtain ⟨w,B,hw,g,z,d⟩ := e.tower hj hi q
  have eq := nat_count_eq hv hw (equinum_transitive (card_back u)
    (equinum_transitive (flip_card t g) z))
  subst w
  exact same_radius ((o.trans h).symm.trans (d.trans k))

theorem Tables.reflect (e : Tables M Q T U) (hn : M.mem n M.omega)
    (p : raised M U a n = frac b) (q : raised M U c n = frac d)
    (l : Strict b d) : Strict a c := by
  have no : ¬c.le a := fun z => l.2 (e.compare z hn q p)
  exact ⟨(radius_le_total _ _).resolve_right no,no⟩

theorem cross_bound (l : r.le s) {A B : M.obj} (p : M.Product r.num s.den A)
    (q : M.Product s.num r.den B) : M.AtMost A B := by
  obtain ⟨_,_,i,j,g⟩ := l
  exact ZFCModel.trans (product_atMost p i (M.refl_bound _) (M.refl_bound _))
    (ZFCModel.trans g (product_atMost j q (M.refl_bound _) (M.refl_bound _)))

end IU1796.History
