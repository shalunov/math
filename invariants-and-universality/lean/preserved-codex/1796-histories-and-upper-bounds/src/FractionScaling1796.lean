import ClarksonPass1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c r s t u v : Radius M} {X Y Z A B C : M.obj}

theorem same_card (M : ZFCModel.{0}) (X : M.obj) : M.Equinum X X :=
  antisymm (M.refl_bound _) (M.refl_bound _)

theorem flip_card (p : M.Product A B X) (q : M.Product B A Y) : M.Equinum X Y :=
  antisymm (flip_product p q) (flip_product q p)

theorem card_back (x : M.Equinum X Y) : M.Equinum Y X :=
  antisymm (sym_bound x) (small_of_equinum x)

theorem Times.one (a : Radius M) : Times (unitRadius M) a a := by
  obtain ⟨A,p⟩ := M.cartesian M.one a.num
  obtain ⟨B,q⟩ := M.cartesian M.one a.den
  exact ⟨A,B,p,q,singleton_product_cardinal p,singleton_product_cardinal q⟩

theorem Times.cancel_both (p : Times (reciprocal a) r b) (t : Times a b c) :
    r.le c ∧ c.le r := by
  refine ⟨?_,Times.cancel p t⟩
  obtain ⟨d,k⟩ := times_exists (reciprocal a) c
  have l := t.divide k (radius_self _)
  rcases radius_le_total r c with ok|g
  · exact ok
  · apply Classical.byContradiction
    intro n
    exact (k.increasing p ⟨g,n⟩).2 l

theorem Times.le_of_mul (p : Times a b c) (q : Times a s t) (l : c.le t) : b.le s := by
  rcases radius_le_total b s with v|v
  · exact v
  · apply Classical.byContradiction
    intro n
    exact (q.increasing p ⟨v,n⟩).2 l

end IU1796.History
