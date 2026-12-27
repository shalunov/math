import ScaledWindows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c r s t u v : Radius M} {A B D J Y Z L : M.obj}

theorem scale_components (p : Times t a r) (q : Times t b s)
    (n : M.Product t.num t.den A) (d : M.Product t.den t.den B)
    (l : M.Product a.num b.den D) (k : M.Product a.den b.den J)
    (e : M.Product A D Y) (f : M.Product B J Z)
    (x : M.Product r.num s.den L) {K : M.obj} (y : M.Product r.den s.den K) :
    M.Equinum Y L ∧ M.Equinum Z K := by
  refine ⟨product_cross p q n l e x,?_⟩
  obtain ⟨_,T,_,o,_,i⟩ := p
  obtain ⟨_,S,_,h,_,j⟩ := q
  obtain ⟨H,z⟩ := M.cartesian T S
  exact equinum_transitive (quad_interleave d k o h f z) (product_equinum z y i j)

theorem unscale_block {P C H F U : M.obj} (m : M.Product A B D)
    (n : M.Product D C H) (o : M.Product A C F) (l : M.Product B U P)
    (r : M.Equinum F U) (s : M.Equinum H Y) : M.Equinum P Y := by
  obtain ⟨Z,q⟩ := M.cartesian B F
  exact equinum_transitive (product_equinum l q (same_card M B) (card_back r))
    (equinum_transitive (card_back (product_regroup_middle m o n q)) s)

theorem clear_factor (p : M.Product D a.num A) (q : M.Product D a.den B)
    (m : M.Equinum A b.num) (n : M.Equinum B b.den) : b.le a := by
  obtain ⟨Y,e⟩ := M.cartesian b.num a.den
  obtain ⟨Z,g⟩ := M.cartesian a.num b.den
  obtain ⟨L,l⟩ := M.cartesian A a.den
  obtain ⟨J,k⟩ := M.cartesian a.num B
  exact ⟨Y,Z,e,g,ZFCModel.trans (product_atMost e l (sym_bound m) (M.refl_bound _))
    (ZFCModel.trans (small_of_equinum (product_regroup_middle p q l k))
      (product_atMost k g (M.refl_bound _) (small_of_equinum n)))⟩

end IU1796.History
