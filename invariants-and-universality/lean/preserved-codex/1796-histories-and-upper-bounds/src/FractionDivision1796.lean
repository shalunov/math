import GridCrossing1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c r s t : Radius M}

theorem Times.monotone (h : Times a b c) (k : Times r s t) (x : a.le r) (y : b.le s) : c.le t := by
  obtain ⟨A,A',p,p',l⟩ := x
  obtain ⟨B,B',q,q',w⟩ := y
  obtain ⟨D,d⟩ := M.cartesian A B
  obtain ⟨E,e⟩ := M.cartesian A' B'
  obtain ⟨L,u⟩ := M.cartesian c.num t.den
  obtain ⟨H,v⟩ := M.cartesian t.num c.den
  exact ⟨L,H,u,v,ZFCModel.trans (sym_bound (product_cross h k p q d u))
    (ZFCModel.trans (product_atMost d e l w) (small_of_equinum (product_cross k h p' q' e v)))⟩

theorem Times.swap (h : Times a b c) : Times b a c := by
  obtain ⟨A,B,p,q,l,w⟩ := h
  obtain ⟨C,s⟩ := M.cartesian b.num a.num
  obtain ⟨D,t⟩ := M.cartesian b.den a.den
  exact ⟨C,D,s,t,equinum_transitive (antisymm (flip_product s p) (flip_product p s)) l,
    equinum_transitive (antisymm (flip_product t q) (flip_product q t)) w⟩

theorem Times.increasing (h : Times a b c) (k : Times a s t) (y : Strict b s) : Strict c t := by
  obtain ⟨L,u⟩ := M.cartesian c.num t.den
  obtain ⟨H,v⟩ := M.cartesian t.num c.den
  obtain ⟨A,A',p,p',l,n⟩ := strict_iff.mp y
  obtain ⟨B,q⟩ := M.cartesian a.num a.den
  obtain ⟨D,d⟩ := M.cartesian A B
  obtain ⟨E,e⟩ := M.cartesian A' B
  exact strict_iff.mpr ⟨L,H,u,v,strict_card_transport
    (product_strict_right d e (finite_radius_product s.numNat b.denNat p')
      (finite_radius_product a.numNat a.denNat q) (product_point q a.numPos a.denPos) ⟨l,n⟩)
    (product_cross h.swap k.swap p q d u) (product_cross k.swap h.swap p' q e v)⟩

theorem Times.divide (h : Times a b c) (k : Times (reciprocal a) r s) (u : c.le r) : b.le s := by
  obtain ⟨N,D,n,d,i,j⟩ := h
  obtain ⟨A,B,p,q,f,g⟩ := k
  obtain ⟨C,E,y,z,l⟩ := u
  obtain ⟨X,v⟩ := M.cartesian b.num s.den
  obtain ⟨Y,w⟩ := M.cartesian s.num b.den
  obtain ⟨J,m⟩ := M.cartesian N r.den
  obtain ⟨K,o⟩ := M.cartesian b.num B
  obtain ⟨I,t⟩ := M.cartesian D r.num
  obtain ⟨F,a'⟩ := M.cartesian A b.den
  obtain ⟨H,h'⟩ := M.cartesian r.num D
  have left := product_regroup_middle n q m o
  have right := product_exchange_middle d p t a'
  exact ⟨X,Y,v,w,ZFCModel.trans (product_atMost v o (M.refl_bound _) (sym_bound g))
    (ZFCModel.trans (sym_bound left)
    (ZFCModel.trans (product_atMost m y (small_of_equinum i) (M.refl_bound _))
    (ZFCModel.trans l (ZFCModel.trans (product_atMost z h' (M.refl_bound _) (sym_bound j))
    (ZFCModel.trans (flip_product h' t) (ZFCModel.trans (small_of_equinum right)
      (product_atMost a' w (small_of_equinum f) (M.refl_bound _))))))))⟩

end IU1796.History
