import PowerValues1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n : M.obj} {a b c r s t x y z : Radius M}

theorem block_pair {A B C D E F G H I J K L : M.obj}
    (p : M.Product A B E) (q : M.Product C D F)
    (u : M.Product A C G) (v : M.Product B D H)
    (i : M.Equinum E I) (j : M.Equinum F J) (k : M.Equinum G K) (l : M.Equinum H L)
    {P R : M.obj} (h : M.Product I J P) (w : M.Product K L R) : M.Equinum P R := by
  obtain ⟨S,m⟩ := M.cartesian E F
  obtain ⟨Y,o⟩ := M.cartesian G H
  exact equinum_transitive (card_back (product_equinum m h i j))
    (equinum_transitive (quad_interleave p q u v m o) (product_equinum o w k l))

theorem Times.mix (a1 : Times a b c) (a2 : Times r s t)
    (a3 : Times a r x) (a4 : Times b s y) (a5 : Times c t z) : Times x y z := by
  obtain ⟨_,_,p,h,i,m⟩ := a1
  obtain ⟨_,_,q,g,j,o⟩ := a2
  obtain ⟨_,_,u,d,k,e⟩ := a3
  obtain ⟨_,_,v,f,l,w⟩ := a4
  obtain ⟨_,_,nh,dh,nt,dt⟩ := a5
  obtain ⟨P,r'⟩ := M.cartesian x.num y.num
  obtain ⟨Y,s'⟩ := M.cartesian x.den y.den
  exact ⟨P,Y,r',s',equinum_transitive (block_pair u v p q k l i j r' nh) nt,
    equinum_transitive (block_pair d f h g e w m o s' dh) dt⟩

theorem Times.reorder (p : Times a b c) (q : Times r b s) (v : Times r c t) : Times a s t :=
  Times.mix (Times.one r) p (Times.one a) q v

end IU1796.History
