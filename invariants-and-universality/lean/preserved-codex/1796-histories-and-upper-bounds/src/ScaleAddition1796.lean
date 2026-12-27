import ScaleBlocks1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c r s t u v : Radius M} {Q R x y z w f : M.obj}

theorem distribute_factor (p : Times t a r) (q : Times t b s) (k : Times t c u)
    (h : a.sum b c) (l : r.sum s v) : v.le u := by
  obtain ⟨A,B,C,D,a',b',m,d,mc,dc⟩ := radius_sum_costSum _ _ _ h
  obtain ⟨E,F,G,H,e,g,o,j,mv,dv⟩ := radius_sum_costSum _ _ _ l
  obtain ⟨N,n⟩ := M.cartesian t.num t.den
  obtain ⟨Z,z⟩ := M.cartesian t.den t.den
  obtain ⟨Y,y⟩ := M.cartesian N A
  obtain ⟨L,x'⟩ := M.cartesian N B
  obtain ⟨J,x⟩ := M.cartesian Z D
  obtain ⟨K,a1⟩ := M.cartesian N C
  obtain ⟨D',d'⟩ := M.cartesian b.den a.den
  obtain ⟨J',x1⟩ := M.cartesian Z D'
  obtain ⟨H',j'⟩ := M.cartesian s.den r.den
  have f1 := scale_components p q n z a' d y x e j
  have f2 := scale_components q p n z b' d' x' x1 g j'
  have fn := finite_radius_product t.numNat t.denNat n
  obtain ⟨V,_,tag⟩ := finite_tagged_sum
    (finite_product y fn (finite_radius_product a.numNat b.denNat a'))
    (finite_product x' fn (finite_radius_product b.numNat a.denNat b'))
  have num := equinum_transitive (left_tagged_product_distribution m y x' a1 tag)
    (equinum_transitive (tagged_equinum tag o f1.1 f2.1) mv)
  have den := equinum_transitive f1.2 dv
  obtain ⟨P,S,p1,p2,u1,u2⟩ := k
  obtain ⟨P',r1⟩ := M.cartesian t.num C
  obtain ⟨S',r2⟩ := M.cartesian t.den D
  obtain ⟨U,v1⟩ := M.cartesian t.den u.num
  obtain ⟨W,v2⟩ := M.cartesian t.den u.den
  exact clear_factor v1 v2
    (unscale_block n a1 r1 v1 (equinum_transitive (product_equinum r1 p1 (same_card M _) mc) u1) num)
    (unscale_block z x r2 v2 (equinum_transitive (product_equinum r2 p2 (same_card M _) dc) u2) den)

theorem Inflates.plus (a' : Inflates M x z t) (b' : Inflates M y w t)
    (k : RealOp M Q R f Radius.sum)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) (hw : M.mem w R) :
    Inflates M (joinVal M f x y) (joinVal M f z w) t := by
  intro i j g l
  obtain ⟨α,β,γ,h1,h2,d,e⟩ := (k.2.2 _ _ hx hy _).mp l
  obtain ⟨r,p⟩ := times_exists t α
  obtain ⟨s,q⟩ := times_exists t β
  obtain ⟨u,h⟩ := times_exists t γ
  obtain ⟨v,m⟩ := radius_sum_exists r s
  exact (k.2.2 _ _ hz hw _).mpr
    ⟨r,s,v,a' _ _ p h1,b' _ _ q h2,m,(h.increasing g e).left (distribute_factor p q h d m)⟩

end IU1796.History
