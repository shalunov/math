import NormDistance1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c r : Radius M} {Q R x f : M.obj}

theorem cancel_block {A B N Z L D J P : M.obj}
    (left : M.Product A B D) (right : M.Product B N J) (base : M.Product D N P)
    (term : M.Product A Z L) (scale : M.Equinum J Z) : M.Equinum P L := by
  obtain ⟨F,f⟩ := M.cartesian A J
  exact equinum_transitive (product_associate left right base f)
    (product_equinum f term (antisymm (M.refl_bound _) (M.refl_bound _)) scale)

theorem Times.cancel (p : Times (reciprocal a) r b) (t : Times a b c) : c.le r := by
  obtain ⟨N,D,n,d,i,j⟩ := p
  obtain ⟨C,E,u,v,k,l⟩ := t
  obtain ⟨A,w⟩ := M.cartesian a.num a.den
  obtain ⟨B,f'⟩ := M.cartesian a.den a.num
  obtain ⟨H,h⟩ := M.cartesian A r.num
  obtain ⟨I,m⟩ := M.cartesian B r.den
  have e := equinum_transitive (cancel_block w n h u i) k
  have g := equinum_transitive (cancel_block f' d m v j) l
  obtain ⟨X,s⟩ := M.cartesian c.num r.den
  obtain ⟨Y,q⟩ := M.cartesian r.num c.den
  obtain ⟨Z,z⟩ := M.cartesian H r.den
  obtain ⟨T,b'⟩ := M.cartesian A r.den
  obtain ⟨L,y⟩ := M.cartesian r.num T
  have eq := product_regroup_middle h b' z y
  exact ⟨X,Y,s,q,ZFCModel.trans (product_atMost s z (sym_bound e) (M.refl_bound _))
    (ZFCModel.trans (small_of_equinum eq) (product_atMost y q (M.refl_bound _)
      (ZFCModel.trans (product_atMost b' m (flip_product w f') (M.refl_bound _))
        (small_of_equinum g))))⟩

theorem small_factor (a r : Radius M) : ∃ b c, Times a b c ∧ Strict c r := by
  obtain ⟨s,t⟩ := smaller_radius r
  obtain ⟨b,p⟩ := times_exists (reciprocal a) s
  obtain ⟨c,u⟩ := times_exists a b
  exact ⟨b,c,u,t.left (Times.cancel p u)⟩

theorem RealOp.zero_right (g : RealOp M Q R f Times) (r : CutLine M Q R)
    (hx : M.mem x R) : joinVal M f x Q = Q := by
  have o := (r _).mpr (zero_cut g.1)
  refine M.laws.ext _ _ (fun z => ⟨((r _).mp (g.closed hx o)).sub _,?_⟩)
  intro hz
  obtain ⟨v,rfl⟩ := (g.1 _).mp hz
  obtain ⟨a,k⟩ := ((r _).mp hx).finite
  obtain ⟨b,c,t,h⟩ := small_factor a v
  exact (g.2.2 _ _ hx o v).mpr ⟨a,b,c,k,g.1.has b,t,h⟩

end IU1796.History
