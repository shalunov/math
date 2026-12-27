import GroupCardinals1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {x : MagnitudeCut s} {Q R T U f P p : M.obj}

theorem lower_two (e : Exponent M Q R T U p f P) {b : Radius M} (h : M.mem (frac b) p) :
    (twoRadius M).le b := by
  obtain ⟨z,l,k⟩ := e.gt
  exact le_radius l.1 ((radius_le_total _ _).resolve_right
    (fun z' => k (((e.line _).mp e.cut).upper _ _ z' h)))

theorem curve_square (o : Curve s) (h : 1 ≤ x) : x*x ≤ o.atCut x := by
  have e := o.exponent
  have t : Tables M s.Q o.T o.U := ⟨e.fractions,e.rows⟩
  intro i hi
  obtain ⟨r,rfl⟩ := (e.fractions _).mp (((e.line _).mp (o.atCut x).valid).sub _ hi)
  obtain ⟨w,k,u,_,_,v,z,_,l,_⟩ := (e.upper _ x.valid _).mp hi
  obtain ⟨a,b,q,y,d⟩ := (t.root_compare (lower_two e z)).1 (val_one_above x h u v) l
  have eq := same_radius (y.symm.trans (t.first w))
  subst b
  exact (s.coeff.times.2.2 _ _ x.valid x.valid r).mpr
    ⟨u,u,a,v,v,t.pow.step t.base (unitRadius M).numNat (t.first u) q,d.right k.1⟩

theorem doubled_power {c v : Radius M} (t : Tables M Q T U) (hc : Strict (twoRadius M) c)
    (p : raised M U (twoRadius M) M.two = frac v) :
    ∃ x y, raised M U v c.den = frac x ∧ raised M U (twoRadius M) c.num = frac y ∧ Strict x y := by
  obtain ⟨i,A,hi,g,w,m⟩ := t.tower (twoRadius M).numNat c.denNat p
  obtain ⟨B,q⟩ := M.cartesian c.num M.one
  obtain ⟨C,s⟩ := M.cartesian M.one c.num
  have rev := equinum_transitive (flip_card q s) (singleton_product_cardinal s)
  have no : ¬M.AtMost c.num i := by
    intro l
    exact hc.2 ⟨_,_,q,g,ZFCModel.trans (small_of_equinum rev) (ZFCModel.trans l (sym_bound w))⟩
  have j : M.mem i c.num := (ord_compare (ord_mem M.omega_ord hi) (ord_mem M.omega_ord c.numNat)).resolve_left
    (fun h => no (sub_bound h))
  obtain ⟨x,hx⟩ := t.value (twoRadius M) hi
  obtain ⟨z,hz⟩ := t.value (twoRadius M) (M.laws.infinity.1.2 _ hi)
  obtain ⟨y,hy⟩ := t.value (twoRadius M) c.numNat
  have v := t.pow.step t.base hi hx hz
  have l : M.sub (M.succ i) c.num := by
    intro h hh
    rcases (M.mem_succ _ _).mp hh with e|rfl
    · exact M.omega_ord.2.1 _ c.numNat _ j _ e
    exact j
  have u := (t.order (M.laws.infinity.1.2 _ hi) c.numNat (sub_bound l) hz hy).1 (unit_le_two M)
  exact ⟨x,y,m.symm.trans hx,hy,
    (((Times.one x).swap.increasing v.swap (unit_increment (unit_sum M))).right u)⟩

end IU1796.Lower
