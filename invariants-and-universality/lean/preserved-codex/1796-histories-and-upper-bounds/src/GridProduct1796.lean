import ProductSeparation1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P g x y d : M.obj} {a b c r s t h i : Radius M}

theorem shrink_factor (lt : Strict (unitRadius M) t) (a : Radius M) :
    ∃ b c, Strict b a ∧ Times t b c ∧ a.le c := by
  obtain ⟨b,u⟩ := times_exists (reciprocal t) a
  obtain ⟨c,v⟩ := times_exists t b
  have l := Times.cancel u v
  exact ⟨b,c,((Times.one _).swap.increasing v.swap lt).right l,v,(Times.cancel_both u v).1⟩

theorem Tables.shrink_pair (m : Tables M Q T U) (h : Strict r c) (k : Times a b c) :
    ∃ i j u, Strict i a ∧ Strict j b ∧ Times i j u ∧ Strict r u := by
  obtain ⟨t,w,v,p,q⟩ := factor_between h
  obtain ⟨d,s,l,e,n⟩ := m.square_small v
  obtain ⟨i,g,hi,pi,ki⟩ := shrink_factor l a
  obtain ⟨j,o,hj,pj,kj⟩ := shrink_factor l b
  obtain ⟨u,y⟩ := times_exists i j
  obtain ⟨z,z'⟩ := times_exists g o
  have no : ¬u.le r := fun f' =>
    q.2 (le_radius (k.monotone z' ki kj) ((Times.mix pi pj e y z').monotone p n.1 f'))
  exact ⟨i,j,u,hi,hj,y,(radius_le_total _ _).resolve_right no,no⟩

theorem Tables.big_power (m : Tables M Q T U) (h : Strict (unitRadius M) t) (a : Radius M) :
    ∃ d b, M.mem d M.omega ∧ d ≠ M.empty ∧ raised M U t d = frac b ∧ a.le b := by
  obtain ⟨n,b,k,w,no⟩ := m.unbounded h a
  obtain ⟨z,v⟩ := m.value t (M.laws.infinity.1.2 _ k)
  exact ⟨_,z,M.laws.infinity.1.2 _ k,M.succ_ne _,v,
    le_radius ((radius_le_total _ _).resolve_right no)
      ((Times.one b).monotone (m.pow.step m.base k w v) h.1 (radius_self _))⟩

def EdgePick (M : ZFCModel.{0}) (U : M.obj) (a l u b : Radius M) :=
  raised M U a l.num = frac b ∨ raised M U a u.num = frac b

theorem Exponent.edge_pick (e : Exponent M Q R T U p f P)
    (hl : h.den = d) (hu : i.den = d)
    (no : ¬M.mem (frac h) p) (yes : M.mem (frac i) p)
    (hx : M.mem x R) (ha : M.mem (frac a) x)
    (k : Strict r s) (n : ¬M.mem (frac s) (M.app P x))
    (v : raised M U r d = frac b) :
    ∃ c, EdgePick M U a h i c ∧ b.le c := by
  have m : Tables M Q T U := ⟨e.fractions,e.rows⟩
  obtain ⟨l,yl⟩ := m.value a h.numNat
  obtain ⟨u,yu⟩ := m.value a i.numNat
  rcases radius_le_total b l with g|g
  · exact ⟨l,.inl yl,g⟩
  by_cases le : b.le l
  · exact ⟨l,.inl yl,le⟩
  refine ⟨u,.inr yu,Classical.byContradiction (fun bad => n ((e.upper _ hx s).mpr ?_))⟩
  exact ⟨r,k,a,i,h,ha,yes,no,⟨u,b,yu,hu.symm ▸ v,(radius_le_total _ _).resolve_right bad,bad⟩,
    ⟨l,b,yl,hl.symm ▸ v,g,le⟩⟩

end IU1796.History
