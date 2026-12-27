import EdgeBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f g P x y d : M.obj} {a b c r s h i t w v z : Radius M}

theorem Exponent.grid_upper (e : Exponent M Q R T U p f P)
    (hl : h.den = d) (hu : i.den = d)
    (no : ¬M.mem (frac h) p) (yes : M.mem (frac i) p)
    (m : M.mem (frac b) p) (n : ¬M.mem (frac a) p)
    (k : RootTest M U c b w) (j : RootTest M U c a w)
    (q : raised M U w d = frac v) :
    ∃ u, EdgePick M U c h i u ∧ Strict u v := by
  have tab : Tables M Q T U := ⟨e.fractions,e.rows⟩
  have cut := (e.line _).mp e.cut
  rcases radius_le_total (unitRadius M) c with lt|lt
  · have l := (radius_le_total h b).resolve_right (fun t' => no (cut.upper _ _ t' m))
    obtain ⟨u,v',p1,p2,s'⟩ := (tab.root_compare l).1 lt k
    rw [hl] at p2
    obtain rfl := same_radius (p2.symm.trans q)
    exact ⟨u,.inl p1,s'⟩
  have l := (radius_le_total a i).resolve_right (fun t' => n (cut.upper _ _ t' yes))
  obtain ⟨u,v',p1,p2,s'⟩ := (tab.root_compare l).2 lt j
  rw [hu] at p2
  obtain rfl := same_radius (p2.symm.trans q)
  exact ⟨u,.inr p1,s'⟩

theorem Exponent.pair_obstruction (e : Exponent M Q R T U p f P)
    (hx : M.mem x R) (hy : M.mem y R)
    (ha : M.mem (frac a) x) (hb : M.mem (frac b) y) (op : Times a b c)
    (hm : M.mem (frac h) p) (hn : ¬M.mem (frac i) p)
    (k : RootTest M U c h w) (j : RootTest M U c i w)
    {r' s'} (nr : ¬M.mem (frac r') (M.app P x)) (ns : ¬M.mem (frac s') (M.app P y))
    (kr : Strict r r') (ks : Strict s s') (o : Times r s z) (l : Strict w z) : False := by
  have m : Tables M Q T U := ⟨e.fractions,e.rows⟩
  obtain ⟨t,tw,ht,g,gap⟩ := factor_between l
  obtain ⟨A,u⟩ := control_factor a
  obtain ⟨B,q⟩ := control_factor b
  obtain ⟨C,cc⟩ := times_exists A B
  obtain ⟨D,H,hd,ne,nv,le⟩ := m.big_power ht C
  obtain ⟨α,β,d1,d2,si,lo,hi⟩ := e.grid hd ne
  obtain ⟨R',r1⟩ := m.value r hd
  obtain ⟨S',s1⟩ := m.value s hd
  obtain ⟨Z,z1⟩ := m.value z hd
  obtain ⟨W,w1⟩ := m.value w hd
  obtain ⟨TW,t1⟩ := m.value tw hd
  obtain ⟨X1,x1,g1⟩ := e.edge_pick d1 d2 lo hi hx ha kr nr r1
  obtain ⟨X2,x2,g2⟩ := e.edge_pick d1 d2 lo hi hy hb ks ns s1
  obtain ⟨X3,x3,g3⟩ := e.grid_upper d1 d2 lo hi hm hn k j w1
  obtain ⟨J,tj⟩ := times_exists X1 X2
  obtain ⟨E,te⟩ := times_exists C X3
  have b1 := (m.multiply o hd r1 s1 z1).monotone tj g1 g2
  have b2 := edge_pair m si op u q cc x1 x2 x3 tj te
  have b3 := te.monotone (m.multiply g hd nv w1 t1) le g3.1
  exact (m.rise gap hd ne t1 z1).2 (le_radius b1 (le_radius b2 b3))

theorem Exponent.times_lower (e : Exponent M Q R T U p f P) (bop : RealOp M Q R g Times)
    (hx : M.mem x R) (hy : M.mem y R) :
    M.sub (M.app P (joinVal M g x y)) (joinVal M g (M.app P x) (M.app P y)) := by
  have m : Tables M Q T U := ⟨e.fractions,e.rows⟩
  intro i' hi'
  obtain ⟨o',rfl⟩ := (e.fractions _).mp (((e.line _).mp (e.map.2 _ (bop.closed hx hy)).1).sub _ hi')
  apply Classical.byContradiction
  intro no
  obtain ⟨w',o,d',u,v,l,r,s,j,k⟩ := (e.upper _ (bop.closed hx hy) _).mp hi'
  obtain ⟨a',b',c',ha,hb,q,t'⟩ := (bop.2.2 _ _ hx hy _).mp l
  obtain ⟨r',s',z',nr,ns,y',g'⟩ := bop.lower_product e.line m
    (e.map.2 _ hx).1 (e.map.2 _ hy).1 o no
  obtain ⟨i,j',z'',ki,kj,p1,p2⟩ := m.shrink_pair g' y'
  exact e.pair_obstruction hx hy ha hb q r s (m.root_base t'.1 j) (m.root_base t'.1 k)
    nr ns ki kj p1 p2

end IU1796.History
