import DirectRepresentation1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f T U p P x : M.obj} {a b : Radius M}

theorem Tables.first (t : Tables M Q T U) (a : Radius M) : raised M U a M.one = frac a := by
  obtain ⟨u,k⟩ := t.value a (unitRadius M).numNat
  have eq := (t.pow.step t.base M.laws.infinity.1.1 (t.zero a) k).unique (Times.one a).swap
  subst u
  exact k

theorem Tables.root_first (t : Tables M Q T U) (h : Strict a b) :
    RootTest M U a (unitRadius M) b :=
  ⟨a,b,t.first a,t.first b,h⟩

theorem Exponent.zero (e : Exponent M Q R T U p f P) : M.app P Q = Q := by
  have t : Tables M Q T U := ⟨e.fractions,e.rows⟩
  have z := (e.line _).mpr (zero_cut e.fractions)
  have hp := (e.line _).mp e.cut
  obtain ⟨c,hc,no⟩ := e.gt
  have lo : (unitRadius M).le (twoRadius M) :=
    le_numerator (M := M) (i := M.one) (j := M.two) (D := M.one)
      (fun _ k => (M.mem_succ _ _).mpr (.inl k)) (unitRadius M).numNat (twoRadius M).numNat
      (unitRadius M).denNat (M.succ_ne _) (M.succ_ne _) (M.succ_ne _)
  obtain ⟨b,hb⟩ := hp.finite
  have l := le_radius lo hc.1
  have j : c.le b := (radius_le_total _ _).resolve_right (fun m => no (hp.upper _ _ m hb))
  refine M.laws.ext _ _ (fun r => ⟨((e.line _).mp (e.map.2 _ z).1).sub _,?_⟩)
  intro hr
  obtain ⟨s,rfl⟩ := (e.fractions _).mp hr
  obtain ⟨w,k⟩ := smaller_radius s
  obtain ⟨v,m,g⟩ := meet_radius (unitRadius M) w
  obtain ⟨u,h⟩ := smaller_radius v
  have p1 := t.root_first (h.right g)
  have p2 := le_radius h.1 m
  exact (e.upper _ z _).mpr ⟨w,k,u,b,c,e.fractions.has u,hb,no,
    (t.root_compare (le_radius l j)).2 p2 p1,(t.root_compare l).2 p2 p1⟩


end IU1796.History
