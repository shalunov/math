import FractionLanguage1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {Q d : M.obj}

theorem gauge_rules (h : Fractions M Q) (g : LeftGauge G t d) :
    DistanceRules M M.empty M.one (frac (twoRadius M)) Q G.carrier G.mul d ∧
    BallRules M Q G.carrier d t := by
  refine ⟨⟨fun _ _ hx hy => test_iff.mpr (g.bounded _ _ hx hy),?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro x y u v hx hy hu hv le hit
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain ⟨r,rfl⟩ := (h _).mp hv
    exact test_iff.mpr (g.upper _ _ hx hy q r (below_iff.mp le) (test_iff.mp hit))
  · intro x y u hx hy hu hit
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain ⟨r,le,lt,p⟩ := g.rounded _ _ hx hy _ (test_iff.mp hit)
    exact ⟨_,h.has r,below_iff.mpr le,fun e => lt (below_iff.mp e),test_iff.mpr p⟩
  · intro x u hx hu
    obtain ⟨q,rfl⟩ := (h _).mp hu
    exact test_iff.mpr (g.diag _ hx q)
  · intro x y hx hy ne
    obtain ⟨q,r,sum,no⟩ := g.separates _ _ hx hy ne
    exact ⟨_,_,h.has q,h.has r,addTest_iff.mpr sum,fun e => no (test_iff.mp e)⟩
  · intro x y u hx hy hu hit
    obtain ⟨q,rfl⟩ := (h _).mp hu
    exact test_iff.mpr (g.symm _ _ hx hy q (test_iff.mp hit))
  · intro x y z u v w hx hy hz hu hv hw sum xy yz
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain ⟨r,rfl⟩ := (h _).mp hv
    obtain ⟨s,rfl⟩ := (h _).mp hw
    exact test_iff.mpr (g.triangle _ _ _ hx hy hz q r s (addTest_iff.mp sum)
      (test_iff.mp xy) (test_iff.mp yz))
  · intro a x y b c u ha hx hy ab ac hu
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain rfl := (mult_iff G ha hx).mp ab
    obtain rfl := (mult_iff G ha hy).mp ac
    exact test_iff.trans ((g.left _ _ _ ha hx hy q).trans test_iff.symm)
  · intro x u hx hu
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain ⟨U,hU,c⟩ := g.balls _ hx q
    exact ⟨U,hU,fun y => (c y).trans (and_congr_right' test_iff.symm)⟩
  · intro x V hx hv xv
    obtain ⟨q,c⟩ := g.basis _ hx _ hv xv
    exact ⟨_,h.has q,fun y hy e => c y hy (test_iff.mp e)⟩

theorem rules_gauge (h : Fractions M Q) (a : GroupTopology G t)
    (u : DistanceRules M M.empty M.one (frac (twoRadius M)) Q G.carrier G.mul d)
    (v : BallRules M Q G.carrier d t) : LeftGauge G t d := by
  obtain ⟨bound,upper,round,diag,sep,sym,tri,left⟩ := u
  refine ⟨a,fun x y hx hy => test_iff.mp (bound x y hx hy),
    fun x y hx hy q r le hit => test_iff.mp (upper x y _ _ hx hy (h.has q) (h.has r)
      (below_iff.mpr le) (test_iff.mpr hit)),?_,
    fun x hx q => test_iff.mp (diag x _ hx (h.has q)),?_,
    fun x y hx hy q hit => test_iff.mp (sym x y _ hx hy (h.has q) (test_iff.mpr hit)),?_,?_,?_,?_⟩
  · intro x y hx hy q hit
    obtain ⟨z,hz,le,lt,p⟩ := round x y _ hx hy (h.has q) (test_iff.mpr hit)
    obtain ⟨r,rfl⟩ := (h _).mp hz
    exact ⟨r,below_iff.mp le,fun e => lt (below_iff.mpr e),test_iff.mp p⟩
  · intro x y hx hy ne
    obtain ⟨z,w,hz,hw,sum,no⟩ := sep x y hx hy ne
    obtain ⟨q,rfl⟩ := (h _).mp hz
    obtain ⟨r,rfl⟩ := (h _).mp hw
    exact ⟨q,r,addTest_iff.mp sum,fun e => no (test_iff.mpr e)⟩
  · intro x y z hx hy hz q r s sum xy yz
    exact test_iff.mp (tri x y z _ _ _ hx hy hz (h.has q) (h.has r) (h.has s)
      (addTest_iff.mpr sum) (test_iff.mpr xy) (test_iff.mpr yz))
  · intro b x y hb hx hy q
    exact test_iff.symm.trans ((left b x y _ _ _ hb hx hy ((mult_iff G hb hx).mpr rfl)
      ((mult_iff G hb hy).mpr rfl) (h.has q)).trans test_iff)
  · intro x hx q
    obtain ⟨U,hu,r⟩ := v.1 _ _ hx (h.has q)
    exact ⟨U,hu,fun y => (r y).trans (and_congr_right' test_iff)⟩
  · intro x hx U hu xu
    obtain ⟨z,hz,r⟩ := v.2 x U hx hu xu
    obtain ⟨q,rfl⟩ := (h _).mp hz
    exact ⟨q,fun y hy hit => r y hy (test_iff.mpr hit)⟩

/-- Topology is recoverable from the distance graph, without retaining
    an arbitrary extra parameter for the set of all opens. -/
theorem topology_unique {s : M.obj} (g : LeftGauge G t d) (j : LeftGauge G s d) : t = s := by
  have mono {a b} (u : LeftGauge G a d) (v : LeftGauge G b d) : M.sub a b := by
    intro U hu
    apply open_if_local G v.top
    intro x hx
    have xg := u.top.subsets _ hu _ hx
    obtain ⟨q,r⟩ := u.basis _ xg _ hu hx
    obtain ⟨V,hv,c⟩ := v.balls _ xg q
    exact ⟨V,hv,(c _).mpr ⟨xg,u.diag _ xg q⟩,fun y hy =>
      r y ((c y).mp hy).1 ((c y).mp hy).2⟩
  exact M.laws.ext t s fun U => ⟨mono g j U,mono j g U⟩

end IU1796.Ground
