import RationalRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def Narrow (M : ZFCModel.{0}) (e F R x i j : M.obj) :=
  M.atPair R x j ∧ ∀ u z U, M.atPair e i u → z = M.ordered x u →
    M.atPair F z U → ∀ y, M.atPair R y j → M.mem y U

theorem point_bound (cp : M.CountablePower k) (w : WeightLE G t k)
    {d : M.obj} (g : LeftGauge G t d) : M.AtMost G.carrier k := by
  obtain ⟨Q,hq,small⟩ := fractions M
  obtain ⟨e,me,onto⟩ := enumerate (hq.has (twoRadius M)) small
  obtain ⟨P,p⟩ := M.cartesian G.carrier Q
  obtain ⟨F,m,read⟩ := all_balls G g hq p
  obtain ⟨R,refineAt⟩ := w
  obtain ⟨S,s,eq⟩ := cp
  refine ZFCModel.trans (B := S) ?_ (small_of_equinum eq)
  obtain ⟨T,c⟩ := M.relate G.carrier S (push e (push F (M.env R)))
    (fun v => ∀ i j, M.atPair (v 1) i j → Narrow M (v 2) (v 3) (v 4) (v 0) i j)
    (by unfold Narrow; sets16410)
  change M.Rel G.carrier S T (fun x f => ∀ i j, M.atPair f i j → Narrow M e F R x i j) at c
  apply disjoint_codes c
  · intro x hx
    obtain ⟨J,b⟩ := M.relate M.omega k (push e (push F (push R (M.env x))))
      (fun v => Narrow M (v 2) (v 3) (v 4) (v 5) (v 0) (v 1)) (by unfold Narrow; sets16410)
    change M.Rel M.omega k J (Narrow M e F R x) at b
    obtain ⟨f,mf,hf⟩ := ZFCModel.select b (fun i hi => by
      obtain ⟨q,qe⟩ := (hq _).mp (me.2 _ hi).1
      have key := (p _).mpr ⟨x,_,hx,hq.has q,rfl⟩
      have xu := (read _ hx q x).mpr ⟨hx,g.diag x hx q⟩
      obtain ⟨j,V,hj,_,xv,sub,code⟩ := refineAt _ (m.2 _ key).1 _ hx xu
      refine ⟨j,hj,(code _).mp xv,?_⟩
      rintro u _ U iu rfl hit y yj
      rw [← map_at me iu,← qe] at hit
      rw [← map_at m hit]
      exact sub y ((code y).mpr yj))
    exact ⟨f,(s _).mpr mf,fun i j h => map_at mf h ▸ hf i (pair_domain mf h).1⟩
  · intro x y f hx hy hf cx cy
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,q,_,no⟩ := g.separates _ _ hx hy ne
    obtain ⟨i,hi,eq⟩ := onto _ (hq.has q)
    have hit := (((s _).mp hf).2 _ hi).2
    have u := (p _).mpr ⟨x,_,hx,hq.has q,rfl⟩
    have inside := (cx _ _ hit).2 (frac q) _ _ (eq ▸ (me.2 _ hi).2) rfl
      (m.2 _ u).2 y (cy _ _ hit).1
    exact no ((read _ hx q y).mp inside).2

theorem ground_size (gch : M.GCH) (a : Metrizable G t) (w : WeightLE G t M.K) :
    M.AtMost G.carrier M.K := by
  obtain ⟨_,g⟩ := metrize G a
  exact point_bound G (M.ground_sequences gch) w g

/-- The same tests on a subgroup generate precisely the trace topology. -/
theorem restricted_gauge {D : GroupCode M} {s d : M.obj}
    (g : LeftGauge G t d) (h : Restriction G D) (r : TraceTopology M t D.carrier s) :
    LeftGauge D s d := by
  refine ⟨trace_group G g.top h r,
    fun _ _ x y => g.bounded _ _ (h.sub _ x) (h.sub _ y),
    fun _ _ x y => g.upper _ _ (h.sub _ x) (h.sub _ y),
    fun _ _ x y => g.rounded _ _ (h.sub _ x) (h.sub _ y),
    fun _ x => g.diag _ (h.sub _ x),
    fun _ _ x y => g.separates _ _ (h.sub _ x) (h.sub _ y),
    fun _ _ x y => g.symm _ _ (h.sub _ x) (h.sub _ y),
    fun _ _ _ x y z => g.triangle _ _ _ (h.sub _ x) (h.sub _ y) (h.sub _ z),?_,?_,?_⟩
  · intro a x y ha hx hy q
    rw [h.prod _ _ ha hx,h.prod _ _ ha hy]
    exact g.left _ _ _ (h.sub _ ha) (h.sub _ hx) (h.sub _ hy) q
  · intro x hx q
    obtain ⟨U,hu,c⟩ := g.balls _ (h.sub _ hx) q
    obtain ⟨V,hv,v⟩ := trace_open r hu
    refine ⟨V,hv,fun y => (v y).trans (and_congr_right fun hy => ?_)⟩
    exact (c y).trans ⟨And.right,fun hit => ⟨h.sub _ hy,hit⟩⟩
  · intro x hx U hu xu
    obtain ⟨V,hv,xv,loc⟩ := ((r U).mp hu).2 _ xu
    obtain ⟨q,c⟩ := g.basis _ (h.sub _ hx) _ hv xv
    exact ⟨q,fun y hy e => loc _ hy (c y (h.sub _ hy) e)⟩

end IU1796.Ground
