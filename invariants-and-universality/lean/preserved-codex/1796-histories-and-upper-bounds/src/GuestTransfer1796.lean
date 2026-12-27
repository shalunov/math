import NameRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D E J : GroupCode M) {W U t d v b e f h l s : M.obj} {c : Radius M}

theorem large_near (g : LeftGauge G t d) (p : PowerAlgebra G D W)
    (u : MaxFIP M W U) (m : LimitTests D d U b)
    {x y} (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (a : Large M U (fun Y => M.app x Y = M.app y Y)) : Near M b x y := by
  intro q
  obtain ⟨A,a',k⟩ := a
  refine (m _ _ hx hy q).mpr ⟨A,a',fun Y w => ?_⟩
  dsimp only
  rw [← k _ w]
  exact g.diag _ ((p.map _ hx).2 _ (u.sub a' _ w)).1 q

theorem guest_transfer (g : LeftGauge G t d) (p : PowerAlgebra G D W)
    (u : MaxFIP M W U) (m : LimitTests D d U b)
    (j : Separation D E b f) (cuts : QuotientCuts D b e f c) (host : LeftGauge E v e)
    (source : GroupTopology J s) (a : TopEmbedding J G s t h)
    (row : RowLift G D (U := U) J.carrier h d l) : Receives J E s v := by
  have into := a.1.1.1
  have ml := row.map
  have q := j.reps
  obtain ⟨r,mr,push'⟩ := post ml q.map
  have test (x y) (hx : M.mem x J.carrier) (hy : M.mem y J.carrier) (z : Radius M) :
      z.small b (M.app l x) (M.app l y) ↔ z.small d (M.app h x) (M.app h y) :=
    (m _ _ (ml.2 _ hx).1 (ml.2 _ hy).1 z).trans (row.test _ _ hx hy z).symm
  have localIso (x y) (hx : M.mem x J.carrier) (hy : M.mem y J.carrier)
      (z : Radius M) (le : z.le c) :
      z.small e (M.app r x) (M.app r y) ↔ z.small d (M.app h x) (M.app h y) := by
    rw [push' _ hx,push' _ hy,cuts _ _ (ml.2 _ hx).1 (ml.2 _ hy).1]
    have i := (into.2 _ hx).1
    have k := (into.2 _ hy).1
    constructor
    · rintro (n|⟨w,a',y'⟩)
      · exact (n le).elim
      exact g.upper _ _ i k w z a'.1 ((test _ _ hx hy w).mp y')
    · intro y'
      obtain ⟨w,o,n,w'⟩ := g.rounded _ _ i k z y'
      exact .inr ⟨w,⟨o,n⟩,(test _ _ hx hy w).mpr w'⟩
  refine ⟨r,⟨⟨mr,?_,?_⟩,?_⟩,?_,?_⟩
  · rw [push' _ J.unit_mem,← j.hom.2.1]
    exact (q.equal _ _ (ml.2 _ J.unit_mem).1 D.unit_mem).mpr
      (large_near G D g p u m (ml.2 _ J.unit_mem).1 D.unit_mem
        (row.unit _ J.unit_mem a.1.1.2.1))
  · intro x y hx hy
    have xy := product_mem J hx hy
    have ix := (ml.2 _ hx).1
    have iy := (ml.2 _ hy).1
    rw [push' _ xy,push' _ hx,push' _ hy,← j.hom.2.2 _ _ ix iy]
    exact ((q.equal _ _ (product_mem D ix iy) (ml.2 _ xy).1).mpr
      (large_near G D g p u m (product_mem D ix iy) (ml.2 _ xy).1
        (row.product _ _ _ hx hy xy (a.1.1.2.2 _ _ hx hy).symm))).symm
  · intro x y hx hy eq
    rw [push' _ hx,push' _ hy] at eq
    have n := (q.equal _ _ (ml.2 _ hx).1 (ml.2 _ hy).1).mp eq
    apply a.1.2 _ _ hx hy
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,z,_,no⟩ := g.separates _ _ (into.2 _ hx).1 (into.2 _ hy).1 bad
    exact no ((test _ _ hx hy z).mp (n z))
  · intro V hv x hx hit
    obtain ⟨z,sub⟩ := host.basis _ (mr.2 _ hx).1 _ hv hit
    obtain ⟨w,lo,le⟩ := meet_radius z c
    have i := (into.2 _ hx).1
    obtain ⟨B,hB,b'⟩ := g.balls _ i w
    obtain ⟨T,hT,e',k⟩ := a.2.1 _ hB x hx ((b' _).mpr ⟨i,g.diag _ i w⟩)
    refine ⟨T,hT,e',fun y hy => ?_⟩
    have l' := source.subsets _ hT _ hy
    exact sub _ (mr.2 _ l').1 (host.upper _ _ (mr.2 _ hx).1 (mr.2 _ l').1 w z lo
      ((localIso _ _ hx l' w le).mpr ((b' _).mp (k _ hy)).2))
  · intro V hv x hx hit
    obtain ⟨B,hB,o,k⟩ := a.2.2 _ hv x hx hit
    obtain ⟨z,sub⟩ := g.basis _ (into.2 _ hx).1 _ hB o
    obtain ⟨w,lo,le⟩ := meet_radius z c
    have i := (mr.2 _ hx).1
    obtain ⟨T,hT,b'⟩ := host.balls _ i w
    refine ⟨T,hT,(b' _).mpr ⟨i,host.diag _ i w⟩,fun y hy t' => ?_⟩
    exact k _ hy (sub _ (into.2 _ hy).1 (g.upper _ _ (into.2 _ hx).1 (into.2 _ hy).1
      w z lo ((localIso _ _ hx hy w le).mp ((b' _).mp t').2)))

end IU1796.History
