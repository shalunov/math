import FinitePowerTotal1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f Z n j b x y z Y u : M.obj}

theorem RealOp.add_bound (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) : M.sub (joinVal M f x y) y := by
  intro t ht
  obtain ⟨r,rfl⟩ := (a.1 _).mp (((c _).mp (a.closed hx hy)).sub _ ht)
  obtain ⟨i,k,w,_,h,o,g⟩ := (a.2.2 _ _ hx hy r).mp ht
  exact ((c _).mp hy).upper _ _ (le_radius (sum_lower (reverse_sum o)) g.1) h

theorem RealOp.add_zero_left (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hy : M.mem y R) : joinVal M f Q y = y := by
  have z' := (c _).mpr (zero_cut a.1)
  have g := (c _).mp hy
  refine M.laws.ext _ _ (fun t => ⟨a.add_bound c z' hy _,?_⟩)
  intro ht
  obtain ⟨r,rfl⟩ := (a.1 _).mp (g.sub _ ht)
  obtain ⟨k,o,j'⟩ := g.round _ ht
  obtain ⟨v,l,e⟩ := o.between
  obtain ⟨b',w,h,m⟩ := radius_positive_slack v k l.1 l.2
  exact (a.2.2 _ _ z' hy r).mpr ⟨b',k,w,a.1.has _,j',reverse_sum h,e.left m⟩

theorem finite_total (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (l : M.Map b Z R) (v : SupportOf M Z Q b Y) (s : FiniteSet M Y) :
    ∃ z, M.mem z R ∧ Total M M.empty M.omega Z Q R f b z := by
  obtain ⟨n,hn,p⟩ := s
  obtain ⟨j,m,i,o⟩ := card_back p
  have t := widen m (s := fun _ h => ((v _).mp h).1)
  obtain ⟨u,h⟩ := accumulation c a t l
  refine ⟨_,(h.1.2 _ hn).1,n,j,u,hn,⟨⟨t,i⟩,?_⟩,h,(h.1.2 _ hn).2⟩
  intro k hk
  constructor
  · intro no
    obtain ⟨d,hd,x⟩ := o _ ((v _).mpr ⟨hk,fun q => no (q ▸ (l.2 _ hk).2)⟩)
    exact ⟨d,hd,x ▸ (m.2 _ hd).2⟩
  · rintro ⟨_,_,g⟩ p'
    exact ((v _).mp (pair_domain m g).2).2 (map_at l p')

theorem Accumulates.step (h : Accumulates M M.empty M.omega Q R f n j b u)
    (a : RealOp M Q R f Radius.sum) (m : M.Map j n Z) (l : M.Map b Z R)
    {i} (hi : M.mem i n) (k : M.mem i M.omega) :
    M.app u (M.succ i) = joinVal M f (M.app u i) (M.app b (M.app j i)) :=
  ((a.read (h.1.2 _ k).1 (l.2 _ (m.2 _ hi).1).1).mp
    (h.2.2 _ _ _ _ _ _ hi rfl (m.2 _ hi).2 (l.2 _ (m.2 _ hi).1).2
      (h.1.2 _ k).2 (h.1.2 _ (M.laws.infinity.1.2 _ k)).2)).symm

end IU1796.History
