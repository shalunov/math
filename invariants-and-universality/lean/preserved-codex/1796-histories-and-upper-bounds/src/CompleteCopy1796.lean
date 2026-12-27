import CompleteSet1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H : GroupCode M) {Q R S f d b e σ τ i : M.obj}

theorem copy_complete (j : Copy G H i) (l : LinearCopy G H S σ τ d e i)
    (n : CutNorm H Q R f e) (w : CutComplete G d) : CutComplete H e := by
  obtain ⟨a,g,u⟩ := w
  obtain ⟨b,h⟩ := cut_distance H n
  obtain ⟨v,m,_,_,p⟩ := ZFCModel.inverse j.map j.inj j.onto
  have right (x) (hx : M.mem x H.carrier) : M.app i (M.app v x) = x := by
    obtain ⟨y,hy,rfl⟩ := j.onto _ hx
    rw [p _ hy]
  have k {x y} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (r : Radius M) :
      r.small b (M.app i x) (M.app i y) ↔ r.small a x y := by
    rw [h _ _ (j.map.2 _ hx).1 (j.map.2 _ hy).1 r,g _ _ hx hy r,l.distance G H hx hy]
  refine ⟨b,h,?_⟩
  intro z t c
  obtain ⟨y,r,q⟩ := post t m
  have ev {s} (hs : M.mem s M.omega) : M.app i (M.app y s) = M.app z s :=
    (congrArg (M.app i) (q _ hs)).trans (right _ (t.2 _ hs).1)
  obtain ⟨x,hx,bx⟩ := u y r (by
    intro l
    obtain ⟨j,hj,hc⟩ := c l
    refine ⟨j,hj,fun a b ha hb h1 h2 => (k (r.2 _ ha).1 (r.2 _ hb).1 l).mp ?_⟩
    rw [ev ha,ev hb]
    exact hc _ _ ha hb h1 h2)
  refine ⟨_,(j.map.2 _ hx).1,fun l => ?_⟩
  obtain ⟨s,hs,w⟩ := bx l
  refine ⟨s,hs,fun a ha h1 => ?_⟩
  rw [← ev ha]
  exact (k (r.2 _ ha).1 hx l).mpr (w _ ha h1)

theorem signed_unique (s : SignedLine M Q R S)
    (a : SignedAction G Q R S σ τ) (b : SignedAction G Q R S σ i) : τ = i := by
  obtain ⟨D,x,m⟩ := a.action
  obtain ⟨E,y,n⟩ := b.action
  obtain rfl := M.laws.ext _ _ (fun v => (x v).trans (y v).symm)
  apply map_unique m n
  intro w hw
  obtain ⟨z,u,hz,hu,rfl⟩ := (x _).mp hw
  rcases (s _).mp hz with ⟨v,hv,rfl⟩|⟨v,hv,k,rfl⟩
  · exact (a.pos _ _ hv hu).trans (b.pos _ _ hv hu).symm
  exact (a.neg _ _ hv k hu).trans (b.neg _ _ hv k hu).symm

end IU1796.History
