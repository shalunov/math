import ScanIncrement1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R Z f n j b d v u w A i : M.obj}

theorem scan_same (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hn : M.mem n M.omega) (m : M.Map j n Z) (h : M.InjOn j n)
    (l : M.Map b Z R) (r : M.Map d Z R)
    (p : Accumulates M M.empty M.omega Q R f n j b u)
    (q : Accumulates M M.empty M.omega Q R f n j d w)
    (eq : ∀ i, M.mem i n → M.app d (M.app j i) = M.app b (M.app j i)) :
    M.app w n = M.app u n := by
  have x := scan_increment (z := Q) a c hn m h l r ((c _).mpr (zero_cut a.1)) p q
    (fun i hi => by rw [eq _ hi,a.add_zero c (l.2 _ (m.2 _ hi).1).1,ite_self])
  by_cases seen : Seen M j n Q
  · rw [x.1 seen,a.add_zero c (p.1.2 _ hn).1]
  exact x.2 seen

def Mask (M : ZFCModel.{0}) (Z Q R b A d : M.obj) :=
  M.Map d Z R ∧ ∀ i, M.mem i Z →
    (M.mem i A → ∀ y, M.atPair b i y → M.atPair d i y) ∧ (¬M.mem i A → M.atPair d i Q)

theorem Mask.inside (s : Mask M Z Q R b A d) (l : M.Map b Z R)
    (hi : M.mem i Z) (v : M.mem i A) : M.app d i = M.app b i :=
  map_at s.1 ((s.2 _ hi).1 v _ (l.2 _ hi).2)

theorem Mask.outside (s : Mask M Z Q R b A d) (hi : M.mem i Z) (v : ¬M.mem i A) :
    M.app d i = Q := map_at s.1 ((s.2 _ hi).2 v)

def PartialSum (M : ZFCModel.{0}) (O ω Z Q R f n j b A v : M.obj) :=
  ∃ d u, Mask M Z Q R b A d ∧ Accumulates M O ω Q R f n j d u ∧ M.atPair u n v

theorem subtotals (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hn : M.mem n M.omega) (m : M.Map j n Z) (l : M.Map b Z R) :
    ∃ F, M.Map F (M.power Z) R ∧ ∀ A, M.sub A Z →
      PartialSum M M.empty M.omega Z Q R f n j b A (M.app F A) := by
  obtain ⟨_,p⟩ := M.relate (M.power Z) R
    (push M.empty (push M.omega (push Z (push Q (push R (push f (push n (push j (M.env b)))))))))
    (fun s => PartialSum M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (by unfold PartialSum Mask Accumulates Mult; sets16410)
  change M.Rel (M.power Z) R _ (PartialSum M M.empty M.omega Z Q R f n j b) at p
  suffices ∀ A, M.mem A (M.power Z) → ∃ v, M.mem v R ∧ PartialSum M M.empty M.omega Z Q R f n j b A v by
    obtain ⟨F,h,k⟩ := ZFCModel.select p this
    exact ⟨F,h,fun _ s => k _ ((M.laws.power_spec _ _).mpr s)⟩
  intro A _
  obtain ⟨_,r⟩ := M.relate Z R (push A (push b (M.env Q)))
    (fun s => (M.mem (s 0) (s 2) → M.atPair (s 3) (s 0) (s 1)) ∧
      (¬M.mem (s 0) (s 2) → s 1 = s 4)) (by sets16410)
  change M.Rel Z R _ (fun i y => (M.mem i A → M.atPair b i y) ∧ (¬M.mem i A → y = Q)) at r
  obtain ⟨d,k,e⟩ := ZFCModel.select r (fun i hi => by
    by_cases hit : M.mem i A
    · exact ⟨_,(l.2 _ hi).1,fun _ => (l.2 _ hi).2,fun no => (no hit).elim⟩
    exact ⟨Q,(c _).mpr (zero_cut a.1),fun h => (hit h).elim,fun _ => rfl⟩)
  obtain ⟨u,t⟩ := accumulation c a m k
  refine ⟨_,(t.1.2 _ hn).1,d,u,⟨k,fun i hi => ?_⟩,t,(t.1.2 _ hn).2⟩
  exact ⟨fun h _ o => ((map_at l ((e _ hi).1 h)).symm.trans (map_at l o)) ▸ (k.2 _ hi).2,
    fun no => (e _ hi).2 no ▸ (k.2 _ hi).2⟩

end IU1796.History
