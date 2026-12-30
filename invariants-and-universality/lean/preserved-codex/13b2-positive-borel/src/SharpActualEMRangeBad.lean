import SharpActualEMRangeRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The code holds on every assignment with the indicated range,
distinguished point and constant mark tail. -/
def sharpEMRangeAll (V : ZFCModel.{0}) (K i A n U S c : V.obj) :=
  ∀ a, V.Map a V.omega U → sharpEMRangeRow V K i A n a → V.atPair S c a

private def emRangeRowGraph (V : ZFCModel.{0}) (o K i A n a : V.obj) :=
  ∃ m, m = V.succ n ∧
    (∀ h x, V.mem h n → V.atPair a h x → V.mem x K) ∧
    V.atPair a n i ∧ V.atPair a m A ∧
    ∀ h, V.mem h o → ¬ V.mem h m → V.atPair a h A

private def emRangeAllGraph (V : ZFCModel.{0}) (o K i A n U S c : V.obj) :=
  ∀ a, V.Map a o U → emRangeRowGraph V o K i A n a → V.atPair S c a

private theorem emRangeRowRead {V : ZFCModel.{0}} {a n U : V.obj}
    (am : V.Map a V.omega U) (nw : V.mem n V.omega) (K i A : V.obj) :
    emRangeRowGraph V V.omega K i A n a ↔ sharpEMRangeRow V K i A n a := by
  constructor
  · rintro ⟨_,rfl,pre,ni,ma,tail⟩
    exact ⟨fun h hn => pre _ _ hn (am.2 _ (V.omega_ord.1 _ nw _ hn)).2,
      map_at am ni,map_at am ma,fun h hw hm => map_at am (tail h hw hm)⟩
  · rintro ⟨pre,ni,ma,tail⟩
    exact ⟨_,rfl,fun h x hn hx => map_at am hx ▸ pre h hn,ni ▸ (am.2 _ nw).2,
      ma ▸ (am.2 _ (V.laws.infinity.1.2 _ nw)).2,fun h hw hm => tail h hw hm ▸ (am.2 _ hw).2⟩

private theorem emRangeAllRead {V : ZFCModel.{0}} {n : V.obj}
    (nw : V.mem n V.omega) (K i A U S c : V.obj) :
    emRangeAllGraph V V.omega K i A n U S c ↔ sharpEMRangeAll V K i A n U S c :=
  forall_congr' fun _ => imp_congr_right fun am =>
    imp_congr (emRangeRowRead am nw K i A) Iff.rfl

/-- Separate exactly the disagreeing internal lengths. Only graph
entries in the map domains are used to interpret applications. -/
theorem sharp_actual_em_range_bad (V : ZFCModel.{0}) (K i A U S R j X T C : V.obj) :
    ∃ D, ∀ n, V.mem n D ↔ V.mem n V.omega ∧
      ¬ (∀ c, V.mem c C → (sharpEMRangeAll V K i A n U S c ↔ sharpEMRangeAll V R j A n X T c)) := by
  let env := push K (push i (push A (push U (push S (push R
    (push j (push X (push T (push C (V.env V.omega))))))))))
  obtain ⟨D,cut⟩ := V.cut V.omega env
    (fun s => ¬ ∀ c, V.mem c (s 10) →
      (emRangeAllGraph V (s 11) (s 1) (s 2) (s 3) (s 0) (s 4) (s 5) c ↔
       emRangeAllGraph V (s 11) (s 6) (s 7) (s 3) (s 0) (s 8) (s 9) c))
    (by
      unfold emRangeAllGraph emRangeRowGraph
      repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.succEq
                   | apply D.both | apply D.iff | apply D.neg | apply D.imp
                   | apply D.some | apply D.every)
  refine ⟨D,fun n => (cut n).trans (and_congr_right fun nw => not_congr ?_)⟩
  exact forall_congr' fun c => imp_congr_right fun _ =>
    iff_congr (emRangeAllRead nw K i A U S c) (emRangeAllRead nw R j A X T c)

end IU13B2.Dyadic.InternalTree.Loom
