import SharpActualEMRecodeWords
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {N Z F Words Words' : V.obj}

/-- The address of every earlier result is unchanged. The literal slot
for a seed x becomes the literal slot for F(x). -/
def sharpEMOperandChange (V : ZFCModel.{0}) (N Z F Words Words' : V.obj) : Prop :=
  ∀ i n, V.mem i N → V.mem n V.omega →
    (∀ j, V.mem j i → V.atPair (V.app Words i) n (V.ordered V.empty j) →
      V.atPair (V.app Words' i) n (V.ordered V.empty j)) ∧
    (∀ x, V.mem x Z → V.atPair (V.app Words i) n (V.ordered (V.succ V.empty) x) →
      V.atPair (V.app Words' i) n (V.ordered (V.succ V.empty) (V.app F x)))

theorem sharp_actual_em_change_readback {Z' : V.obj}
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z ∧ V.Map (V.app Words i) V.omega K)
    (new : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z' ∧ V.Map (V.app Words' i) V.omega K)
    (change : sharpEMOperandChange V N Z F Words Words') :
    ∀ i n, V.mem i N → V.mem n V.omega →
      (∀ j, V.atPair (V.app Words' i) n (V.ordered V.empty j) →
        V.atPair (V.app Words i) n (V.ordered V.empty j)) ∧
      (∀ y, V.atPair (V.app Words' i) n (V.ordered (V.succ V.empty) y) →
        ∃ x, V.mem x Z ∧ V.atPair (V.app Words i) n (V.ordered (V.succ V.empty) x) ∧ V.app F x = y) := by
  intro i n hi nn
  obtain ⟨K,key,wm⟩ := legal _ hi
  obtain ⟨_,_,tm⟩ := new _ hi
  obtain ⟨tk,wt⟩ := wm.2 n nn
  obtain ⟨mov,lit⟩ := change i n hi nn
  have tagged {a x b y : V.obj}
      (h : V.atPair (V.app Words' i) n (V.ordered a x))
      (g : V.atPair (V.app Words' i) n (V.ordered b y)) :=
    ordered_inj (M := V) ((map_at tm h).symm.trans (map_at tm g))
  rcases (key _).mp tk with ⟨j,ji,e⟩|⟨x,xz,e⟩
  · have h : V.atPair (V.app Words i) n (V.ordered V.empty j) := e ▸ wt
    have t := mov _ ji h
    exact ⟨fun k edge => (tagged t edge).2 ▸ h,
      fun y edge => (V.succ_ne _ (tagged edge t).1).elim⟩
  · have h : V.atPair (V.app Words i) n (V.ordered (V.succ V.empty) x) := e ▸ wt
    have t := lit _ xz h
    exact ⟨fun k edge => (V.succ_ne _ (tagged t edge).1).elim,
      fun y edge => ⟨x,xz,h,(tagged t edge).2⟩⟩
end IU13B2.Dyadic.InternalTree.Loom
