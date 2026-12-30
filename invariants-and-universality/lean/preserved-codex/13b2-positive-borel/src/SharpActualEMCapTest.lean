import SharpActualEMDepthBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- At a word point j, compare its truth with every earlier word point
and test indiscernibility of the earlier points in the frame at j. -/
def sharpEMCapTest (V : ZFCModel.{0}) (A w j : V.obj) : Prop :=
  sharpEMWordPoint V A w j →
    ((∀ i, sharpEMWordPoint V A w i → V.mem i j → ∀ U O C E S W R D F T,
      sharpEMCutFrame V A i U O C E S → sharpEMCutFrame V A j W R D F T →
        ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)) ∧
     (∀ U O C E S, sharpEMCutFrame V A j U O C E S →
       sharpEMFrameGood V A U C S (fun i => sharpEMWordPoint V A w i ∧ V.mem i j)))

theorem sharp_actual_em_uniform_cap_test (b w j : Nat) :
    sharpEMUniform (fun M s => sharpEMCapTest M (s b) (s w) (s j)) := by
  unfold sharpEMCapTest
  repeat first
    | apply sharp_actual_em_uniform_good (J := sharpEMWordPoint) sharp_actual_em_uniform_word_point
    | apply sharp_actual_em_uniform_cut_frame
    | apply sharp_actual_em_uniform_word_point
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.both
    | apply sharpEMUniform.every

theorem sharp_actual_em_cap_test (V : ZFCModel.{0}) (A w : V.obj) :
    sharpEMCompatibility V A (sharpEMWordPoint V A w) ↔ ∀ j, sharpEMCapTest V A w j := by
  constructor
  · intro h j pj
    exact ⟨fun i pi => h.1 i j pi pj,h.2 j pj⟩
  · intro h
    exact ⟨fun i j pi pj => (h j pj).1 i pi,fun j pj => (h j pj).2⟩

end IU13B2.Dyadic.InternalTree.Loom
