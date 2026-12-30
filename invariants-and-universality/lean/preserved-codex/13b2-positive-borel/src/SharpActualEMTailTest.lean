import SharpActualEMUniformGood
import SharpActualEMPairwiseElementary
import SharpActualEMReceiverChain
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpEMCutFrame (V : ZFCModel.{0}) (B i U O C E S : V.obj) : Prop :=
  (V.Ordinal i ∧ sharpEMCanonicalAt V B i U O) ∧ sharpEMTicketFrame V B U C E S

/-- Internal test of a proposed tail at set-sized marked cuts. -/
def sharpEMTailTest (V : ZFCModel.{0}) (B : V.obj) (J : V.obj → Prop) : Prop :=
  (∃ γ, V.Ordinal γ ∧ V.sub B γ ∧ ∀ i, J i →
    V.Ordinal i ∧ V.mem γ i ∧ ¬ ∃ j, V.mem j i ∧ i = V.succ j) ∧
  longBlocks V J ∧
  (∀ i j, J i → J j → V.mem i j → ∀ U O C E S W R D F T,
    sharpEMCutFrame V B i U O C E S → sharpEMCutFrame V B j W R D F T →
      ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)) ∧
  (∀ j, J j → ∀ U O C E S, sharpEMCutFrame V B j U O C E S →
    sharpEMFrameGood V B U C S (fun i => J i ∧ V.mem i j))

theorem sharp_actual_em_uniform_cut_frame (b i u o c e t : Nat) :
    sharpEMUniform (fun V s => sharpEMCutFrame V (s b) (s i) (s u) (s o) (s c) (s e) (s t)) :=
  (sharpEMUniform.canonicalAt b i u o).both (sharpEMUniform.uni_em_ticket_frame_def b u c e t)

theorem sharp_actual_em_uniform_tail_test
    {J : ∀ V : ZFCModel.{0}, V.obj → V.obj → V.obj → Prop}
    (jd : ∀ x w i : Nat, sharpEMUniform (fun V s => J V (s x) (s w) (s i))) (b w : Nat) :
    sharpEMUniform (fun V s => sharpEMTailTest V (s b) (J V (s b) (s w))) := by
  unfold sharpEMTailTest
  repeat first
    | apply sharp_actual_em_uniform_blocks jd
    | apply sharp_actual_em_uniform_good jd
    | apply sharp_actual_em_uniform_cut_frame
    | apply jd
    | apply sharpEMUniform.sub
    | apply sharpEMUniform.ordinal
    | apply sharpEMUniform.succEq
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.neg
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.both
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

variable {V : ZFCModel.{0}} {B i U : V.obj}

theorem sharp_actual_em_cut_frame (oi : V.Ordinal i)
    (level : relativeLast V (sharpMarkedDefBase V B) i U) :
    ∃ O C E S, sharpEMCutFrame V B i U O C E S ∧ (∀ a, V.mem a E ↔ V.Map a V.omega U) := by
  obtain ⟨O,h,_⟩ := sharp_actual_em_canonical_at oi level
  obtain ⟨p,t,_,_,syn,_,full,_⟩ := sharp_native_parser_frame V U B
  exact ⟨O,t.C,t.E,t.S,⟨⟨oi,h⟩,t,p,syn,full,rfl,rfl,rfl⟩,full⟩
end IU13B2.Dyadic.InternalTree.Loom
