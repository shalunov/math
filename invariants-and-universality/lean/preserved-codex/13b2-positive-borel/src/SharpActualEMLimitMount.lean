import SharpActualEMSlotMount
import SharpActualEMLimitSlots
import SharpActualEMOrdinaryTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- One tuple works in every eligible marked limit and every realization. -/
theorem sharp_actual_em_limit_mount (V : ZFCModel.{0}) (A : V.obj) :
    ∃ (v : Nat → V.obj), ∃ p k, V.Product V.omega V.omega p ∧
      sharpEMPaddedCodes V p (v 0) ∧ SharpEMGrammarAt V A v k ∧
      ∀ a γ U, V.Ordinal a → (¬ ∃ i, V.mem i a ∧ a = V.succ i) →
        V.mem V.omega a → V.mem γ a → V.sub A γ →
        relativeLast V (sharpMarkedDefBase V A) a U →
        (∀ n, V.mem (v n) U) ∧
        ∀ (G : SharpEMDecoder V) O Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J,
          SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J →
          V.mem A Z →
          sharpEMMountedGrammar V A H F v ∧
          (∀ n, V.app F (v n) = v n) ∧
          (∀ n, V.mem (v n) T) ∧
          ∀ f : Formula, sharpClassSat V.mem (fun x => V.mem x U) v f ↔
            sharpClassSat V.mem (fun x => V.mem x T) v f := by
  obtain ⟨v,p,k,prod,stock,g⟩ := sharp_actual_em_padded_grammar V A
  refine ⟨v,p,k,prod,stock,g,?_⟩
  intro a γ U oa lim wa ga ag level
  obtain ⟨tr,au,sub,_⟩ := sharp_actual_em_history_mark ag oa ga level
  have vu := sharp_actual_em_limit_slots oa lim level (sub _ wa) au prod stock g
  have uc := sharp_actual_em_limit_closure oa lim level (sub _ wa)
  refine ⟨vu,?_⟩
  intro G O Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J q az
  obtain ⟨mount,fix⟩ := sharp_actual_em_padded_realized q tr uc (q.hull.seed _ az) prod stock g vu
  refine ⟨mount,fix,fun n => fix n ▸ (q.map.2 _ (mount.1 n)).1,fun f => ?_⟩
  have theory := sharp_actual_em_realized_theory q v mount.1 f
  rwa [show (fun n => V.app F (v n)) = v from funext fix] at theory

end IU13B2.Dyadic.InternalTree.Loom
