import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j a b u W O C E S n : V.obj}

/-- Retain the actual cap and the carrier of the first diagram. -/
def sharpEMRealizingLevel (V : ZFCModel.{0}) (A γ σ τ L M i u W : V.obj) :=
  ∃ U g Fixed Key Words Z α Y, sharpEMWordRows V A γ σ τ L M i u W U g Fixed Key Words Z α Y

theorem sharp_actual_em_realizing_level :
    sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i ↔
      ∃ u W, sharpEMRealizingLevel V A γ σ τ L M i u W :=
  sharp_actual_em_word_rows_iff

theorem sharpEMRealizingLevel.cut (p : sharpEMRealizingLevel V A γ σ τ L M i u W) :
    ∃ O C E S, sharpEMCutFrame V A u W O C E S := by
  obtain ⟨_,_,_,_,_,_,_,_,rows⟩ := p
  obtain ⟨_,_,_,_,f,_⟩ := rows.1.2.2.1
  exact ⟨_,_,_,_,f⟩

theorem sharpEMRealizingLevel.height (p : sharpEMRealizingLevel V A γ σ τ L M i u W) :
    V.mem γ i ∧ V.mem i u ∧ V.mem i W ∧ V.mem A W ∧ V.sub (V.succ γ) W := by
  have point := sharp_actual_em_word_point_left (sharp_actual_em_realizing_level.mpr ⟨_,_,p⟩)
  obtain ⟨_,_,oi,gi⟩ := sharp_actual_em_point_above point
  obtain ⟨_,_,_,_,_,_,_,_,rows⟩ := p
  obtain ⟨_,_,_,_,cut,assn,_⟩ := rows.1.2.2.1
  have iw := (pair_domain assn.1 assn.2.2.2.1).2
  obtain ⟨F,levels,last⟩ := sharp_actual_em_order_last cut.1.2
  obtain ⟨tr,_,seg⟩ := sharp_actual_em_history_stages cut.1.1 levels u
    ((V.mem_succ _ _).mpr (.inr rfl)) W last
  have gw := (pair_domain assn.1 assn.2.2.1).2
  refine ⟨gi,(seg i oi).mp iw,iw,(pair_domain assn.1 assn.2.1).2,fun x xg => ?_⟩
  exact ((V.mem_succ _ _).mp xg).elim (tr _ gw x) (fun e => e.symm ▸ gw)
end IU13B2.Dyadic.InternalTree.Loom
