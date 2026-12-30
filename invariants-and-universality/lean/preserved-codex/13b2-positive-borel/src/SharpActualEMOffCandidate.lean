import SharpActualEMAtOne
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k i j v K W O Q C D E F S T w : V.obj}
  {P : V.obj → Prop} {G : SharpEMDecoder V}
variable {σ τ L M R : V.obj}

/-- The cap v is arbitrary. It need not be a word point. -/
theorem SharpEMSearchBound.sufficient (bound : SharpEMSearchBound V A γ k)
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (kv : V.mem k v) (h : sharpEMCutFrame V A v W Q D F T)
    (rk : SharpEMLocalRanks G A v W Q T R) :
    let P := sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M)
    (∀ i, P i → V.mem i k → ∀ c, V.mem (V.succ c) i →
        V.mem (V.app R (V.succ c)) (V.succ i)) →
      sharpEMNegativeStep G A W Q T (fun i => P i ∧ V.mem i k) →
        sharpEMCheck V A (sharpEMWordWitness V γ σ τ L M) := by
  intro P test step
  obtain ⟨u,pu,_⟩ := sharp_actual_em_receiver_cofinal facts.bound facts.blocks k bound.ord
  have close (j K O C E S) (pj : P j) (jk : V.mem j k)
      (f : sharpEMCutFrame V A j K O C E S) : sharpEMNegativeClosed G K W Q T :=
    (rk.iff_successor f h (h.1.1.1 _ kv _ jk) (facts.points _ pj).2.2).mpr (test _ pj jk)
  apply (facts.check.trans (facts.selectors_iff G)).mpr
  apply (sharp_actual_em_negative_test G facts.bound facts.mark
    (P := P) (fun i pi => ⟨(facts.points _ pi).1,(facts.points _ pi).2.1⟩)).mpr
  apply (bound.joint _ _ _ _ _ pu).mpr
  intro j jk pj
  have jv := h.1.1.1 _ kv _ jk
  constructor
  · intro i pi ij K O C E S U B N Z Y f g
    apply (sharp_actual_em_negative_closed_iff G f g ij).mp
    exact (sharp_actual_em_depth_rows_agree G g h jv (close _ _ _ _ _ _ pj jk g)
      (sharp_actual_em_cut_sub f g ij) K).mpr (close _ _ _ _ _ _ pi (bound.ord.1 _ jk _ ij) f)
  intro K O C E S g
  exact (sharp_actual_em_negative_step G g facts.bound facts.mark
    (P := fun i => P i ∧ V.mem i j)
    (fun i pi => ⟨(facts.points _ pi.1).1,(facts.points _ pi.1).2.1⟩)).mp
    (sharp_actual_em_pull_step G g h jv (close _ _ _ _ _ _ pj jk g)
      (fun i pi => ⟨pi.1,bound.ord.1 _ jk _ pi.2⟩) step)

end IU13B2.Dyadic.InternalTree.Loom
