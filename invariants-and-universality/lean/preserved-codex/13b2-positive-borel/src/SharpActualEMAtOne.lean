import SharpActualEMSearchBound
import SharpActualEMBadPoint
import SharpActualEMStepStable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k i j v K W O Q C D E F S T w : V.obj}
  {P : V.obj → Prop} {G : SharpEMDecoder V}
variable {σ τ L M R : V.obj}

/-- The full test is read at any single candidate cap above k. Earlier
and later comparisons have not been restricted to any chosen tuples. -/
theorem SharpEMSearchBound.at_one (bound : SharpEMSearchBound V A γ k)
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (pv : sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) v)
    (kv : V.mem k v) (h : sharpEMCutFrame V A v W Q D F T)
    (rk : SharpEMLocalRanks G A v W Q T R) :
    let P := sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M)
    sharpEMCheck V A (sharpEMWordWitness V γ σ τ L M) ↔
      (∀ i, P i → V.mem i k → ∀ c, V.mem (V.succ c) i →
        V.mem (V.app R (V.succ c)) (V.succ i)) ∧
      sharpEMNegativeStep G A W Q T (fun i => P i ∧ V.mem i k) := by
  intro P
  have full := facts.check.trans (facts.selectors_iff G)
  have frames := bound.one_cap facts pv kv h rk
  constructor
  · intro ok
    obtain ⟨cl,st⟩ := full.mp ok
    refine ⟨frames.mp cl,?_⟩
    exact sharp_actual_em_step_subset (fun i p => ⟨p.1,h.1.1.1 _ kv _ p.2⟩)
      (st v pv _ _ _ _ _ h)
  rintro ⟨test,step⟩
  have cl := frames.mpr test
  have ord (i) (pi : P i) := (facts.points i pi).1
  apply full.mpr
  apply (sharp_actual_em_negative_test G facts.bound facts.mark
    (P := P) (fun i pi => ⟨ord _ pi,(facts.points _ pi).2.1⟩)).mpr
  apply (bound.joint _ _ _ _ _ pv).mpr
  intro j jk pj
  have jv := h.1.1.1 _ kv _ jk
  constructor
  · intro i pi ij K O C E S U B N Z Y f g
    exact (sharp_actual_em_negative_closed_iff G f g ij).mp
      (cl _ _ pi pj ij _ _ _ _ _ _ _ _ _ _ f g)
  intro K O C E S g
  exact (sharp_actual_em_negative_step G g facts.bound facts.mark
    (P := fun i => P i ∧ V.mem i j)
    (fun i pi => ⟨ord _ pi.1,(facts.points _ pi.1).2.1⟩)).mp
    (sharp_actual_em_pull_step G g h jv (cl _ _ pj pv jv _ _ _ _ _ _ _ _ _ _ g h)
      (fun i pi => ⟨pi.1,bound.ord.1 _ jk _ pi.2⟩) step)

end IU13B2.Dyadic.InternalTree.Loom
