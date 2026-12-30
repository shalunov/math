import SharpActualEMOrdinalDescent
import SharpActualEMRealizationBound
import SharpActualEMRealizingBlock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i u d : V.obj} {H : V.obj → Prop}

/-- The bounded set is the entire initial set of word points. Each
has a realizing level strictly below v. One realization of the very
same color occurs strictly above v at an adherent cap. -/
structure SharpEMRealizationTest (V : ZFCModel.{0}) (A γ k v σ L Y : V.obj)
    (H : V.obj → Prop) : Prop where
  bound : SharpEMSearchBound V A γ k
  tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ
  hv : H v
  kv : V.mem k v
  facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ σ L L)
  low : ∀ i, V.mem i Y ↔ sharpEMWordPoint V A (sharpEMWordWitness V γ σ σ L L) i ∧ V.mem i k
  realizes : ∀ i, V.mem i Y →
    ∃ u W, V.mem u v ∧ sharpEMRealizingLevel V A γ σ σ L L i u W
  high : ∃ j t X, V.mem v j ∧ sharpEMAccum V H j ∧ sharpEMAccum V H t ∧
    sharpEMRealizingLevel V A γ σ σ L L j t X

theorem SharpEMRealizationTest.ord (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (h : V.mem i Y) : V.Ordinal i ∧ V.mem γ i ∧ V.mem i v ∧
      ¬ ∃ z, V.mem z i ∧ i = V.succ z := by
  obtain ⟨pi,ik⟩ := (q.low i).mp h
  obtain ⟨oi,gi,lim⟩ := q.facts.points _ pi
  exact ⟨oi,gi,(q.tail.ord _ q.hv).1.1 _ q.kv _ ik,lim⟩

theorem sharp_actual_em_realization_test (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ) :
    ∃ k v, SharpEMSearchBound V A γ k ∧ H v ∧ V.mem k v ∧
      ∀ d, V.Ordinal d → ∃ σ L Y F t X, SharpEMRealizationTest V A γ k v σ L Y H ∧
        V.Map F (V.succ d) t ∧ sharpEMAccum V H t ∧
        (∀ h, V.mem h (V.succ d) → V.mem v (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
          sharpEMRealizingLevel V A γ σ σ L L (V.app F h) t X) ∧
        ∀ h l, V.mem h (V.succ d) → V.mem l (V.succ d) → V.mem h l →
          V.mem (V.app F h) (V.app F l) := by
  obtain ⟨k,bound⟩ := sharp_actual_em_search_bound V A γ
  obtain ⟨l,ol,kl,levels⟩ := sharp_actual_em_realization_bound V A γ k bound.ord
  obtain ⟨v,hv,lv⟩ := sharp_actual_em_receiver_cofinal og tail.blocks l ol
  have ov := (tail.ord _ hv).1
  have kv := ov.1 _ lv _ kl
  refine ⟨k,v,bound,hv,kv,?_⟩
  intro d od
  obtain ⟨σ,L,F,t,X,facts,fm,ht,pts,inc⟩ :=
    sharp_actual_em_realizing_block og ag tail ov (sharp_em_succ_ordinal od)
  obtain ⟨Y,low⟩ := sharp_actual_em_low_names V A (sharpEMWordWitness V γ σ σ L L) k
  obtain ⟨vj,hj,pj⟩ := pts d ((V.mem_succ _ _).mpr (.inr rfl))
  refine ⟨σ,L,Y,F,t,X,⟨bound,tail,hv,kv,facts,low,?_,_,_,_,vj,hj,ht,pj⟩,fm,ht,pts,inc⟩
  intro i iy
  obtain ⟨pi,ik⟩ := (low _).mp iy
  obtain ⟨u,W,ul,r⟩ := levels _ _ _ _ _ ik pi
  exact ⟨u,W,ov.1 _ lv _ ul,r⟩

end IU13B2.Dyadic.InternalTree.Loom
