import IUGregoryActualRawAdmissibleProofTreeGraft
import IUGregoryActualDeltaBindPairStock
import IUGregoryActualDeltaRelabelSlotsStock

open Function
universe proofD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula
open AdmissibleHenkin

private theorem proof_comp_snoc {X : Type proofD} {m n : ℕ}
    (t : Fin n→X) (f : Fin m→Fin n) (a : Fin n) :
    t ∘ Fin.snoc f a = Fin.snoc (t ∘ f) (t a) := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [Function.comp_apply]

/-- The last three coordinates of the rule program are the exact
judgment, evidence, and physical child roster. The ambient node and
its child are never confused with those coordinates. -/
def rawCheckedProofPayloadF {m n : ℕ} (q : DeltaFormula (m+3))
    (slots : Fin m→Fin n) (judgment payload envelope : Fin n) : DeltaFormula n :=
  bindActualPair payload fun up evidence children =>
    (q.relabelSlots (Fin.snoc (Fin.snoc (Fin.snoc (up ∘ slots) (up judgment)) evidence) children)).and
      (bAll children fun lift child=>.mem child (lift (up envelope)))

theorem realize_rawCheckedProofPayloadF {D : Type proofD} (R : D→D→Prop)
    {m n : ℕ} (q : DeltaFormula (m+3)) (slots : Fin m→Fin n)
    (judgment payload envelope : Fin n) (t : Fin n→D) :
    (rawCheckedProofPayloadF q slots judgment payload envelope).realize R t ↔
      ∃ evidence children,ModelsSetPair R (t payload) evidence children ∧
        q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (t ∘ slots) (t judgment)) evidence) children) ∧
        ∀ child,R child children→R child (t envelope) := by
  unfold rawCheckedProofPayloadF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s evidence r children
  simp only [DeltaFormula.realize,realize_relabelSlots,realize_bAll,proof_comp_snoc,
    Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  have old : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t s) evidence) r) children) ∘
      ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ slots) = t ∘ slots := by
    funext j
    simp only [Function.comp_apply,Fin.snoc_castSucc]
  rw [old]

def rawCheckedProofNodeF {m n : ℕ} (q : DeltaFormula (m+3))
    (slots : Fin m→Fin n) (node envelope : Fin n) : DeltaFormula n :=
  bindActualPair node fun up judgment payload =>
    rawCheckedProofPayloadF q (up ∘ slots) judgment payload (up envelope)

theorem realize_rawCheckedProofNodeF {D : Type proofD} (R : D→D→Prop)
    {m n : ℕ} (q : DeltaFormula (m+3)) (slots : Fin m→Fin n)
    (node envelope : Fin n) (t : Fin n→D) :
    (rawCheckedProofNodeF q slots node envelope).realize R t ↔
      ∃ judgment evidence children,RawProofNode R (t node) judgment evidence children ∧
        q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (t ∘ slots) judgment) evidence) children) ∧
        ∀ child,R child children→R child (t envelope) := by
  unfold rawCheckedProofNodeF
  have read : (bindActualPair node (fun up judgment payload =>
    rawCheckedProofPayloadF q (up ∘ slots) judgment payload (up envelope))).realize R t ↔
      ∃ judgment payload,ModelsSetPair R (t node) judgment payload ∧
        ∃ evidence children,ModelsSetPair R payload evidence children ∧
          q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (t ∘ slots) judgment) evidence) children) ∧
          ∀ child,R child children→R child (t envelope) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s judgment r payload
    rw [realize_rawCheckedProofPayloadF]
    have old : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t s) judgment) r) payload) ∘
        ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ slots) = t ∘ slots := by
      funext j
      simp only [Function.comp_apply,Fin.snoc_castSucc]
    simp only [old,Fin.snoc_last,Fin.snoc_castSucc]
  rw [read]
  constructor
  · rintro ⟨j,p,hp,e,c,hq,check,inside⟩
    exact ⟨j,e,c,⟨p,hp,hq⟩,check,inside⟩
  · rintro ⟨j,e,c,⟨p,hp,hq⟩,check,inside⟩
    exact ⟨j,p,hp,e,c,hq,check,inside⟩

/-- This is a bounded formula, not an external test for well-foundedness.
The raw envelope is actual data; later soundness uses that a physical
member of a node's child roster is below the node by membership. -/
def rawCheckedProofEnvelopeF {m n : ℕ} (q : DeltaFormula (m+3))
    (slots : Fin m→Fin n) (root envelope : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem root envelope).and
    (bAll envelope fun up node=>rawCheckedProofNodeF q (up ∘ slots) node (up envelope))

theorem realize_rawCheckedProofEnvelopeF {D : Type proofD} (R : D→D→Prop)
    {m n : ℕ} (q : DeltaFormula (m+3)) (slots : Fin m→Fin n)
    (root envelope : Fin n) (t : Fin n→D) :
    (rawCheckedProofEnvelopeF q slots root envelope).realize R t ↔
      R (t root) (t envelope) ∧ RawProofEnvelope R
        (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (t ∘ slots) j) e) c))
        (t envelope) := by
  have old (node : D) : Fin.snoc t node ∘ (Fin.castSucc ∘ slots) = t ∘ slots := by
    funext j
    simp only [Function.comp_apply,Fin.snoc_castSucc]
  simp only [rawCheckedProofEnvelopeF,DeltaFormula.realize,realize_bAll,
    realize_rawCheckedProofNodeF,old,Fin.snoc_last,Fin.snoc_castSucc,RawProofEnvelope]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawCheckedProofEnvelopeF
