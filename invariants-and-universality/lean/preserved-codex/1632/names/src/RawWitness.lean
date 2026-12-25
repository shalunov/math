import RawTruth

/-! §16.3.2, lines 3212–3214. The mixed witness in the presentation
attains the full raw bounded existential below the condition. -/
noncomputable section
namespace IU1632.Raw.Attachment
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}
  {S : Components L B} (T : Attachment S p K) [Nonempty K]

theorem rawWitness {α : Type*} (x : α → Name B) {n} (φ : L.BoundedFormula α (n+1))
    (v : Fin n → Name B) (hc : c ≤ p) (hx : ∀ i, c ≤ mem (x i) S.A)
    (hv : ∀ i, c ≤ mem (v i) S.A) :
    ∃ z : Index B K, c ≤ mem (T.D.realize z) S.A ∧
      c ⊓ S.value x φ (Fin.snoc v (T.D.realize z)) =
      c ⊓ allNameSome S.A (fun y => S.value x φ (Fin.snoc v y)) := by
  choose u hu using fun i => T.D.represent hc _ (hx i)
  choose w hw using fun i => T.D.represent hc _ (hv i)
  have : Nonempty (Index B T.presentation.X) := ⟨point (B := B) (Classical.arbitrary K)⟩
  obtain ⟨z, hz⟩ := T.presentation.forall_witness u φ.not w
  refine ⟨z, hc.trans (T.D.member _), ?_⟩
  have h := T.value_match x u φ.not (Fin.snoc v (T.D.realize z)) (Fin.snoc w z) hc hu
    (T.snoc_eq hw same)
  have h' := T.value_match x u φ.not.all v w hc hu hw
  have e := neg_eq (h.trans ((congrArg (fun a : B => c ⊓ a) hz).trans h'.symm))
  simpa only [BoundedFormula.not, Components.value, sup_bot_eq, compl_compl, allNameAll,
    compl_iInf, compl_himp, _root_.sdiff_eq, allNameSome] using e

end IU1632.Raw.Attachment

#print axioms IU1632.Raw.Attachment.rawWitness
