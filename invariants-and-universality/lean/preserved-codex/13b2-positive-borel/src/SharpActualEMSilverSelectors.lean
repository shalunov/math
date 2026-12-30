import B2IndexedSupply
import SharpActualEMSilverCandidate
import SharpActualEMSliceSelectors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ w x α X R β f T u : V.obj} {J : V.obj → Prop}

theorem SharpEMCandidateFacts.selectors_iff (h : SharpEMCandidateFacts V B γ w)
    (G : SharpEMDecoder V) :
    sharpEMSliceSteps V B (sharpEMWordPoint V B w) ↔
      sharpEMNegativeTest G B (sharpEMWordPoint V B w) :=
  (sharp_actual_em_compatibility_iff h.bound h.mark h.points).symm.trans
    (sharp_actual_em_negative_test G h.bound h.mark (P := sharpEMWordPoint V B w)
      (fun i hi => ⟨(h.points i hi).1,(h.points i hi).2.1⟩)).symm

/-- Actual nominal Silver input, including the bounded case where the
mark must be x itself. The same addresses work for every decoder. -/
theorem sharp_actual_em_theta_selectors
    (mark : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ σ τ L D y, let w := sharpEMWordWitness V γ σ τ L D
      let P := sharpEMWordPoint V A w
      ((sharpEMBoundedMark V x ∧ A = x ∧ y = w ∧ σ = τ ∧ L = D) ∨
       (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
      V.sub β γ ∧ SharpEMCandidateFacts V A γ w ∧
      (∃ i a W U g Fixed Key Words Z I Y, J i ∧ J a ∧ P i ∧
        sharpEMWordRows V A γ σ τ L D i a W U g Fixed Key Words Z I Y) ∧
      ∀ G : SharpEMDecoder V, (silverAt V sharpEMTheta x y ↔ sharpEMNegativeTest G A P) := by
  obtain ⟨A,γ,σ,τ,L,D,y,form,bb,h,rows,read⟩ := sharp_actual_em_theta_candidate mark hx tail
  exact ⟨A,γ,σ,τ,L,D,y,form,bb,h,rows,fun G => read.trans (h.selectors_iff G)⟩

/-- This is equivalent to the full receiver field, including arbitrary
witnesses. It is not an inhabitant of that field. -/
theorem sharp_actual_em_theta_marked_selectors (V : ZFCModel.{0}) (G : SharpEMDecoder V) :
    validateMarked V sharpEMTheta ↔
      ∀ x α X R β f B T u J, Marked V α X R β f B T u x →
        sharpLiteralConstructible V B x →
        forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β →
        ∃ A γ w, ((sharpEMBoundedMark V x ∧ A = x) ∨ (¬ sharpEMBoundedMark V x ∧ sharpEMCodes V A x)) ∧
          SharpEMCandidateFacts V A γ w ∧ sharpEMNegativeTest G A (sharpEMWordPoint V A w) := by
  rw [sharp_actual_em_theta_marked_exact]
  constructor
  · intro all a b c d e f g p q r m s t
    obtain ⟨A,γ,w,shape,h,steps⟩ := all a b c d e f g p q r m s t
    exact ⟨A,γ,w,shape,h,(h.selectors_iff G).mp steps⟩
  · intro all a b c d e f g p q r m s t
    obtain ⟨A,γ,w,shape,h,test⟩ := all a b c d e f g p q r m s t
    exact ⟨A,γ,w,shape,h,(h.selectors_iff G).mpr test⟩
end IU13B2.Dyadic.InternalTree.Loom
