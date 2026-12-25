import ReflectionLists

/-! §16.3.2, last sentence of the proof. The family here has one
member through each positive q ≤ p. The separate two-color estimate
of §16.3.1, line 3148, would bound its index set by κ. -/
namespace IU1632
open Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B]

/-- Under the printed partition equality, choose one ultrafilter for
each condition. Each quotient is small and every condition is met. -/
theorem throughEachCondition (p : B) (h : #(Index B K) = #K) :
    let I := {q : B // ⊥ < q ∧ q ≤ p}
    #I ≤ #B ∧ ∃ U : I → Ultra B,
      (∀ i, (U i).holds i.val ∧ (U i).holds p ∧ SmallQuotient K (U i)) ∧
      (∀ q : B, ⊥ < q → q ≤ p → ∃ i, (U i).holds q) := by
  let I := {q : B // ⊥ < q ∧ q ≤ p}
  choose U hU using fun i : I => Ultra.through i.property.1
  exact ⟨mk_le_of_injective (Subtype.val_injective (p := fun q : B => ⊥ < q ∧ q ≤ p)),
    U, fun i => ⟨hU i, (U i).up i.property.2 (hU i), mk_quotient_le.trans_eq h⟩,
    fun q hq hqp => ⟨⟨q,hq,hqp⟩, hU _⟩⟩

end IU1632

#print axioms IU1632.throughEachCondition
