import IUPrintedBorelHostPoolsStock
import IUPrintedBorelHostWitnessPowerStock

open Set Function MeasureTheory MeasurableSpace
open scoped Classical Ordinal Cardinal
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v w k l

section Number
variable {S : Type w} [Countable S] {arity : S→ℕ} (T : HostHornTheory arity)
  (P : HostAlgebraWitness.{u,w} T) {n m : ℕ} (a b : Fin n→P.carrier) (c d : Fin m→P.carrier)
  (t : FieldcutTerm arity (Fin n⊕Fin m))

theorem hostBorelPoolIndex_card : #HostBorelPoolIndex = (ℵ₁ : Cardinal.{1}) := by
  have g : #HostBorelStage=(ℵ₁ : Cardinal.{1}) := by
    unfold HostBorelStage
    rw [Cardinal.mk_Iio_ordinal,Ordinal.card_omega,Cardinal.lift_aleph]
    simp
  rw [Cardinal.mk_prod,g,Cardinal.lift_id,Cardinal.mul_eq_self Cardinal.aleph0_lt_aleph_one.le]

theorem hostNativeModels_no_countable_algebras
    (h₀ : t.eval P.op (Sum.elim a c)=t.eval P.op (Sum.elim a d))
    (h₁ : t.eval P.op (Sum.elim b c)≠t.eval P.op (Sum.elim b d))
    {I : Type l} [Countable I] (hosts : I→NativeBorelAlgebra.{k,w} arity) :
    ∃ guest : NativeBorelModel.{u,w} T,∀ i,¬guest.toNativeBorelAlgebra.Embeds (hosts i) := by
  let K := hostWitnessGenerated T P a b c d
  let o := hostWitnessGeneratedOps T P a b c d
  let z : K := hostWitnessPart T P a b c d (.inl ())
  let _ : Nonempty K := ⟨z⟩
  let a' (i : Fin n) : K := hostWitnessPart T P a b c d (.inr (.inl (.inl i)))
  let b' (i : Fin n) : K := hostWitnessPart T P a b c d (.inr (.inl (.inr i)))
  let c' (i : Fin m) : K := hostWitnessPart T P a b c d (.inr (.inr (.inl i)))
  let d' (i : Fin m) : K := hostWitnessPart T P a b c d (.inr (.inr (.inr i)))
  have r₀ : Subtype.val∘Sum.elim a' c'=Sum.elim a c := by funext i; cases i <;> rfl
  have r₁ : Subtype.val∘Sum.elim a' d'=Sum.elim a d := by funext i; cases i <;> rfl
  have r₂ : Subtype.val∘Sum.elim b' c'=Sum.elim b c := by funext i; cases i <;> rfl
  have r₃ : Subtype.val∘Sum.elim b' d'=Sum.elim b d := by funext i; cases i <;> rfl
  have h₀' : t.eval o (Sum.elim a' c')=t.eval o (Sum.elim a' d') := by
    apply Subtype.ext
    rw [hostWitnessGenerated_term,hostWitnessGenerated_term,r₀,r₁]
    exact h₀
  have h₁' : t.eval o (Sum.elim b' c')≠t.eval o (Sum.elim b' d') := by
    intro eq
    apply h₁
    have e := congrArg Subtype.val eq
    rw [hostWitnessGenerated_term,hostWitnessGenerated_term,r₂,r₃] at e
    exact e
  obtain ⟨e,he⟩ := exists_surjective_nat K
  let _ (i : I) : MeasurableSpace (hosts i).carrier := (hosts i).ms
  let _ (i : I) : StandardBorelSpace (hosts i).carrier := (hosts i).std
  obtain ⟨A,mA,none⟩ := hostNoCountableBorelNativePowerFamily_indexed e he arity o a' b' c' d' t
    (fun i=>(hosts i).op) (fun i=>(hosts i).measurable_op) h₀' h₁'
  let W := hostNativePower_model T e he o (hostWitnessGenerated_model T P a b c d) z
    (fun s=>Subtype.ext (P.op_zero s)) mA
  exact ⟨W,fun i hi=>none i hi⟩

/-- The exact printed upper and lower quantifiers: all standard
Borel guests are covered by that many genuine class members, but
no smaller bank even of arbitrary Borel algebras in the signature
covers them. The interaction witness is allowed in any member. -/
theorem printed_borel_hosts_and_interaction
    (h₀ : t.eval P.op (Sum.elim a c)=t.eval P.op (Sum.elim a d))
    (h₁ : t.eval P.op (Sum.elim b c)≠t.eval P.op (Sum.elim b d)) :
    ((#HostBorelPoolIndex : Cardinal.{1})=ℵ₁ ∧
      ∃ family : HostBorelPoolIndex→NativeBorelModel.{w,w} T,
        ∀ guest : NativeBorelModel.{v,w} T,
          ∃ i,guest.toNativeBorelAlgebra.Embeds (family i).toNativeBorelAlgebra) ∧
    ∀ {I : Type l},(#I : Cardinal.{l})<ℵ₁→
      ∀ hosts : I→NativeBorelAlgebra.{k,w} arity,
        ∃ guest : NativeBorelModel.{u,w} T,∀ i,¬guest.toNativeBorelAlgebra.Embeds (hosts i) := by
  refine ⟨⟨hostBorelPoolIndex_card,?_⟩,?_⟩
  · let W := hostWitnessGeneratedBorel T P a b c d
    exact ⟨hostBorelPoolFamily T W,hostBorelPoolFamily_covers T W⟩
  · intro I hI H
    let _ : Countable I := Cardinal.mk_le_aleph0_iff.1 (Cardinal.lt_aleph_one_iff.1 hI)
    exact hostNativeModels_no_countable_algebras T P a b c d t h₀ h₁ H

end Number

#print axioms hostBorelPoolIndex_card
#print axioms hostNativeModels_no_countable_algebras
#print axioms printed_borel_hosts_and_interaction

end
end InvariantsUniversality.MarkedTable
