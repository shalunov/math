module
public import JointGroupsPureCyclicBankExact
public import JointGroupsPureExtensionExact

@[expose] public section
open scoped Cardinal
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def PureInjectiveIn (D : Type u) [AddCommGroup D] : Prop :=
  ∀ (A B : Type v) [AddCommGroup A] [AddCommGroup B] (e : A →+ B),
    PureAddEmbedding e → ∀ f : A →+ D, ∃ g : B →+ D, ∀ a, g (e a) = f a

theorem sequenceQuotient_pure_injective (L : Type u) [AddCommGroup L] :
    PureInjectiveIn.{u,v} (SequenceQuotient L) := by
  intro A B _ _ e he f
  exact extension_from_compactness (equations_compact_of_pp pp_compactness_of_sequenceQuotient) e he f

theorem sequenceQuotient_diagonal_retract (L : Type u) [AddCommGroup L] :
    ∃ R : SequenceQuotient (SequenceQuotient L) →+ SequenceQuotient L,
      ∀ x, R (sequenceDiagonal (SequenceQuotient L) x) = x :=
  sequenceQuotient_pure_injective.{u,u} L _ _ _ sequenceDiagonal_pure (AddMonoidHom.id _)

/-- The common group (15.3.2, uni:common-group). L has b summands of
each cyclic type, H is its quotient of sequences by eventually-zero
sequences. All abelian groups of size at most b embed purely, H is
pure injective, and the actual diagonal of H is split. -/
theorem pure_injective_common_group {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    (∀ (A : Type u) [AddCommGroup A], Cardinal.mk A ≤ b →
      ∃ e : A →+ CommonSequenceGroup b, PureAddEmbedding e) ∧
    PureInjectiveIn.{u,v} (CommonSequenceGroup b) ∧
    ∃ R : SequenceQuotient (CommonSequenceGroup b) →+ CommonSequenceGroup b,
      ∀ x, R (sequenceDiagonal (CommonSequenceGroup b) x) = x :=
  ⟨fun _ _ h => uniform_bank_pure_receives hb h,sequenceQuotient_pure_injective _,
    sequenceQuotient_diagonal_retract _⟩

#print axioms sequenceQuotient_pure_injective
#print axioms pure_injective_common_group
end
end IU.Root.Ch17.JointGroups
