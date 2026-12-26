module

public import IU157Complete
public import IU157Positive

/-!
Corollary 15.7.2 (uni:mbo:theories), Boundary-of-Universality.tex,
lines 1419–1456 at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
-/
@[expose] public section
open FirstOrder FirstOrder.Language Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
variable {L L' : Language.{u,u}}

/-- All three claims, with the two upper bounds allowed to differ. -/
def CompanionClaims (law : Prop) (T S : L.Theory) : Prop :=
  (∀ lam κ : Cardinal.{u}, ℵ₀ ≤ lam → lam ≤ κ → L.card ≤ lam →
    embeddingNumber T lam κ = elementaryNumber S lam κ) ∧
  (¬law → StrongQF (classOf S)) ∧
  (law → ¬ WeakFO (classOf S))

/-- T is any universal theory axiomatizing exactly the given variety.
The last conjunct records completeness from the proof on line 1435. -/
def CompanionConclusion (law : Prop) (V : Class L) : Prop :=
  ∀ (T S : L.Theory) [T.IsUniversal], classOf T = V → SemanticModelCompanion T S →
    CompanionClaims law T S ∧ S.IsComplete

private theorem transport [L.IsAlgebraic] {law : Prop} {ρ : L' →ᴸ L}
    {V : Class L} {A : Class L'} (c : Classification law ρ V A)
    (fill : law → CanFill V) {T S : L.Theory} [T.IsUniversal]
    (e : classOf T = V) (h : SemanticModelCompanion T S) : CompanionClaims law T S := by
  subst V
  exact ⟨fun _ _ ha hab hL => companion_universality_number h ha hab hL,
    fun hn => companion_strong h (c.strong_internal hn),
    fun hp => companion_no_weak h (fill hp)⟩

local instance : groupLang.{u}.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)
local instance : zeroLang.{u}.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)
local instance (K : Type u) : (addLang K).IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- Corollary 15.7.2 for all five original classes, over arbitrary fixed fields
and arbitrary sets of identities. The §15.7.1 test supplies the negative cases.
The positive cases use the full model companion and finite witness profiles. -/
theorem model_companion_interval_test :
    (∀ E : Set (GroupWord × GroupWord),
      CompanionConclusion (GroupLaw.{u} E) (groups.{u} E)) ∧
    (∀ (K : Type u) [Field K] (E : Set (AdditiveWord K × AdditiveWord K)),
      CompanionConclusion (LieLaw E) (lies K E)) ∧
    (∀ E : Set (RingWord × RingWord),
      CompanionConclusion (RingLaw.{u} E) (rings.{u} E)) ∧
    (∀ (K : Type u) [Field K] (E : Set (AdditiveWord K × AdditiveWord K)),
      CompanionConclusion (AlgebraLaw E) (algebras K E)) ∧
    (∀ E : Set (Word × Word),
      CompanionConclusion (TripleLaw.{u} E) (semis.{u} E)) := by
  obtain ⟨g,l,r,a,s⟩ := interval_identity_test.{u}
  exact ⟨fun E _ _ _ e h => ⟨transport (g E) group_fill e h, group_complete e h⟩,
    fun K _ E _ _ _ e h => ⟨transport (l K E) lie_fill e h, lie_complete e h⟩,
    fun E _ _ _ e h => ⟨transport (r E) ring_fill e h, ring_complete e h⟩,
    fun K _ E _ _ _ e h => ⟨transport (a K E) algebra_fill e h, algebra_complete e h⟩,
    fun E _ _ _ e h => ⟨transport (s E) semi_fill e h, semi_complete e h⟩⟩

#print axioms model_companion_interval_test
end IU.Root.Ch17.JointGroups.Boundary.Olive
