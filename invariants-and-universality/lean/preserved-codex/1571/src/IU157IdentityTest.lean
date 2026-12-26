module
public import IU157Forward
public import IU157Restriction
public import IU157Converse
public import IU157Mixers

/-! Theorem 15.7.1 (uni:mbo:olive), interval obstructions as an identity test.
Source at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, definitions 1320–1342 and theorem 1344–1399.
The converse uses finite Ramsey thinning and quotients, so no forcing or
cardinal arithmetic hypothesis occurs in the theorem. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
variable {L L' : Language.{u,u}}

/-- Realization always stays in the fixed guest variety. The intermediate
clause allows both strengths of exclusion in the reduct language as well
as weak exclusion in the full guest language. -/
structure Classification (law : Prop) (ρ : L →ᴸ L') (C : Class L') (A : Class L) : Prop where
  failure_iff_external : ¬law ↔ External ρ C A
  external_iff_internal : External ρ C A ↔ WeakQF C
  internal_iff_failure : WeakQF C ↔ ¬law
  strong_internal : ¬law → StrongQF C
  intermediate : ∀ H, Included (reducts ρ C) H → Included H A →
    (¬law ↔ External ρ C H) ∧ (External ρ C H ↔ WeakRelative ρ C H) ∧
    (WeakRelative ρ C H ↔ WeakQF C) ∧ (WeakQF C ↔ ¬law)

private theorem classify [L'.IsAlgebraic] {law : Prop} {ρ : L →ᴸ L'} {C : Class L'} {A : Class L}
    (hc : Included (reducts ρ C) A) (hf : ¬law → External ρ C A)
    (hm : law → CanMix C) : Classification law ρ C A := by
  have back (hw : WeakQF C) : ¬law := fun h => no_weak_of_mix (hm h) hw
  have mid (h : External ρ C A) : WeakQF C := (h.internal hc).weak
  have iff₃ : WeakQF C ↔ ¬law := ⟨back,fun h => mid (hf h)⟩
  refine ⟨⟨hf,fun h => back (mid h)⟩,⟨mid,fun h => hf (back h)⟩,iff₃,
    fun h => (hf h).internal hc,?_⟩
  intro H lo hi
  have fwd (h : ¬law) : External ρ C H := (hf h).restrict hi
  exact ⟨⟨fwd,fun h => back (h.weak.internal lo)⟩,
    ⟨External.weak,fun h => fwd (back (h.internal lo))⟩,
    ⟨fun h => h.internal lo,fun h => (fwd (back h)).weak⟩,iff₃⟩

local instance : groupLang.{u}.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)
local instance : zeroLang.{u}.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)
local instance (K : Type u) : (addLang K).IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- The entire printed equivalence and host-class clause for arbitrary
identities, including both versions of the associative case. -/
theorem interval_identity_test :
    (∀ E : Set (GroupWord × GroupWord),
      Classification (GroupLaw.{u} E) (LHom.id groupLang.{u}) (groups E) allGroups) ∧
    (∀ (K : Type u) [Field K] (E : Set (AdditiveWord K × AdditiveWord K)),
      Classification (LieLaw E) (lieRed K) (lies K E) allLies) ∧
    (∀ E : Set (RingWord × RingWord),
      Classification (RingLaw.{u} E) (mulRed PEmpty.{u+1}) (rings E) allSemis) ∧
    (∀ (K : Type u) [Field K] (E : Set (AdditiveWord K × AdditiveWord K)),
      Classification (AlgebraLaw E) (mulRed K) (algebras K E) allSemis) ∧
    (∀ E : Set (Word × Word),
      Classification (TripleLaw.{u} E) zeroRed.{u} (semis E) allSemis) := by
  refine ⟨fun E => classify ?_ group_forward group_mix,
    fun K _ E => classify ?_ lie_forward lie_mix,
    fun E => classify ?_ ring_forward ring_mix,
    fun K _ E => classify ?_ algebra_forward algebra_mix,
    fun E => classify ?_ semi_forward semi_mix⟩
  · rintro M s ⟨t,⟨g,_,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩
  · rintro M s ⟨t,⟨g,l,_,rfl⟩,rfl⟩
    exact ⟨g,lie_reduct K M⟩
  · rintro M s ⟨t,⟨g,_,rfl⟩,rfl⟩
    exact ⟨inferInstance,mul_reduct PEmpty.elim⟩
  · rintro M s ⟨t,⟨g,l,tower,com,_,rfl⟩,rfl⟩
    exact ⟨inferInstance,mul_reduct (· • ·)⟩
  · rintro M s ⟨t,⟨g,_,rfl⟩,rfl⟩
    exact ⟨inferInstance,zero_reduct M⟩

#print axioms interval_identity_test
end IU.Root.Ch17.JointGroups.Boundary.Olive
