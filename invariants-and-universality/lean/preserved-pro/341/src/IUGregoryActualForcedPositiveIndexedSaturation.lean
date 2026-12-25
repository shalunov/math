import IUGregoryActualSemanticFragmentCommitmentHelpers
import IUGregoryNamedServeStock

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

/-- Only the *positive* indexed saturation arm. A witness is forced at
the current stage on its actual finite assignment. All checked slices
are subsets of the corresponding whole consequence types, so the
local witnesses can be proved directly from that forcing. This lemma
does not need the common source-cut reflection used by the negative
arm. It does still require an actual representation of consequences
and one actual fragment member reading each joint check. -/
theorem acceptable_witness_of_forced_indexed_test
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (t : Fin n→D)
    (hAccept : AcceptableCommitment P red R Γ t)
    {J : Type v} {C : Type w} (Q : UniformSaturationTest P n J C)
    (target : J→Set (Formula (n+1)))
    (hsat : Q.holds R)
    (types : ∀ j p,p∈Q.types j ↔ p∈P.formulas (n+1) ∧
      BaseConsequence red (theoryWithFreshType Γ (target j)) p)
    (joint : ∀ c,∃ check∈P.formulas n,∀ (X : Type u) (I : RelationTape X) (s : Fin n→X),
      check.realize I s ↔ ∃ j a,∀ p∈Q.slices c j,p.realize I (Fin.snoc s a))
    (forced : ∀ (X : Type u) (I : RelationTape X) (s : Fin n→X),
      theoryRealizes Γ I s → ∃ j a,theoryRealizes (target j) I (Fin.snoc s a)) :
    ∃ j a,AcceptableCommitment P red R (theoryWithFreshType Γ (target j)) (Fin.snoc t a) := by
  have localCover (c : C) : ∃ j a,∀ p∈Q.slices c j,p.realize R (Fin.snoc t a) := by
    obtain ⟨test,hTest,read⟩ := joint c
    apply (read D R t).mp
    apply hAccept test hTest
    intro X I s hs
    obtain ⟨j,a,hta⟩ := forced X I s hs
    apply (read X (red X I) s).mpr
    refine ⟨j,a,fun p hp=>?_⟩
    exact ((types j p).mp (Q.subbank c j hp)).2 X I _
      (theoryWithFreshType_realizes.mpr ⟨hs,hta⟩)
  obtain ⟨j,a,hja⟩ := hsat t localCover
  exact ⟨j,a,fun p hp consequence=>hja p ((types j p).mpr ⟨hp,consequence⟩)⟩

namespace NamedCommitment

/-- `Forces` initially gives some old index tuple reading the chosen
named elements. The equality diagram ensures its reading agrees
pointwise with these *specified* indices in every provisional model,
even when names are repeated or the assignment width is zero. -/
theorem forces_read_at_specified_slots
    {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
    {Legal : (n : ℕ)→Set (Formula n)→Prop}
    (A : NamedCommitment P red R Legal) {n : ℕ} (j : Fin n→Fin A.width) (p : Formula n)
    (h : A.Forces p (A.names ∘ j)) :
    ∀ (X : Type u) (I : RelationTape X) (t : Fin A.width→X),
      theoryRealizes A.theory I t→p.realize I (t ∘ j) := by
  obtain ⟨k,keq,forced⟩ := h
  intro X I t ht
  have eq : t ∘ k=t ∘ j := by
    funext i
    exact (A.exactNames X I t ht (k i) (j i)).mpr (congrFun keq i)
  exact eq ▸ forced X I t ht

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.acceptable_witness_of_forced_indexed_test
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.forces_read_at_specified_slots
