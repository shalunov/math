module
public import JointGroupsSequenceTensorExact
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure AdditiveStages (A : Type u) [AddCommGroup A] where
  level : ℕ → AddSubgroup A
  mono : Monotone level
  covers : ∀ x : A, ∃ n, x ∈ level n

namespace AdditiveStages
variable {A L : Type u} [AddCommGroup A] [AddCommGroup L]

def threadValue (S : AdditiveStages A) (e : ∀ n, S.level n →+ L) (x : A) (n : ℕ) : L := by
  classical
  exact if h : x ∈ S.level n then e n ⟨x,h⟩ else 0

theorem threadValue_in (S : AdditiveStages A) (e : ∀ n, S.level n →+ L)
    (x : A) (n : ℕ) (h : x ∈ S.level n) :
    S.threadValue e x n = e n ⟨x,h⟩ := by
  simp [threadValue,h]

def seqEmbedding (S : AdditiveStages A) (e : ∀ n, S.level n →+ L) :
    A →+ SequenceQuotient L where
  toFun x := sequenceMk (S.threadValue e x)
  map_zero' := by
    have he : S.threadValue e (0 : A) = 0 := funext (fun n => by
      rw [threadValue_in S e 0 n ((S.level n).zero_mem)]
      exact map_zero (e n))
    rw [he,map_zero]
  map_add' := by
    intro x y
    obtain ⟨n,hx⟩ := S.covers x
    obtain ⟨m,hy⟩ := S.covers y
    rw [← map_add,sequenceMk_eq_iff]
    refine ⟨max n m,?_⟩
    intro k hk
    have h₁ := S.mono ((le_max_left n m).trans hk) hx
    have h₂ := S.mono ((le_max_right n m).trans hk) hy
    change S.threadValue e (x+y) k = S.threadValue e x k + S.threadValue e y k
    rw [S.threadValue_in e (x+y) k ((S.level k).add_mem h₁ h₂),
      S.threadValue_in e x k h₁,S.threadValue_in e y k h₂]
    exact map_add (e k) ⟨x,h₁⟩ ⟨y,h₂⟩

theorem seqEmbedding_injective (S : AdditiveStages A) (e : ∀ n, S.level n →+ L)
    (he : ∀ n, Function.Injective (e n)) : Function.Injective (S.seqEmbedding e) := by
  intro x y h
  obtain ⟨n,hx⟩ := S.covers x
  obtain ⟨m,hy⟩ := S.covers y
  obtain ⟨p,hp⟩ := (sequenceMk_eq_iff _ _).mp h
  let k := max (max n m) p
  have h₁ : x ∈ S.level k := S.mono ((le_max_left n m).trans (le_max_left _ _)) hx
  have h₂ : y ∈ S.level k := S.mono ((le_max_right n m).trans (le_max_left _ _)) hy
  have hh := hp k (le_max_right _ _)
  rw [S.threadValue_in e x k h₁,S.threadValue_in e y k h₂] at hh
  exact congrArg Subtype.val (he k hh)

variable {R D : Type u} [AddCommGroup R] [AddCommGroup D] [DivisibleBy D ℤ]

theorem retractedForm_matches (S : AdditiveStages A) (e : ∀ n, S.level n →+ L)
    (f : ∀ n, S.level n →+ R) (t : A →+ A →+ D)
    (b : StageForms (L:=L) (R:=R) (D:=D))
    (h : ∀ n (x y : S.level n), b n (e n x) (f n y) = t x y)
    (x y : A) :
    retractedForm b (S.seqEmbedding e x) (S.seqEmbedding f y) = t x y := by
  apply retractedForm_recovers
  obtain ⟨n,hx⟩ := S.covers x
  obtain ⟨m,hy⟩ := S.covers y
  refine ⟨max n m,?_⟩
  intro k hk
  have h₁ := S.mono ((le_max_left n m).trans hk) hx
  have h₂ := S.mono ((le_max_right n m).trans hk) hy
  rw [S.threadValue_in e x k h₁,S.threadValue_in f y k h₂]
  exact h k ⟨x,h₁⟩ ⟨y,h₂⟩
end AdditiveStages

theorem sequenceQuotient_card {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}
    (hA : Cardinal.mk A ≤ b) : Cardinal.mk (SequenceQuotient A) ≤ b ^ ℵ₀ := by
  apply (Cardinal.mk_le_of_surjective (sequenceMk_surjective (A:=A))).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  exact Cardinal.power_le_power_right hA

#print axioms AdditiveStages.seqEmbedding_injective
#print axioms AdditiveStages.retractedForm_matches
#print axioms sequenceQuotient_card
end
end IU.Root.Ch17.JointGroups
