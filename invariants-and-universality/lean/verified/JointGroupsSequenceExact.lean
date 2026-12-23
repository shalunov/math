module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def eventuallyZero (A : Type u) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {f | ∃ N : ℕ, ∀ n ≥ N, f n = 0}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N,hN⟩ ⟨M,hM⟩
    exact ⟨max N M,fun n hn => by
      change f n + g n = 0
      rw [hN n ((le_max_left N M).trans hn),hM n ((le_max_right N M).trans hn),add_zero]⟩
  neg_mem' := by
    rintro f ⟨N,hN⟩
    exact ⟨N,fun n hn => by change -(f n) = 0; rw [hN n hn,neg_zero]⟩

abbrev SequenceQuotient (A : Type u) [AddCommGroup A] := (ℕ → A) ⧸ eventuallyZero A

def sequenceMk {A : Type u} [AddCommGroup A] : (ℕ → A) →+ SequenceQuotient A :=
  QuotientAddGroup.mk' (eventuallyZero A)

theorem sequenceMk_surjective {A : Type u} [AddCommGroup A] :
    Function.Surjective (sequenceMk : (ℕ → A) →+ SequenceQuotient A) :=
  QuotientAddGroup.mk'_surjective _

theorem sequenceMk_eq_iff {A : Type u} [AddCommGroup A] (f g : ℕ → A) :
    sequenceMk f = sequenceMk g ↔ ∃ N : ℕ, ∀ n ≥ N, f n = g n := by
  rw [← sub_eq_zero,← map_sub]
  change ((f-g : ℕ → A) : SequenceQuotient A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ N : ℕ, ∀ n ≥ N, f n - g n = 0) ↔ _
  simp only [sub_eq_zero]

def sequenceDiagonal (A : Type u) [AddCommGroup A] : A →+ SequenceQuotient A :=
  sequenceMk.comp {
    toFun := fun a _ => a
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem sequenceDiagonal_injective (A : Type u) [AddCommGroup A] :
    Function.Injective (sequenceDiagonal A) := by
  intro x y h
  obtain ⟨N,hN⟩ := (sequenceMk_eq_iff (fun _ => x) (fun _ => y)).mp h
  exact hN N le_rfl

#print axioms sequenceMk_eq_iff
#print axioms sequenceDiagonal_injective
end
end IU.Root.Ch17.JointGroups
