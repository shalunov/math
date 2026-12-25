import IUGregoryCanonicalFragmentLanguageCore
import Mathlib.Data.Fintype.EquivFin

open Set Function
open scoped Classical
universe u v
namespace InvariantsUniversality.GregoryFragment

abbrev falseOriginalTape (D : Type u) : RelationTape D := fun _ _ _=>False

def SameEqualityProfile {n : ℕ} {D : Type u} {X : Type v}
    (a : Fin n→D) (b : Fin n→X) : Prop :=
  ∀ i j,a i=a j ↔ b i=b j

theorem exists_value_away_from_finite_assignment {D : Type u} [Infinite D] {n : ℕ} (t : Fin n→D) :
    ∃ a : D,∀ i,t i≠a := by
  by_contra all
  have onto : Surjective t := by
    intro a
    by_contra missed
    exact all ⟨a,fun i h=>missed ⟨i,h⟩⟩
  exact @not_finite D inferInstance (Finite.of_surjective t onto)

theorem SameEqualityProfile.snoc {n : ℕ} {D : Type u} {X : Type v}
    {a : Fin n→D} {b : Fin n→X} (h : SameEqualityProfile a b)
    {x : D} {y : X} (cross : ∀ i,a i=x ↔ b i=y) :
    SameEqualityProfile (Fin.snoc a x) (Fin.snoc b y) := by
  intro i j
  refine Fin.lastCases ?_ (fun i=>?_ ) i
  · refine Fin.lastCases ?_ (fun j=>?_ ) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_last,Fin.snoc_castSucc]
      exact ⟨fun e=>((cross j).mp e.symm).symm,fun e=>((cross j).mpr e.symm).symm⟩
  · refine Fin.lastCases ?_ (fun j=>?_ ) j
    · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using cross i
    · simpa only [Fin.snoc_castSucc] using h i j

theorem SameEqualityProfile.extend {n : ℕ} {D : Type u} {X : Type v} [Infinite X]
    {a : Fin n→D} {b : Fin n→X} (h : SameEqualityProfile a b) (x : D) :
    ∃ y,SameEqualityProfile (Fin.snoc a x) (Fin.snoc b y) := by
  by_cases old : ∃ i,a i=x
  · obtain ⟨i,hi⟩ := old
    exact ⟨b i,h.snoc (fun j=>by simpa only [hi] using h j i)⟩
  · obtain ⟨y,fresh⟩ := exists_value_away_from_finite_assignment b
    exact ⟨y,h.snoc (fun i=>⟨fun e=>(old ⟨i,e⟩).elim,fun e=>(fresh i e).elim⟩)⟩

theorem SameEqualityProfile.swap {n : ℕ} {D : Type u} {X : Type v}
    {a : Fin n→D} {b : Fin n→X} (h : SameEqualityProfile a b) : SameEqualityProfile b a :=
  fun i j=>(h i j).symm

/-- In the infinite all-relations-false tape the exact truth of an
arbitrary infinitary formula is a finite equality-profile test.
This holds before erasing or selecting any external formula or
countable conjunction enumeration. -/
theorem Formula.realize_false_original_tape_profile {n : ℕ}
    (p : Formula n) {D : Type u} {X : Type v} [Infinite D] [Infinite X]
    (a : Fin n→D) (b : Fin n→X) (h : SameEqualityProfile a b) :
    p.realize (falseOriginalTape D) a ↔ p.realize (falseOriginalTape X) b := by
  revert a b
  induction p with
  | equal i j =>
    intro a b same
    exact same i j
  | relation l args =>
    intro _ _ _
    exact Iff.rfl
  | neg p ih =>
    intro a b same
    exact not_congr (ih a b same)
  | conjunction ps ih =>
    intro a b same
    exact forall_congr' (fun j=>ih j a b same)
  | existsOne p ih =>
    intro a b same
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,sy⟩ := same.extend x
      exact ⟨y,(ih _ _ sy).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,sx⟩ := same.swap.extend y
      exact ⟨x,(ih _ _ sx.swap).mpr hy⟩

/-- The n named values and one genuinely fresh value exhaust the
possible profiles for an extra witness, allowing duplicates in
the named list. This is a finite list of values, not a choice
from an indexed type family. -/
theorem exists_one_slot_profile_roster {D : Type u} [Infinite D] {n : ℕ} (t : Fin n→D) :
    ∃ roster : Fin (n+1)→D,∀ a,∃ i,SameEqualityProfile (Fin.snoc t a) (Fin.snoc t (roster i)) := by
  obtain ⟨fresh,hFresh⟩ := exists_value_away_from_finite_assignment t
  let roster : Fin (n+1)→D := Fin.snoc t fresh
  refine ⟨roster,?_⟩
  intro a
  have self : SameEqualityProfile t t := fun _ _=>Iff.rfl
  by_cases old : ∃ i,t i=a
  · obtain ⟨i,hi⟩ := old
    refine ⟨i.castSucc,self.snoc ?_⟩
    intro j
    simp only [roster,Fin.snoc_castSucc,hi]
  · refine ⟨Fin.last n,self.snoc ?_⟩
    intro j
    simp only [roster,Fin.snoc_last]
    exact ⟨fun e=>(old ⟨j,e⟩).elim,fun e=>(hFresh j e).elim⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_false_original_tape_profile
#print axioms InvariantsUniversality.GregoryFragment.exists_one_slot_profile_roster
