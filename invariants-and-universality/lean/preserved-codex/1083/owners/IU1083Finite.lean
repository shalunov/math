import IU1083Syntax

/-!
A precise use of "sufficiently large finite fragment". Each member of
the filter contains all transitive sets satisfying the fixed axioms
and a single finite list of instances. Lists are chosen before a model,
a name or a generic filter.
-/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

namespace FO
open Filter

structure Basic (M : Z) : Prop where
  trans : M.IsTransitive
  infinity : ZFSet.omega ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x,y} : Z) ∈ M
  union : ∀ x ∈ M, sUnion x ∈ M
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔ z ⊆ x
  choice : ∀ x ∈ M, ∃ a ∈ M, a.IsOrdinal ∧ ∃ f ∈ M, Covers x a f

inductive Instance where
  | sep {n : ℕ} (φ : Form (n+1))
  | coll {n : ℕ} (φ : Form (n+2))

def holds (M : Z) : Instance → Prop
  | .sep (n := n) φ => ∀ e : Env n, In M e → ∀ x ∈ M,
    x.sep (fun z => sat M φ (Fin.cons z e)) ∈ M
  | .coll (n := n) φ => ∀ e : Env n, In M e → ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ x,
      (∃ w ∈ M, sat M φ (Fin.cons w (Fin.cons z e))) →
      ∃ w ∈ y, sat M φ (Fin.cons w (Fin.cons z e))

def Theory (L : List Instance) (M : Z) := Basic M ∧ ∀ s ∈ L, holds M s

def finiteZFC : Filter Z where
  sets := {S | ∃ L, ∀ M, Theory L M → M ∈ S}
  univ_sets := ⟨[],fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨L,h⟩ k
    exact ⟨L,fun M hM => k (h M hM)⟩
  inter_sets := by
    rintro S T ⟨L,h⟩ ⟨K,k⟩
    exact ⟨L ++ K,fun M hM =>
      ⟨h M ⟨hM.1,fun s hs => hM.2 s (List.mem_append_left K hs)⟩,
       k M ⟨hM.1,fun s hs => hM.2 s (List.mem_append_right L hs)⟩⟩⟩

theorem finite_iff {P : Z → Prop} :
    (∀ᶠ M in finiteZFC, P M) ↔ ∃ L, ∀ M, Theory L M → P M := Iff.rfl

theorem basic : ∀ᶠ M in finiteZFC, Basic M := finite_iff.mpr ⟨[],fun _ h => h.1⟩

theorem instance_holds (s : Instance) : ∀ᶠ M in finiteZFC, holds M s :=
  finite_iff.mpr ⟨[s],fun _ h => h.2 s (by simp)⟩

theorem full_use (H : FullZFC M) {P : Z → Prop} (h : ∀ᶠ N in finiteZFC, P N) : P M := by
  obtain ⟨L,k⟩ := finite_iff.mp h
  refine k M ⟨⟨H.trans,H.infinity,H.pairing,H.union,H.power,H.choice⟩,fun s _ => ?_⟩
  cases s with
  | sep φ => exact H.sep φ
  | coll φ => exact H.collect φ

theorem gather {α : Type} (L : List α) {p : α → Z → Prop}
    (h : ∀ i, ∀ᶠ M in finiteZFC, p i M) :
    ∀ᶠ M in finiteZFC, ∀ i ∈ L, p i M := by
  induction L with
  | nil => simp
  | cons a l ih =>
    filter_upwards [h a,ih] with M ha k i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact k i hi

end FO

end IU1083
