import IUGregoryActualPosetROCore
import Mathlib.Order.Zorn

universe u

namespace SparseNames
open Order Set

def DenseBelow {P : Type u} [Preorder P] (S : P → Prop) : Prop :=
  ∀ p, ∃ q ≤ p, S q

end SparseNames
namespace SparseNames
open Order Set

def Compatible {P : Type u} [Preorder P] (p q : P) : Prop :=
  ∃ r, r ≤ p ∧ r ≤ q

theorem compatible_comm {P : Type u} [Preorder P] {p q : P} :
    Compatible p q ↔ Compatible q p :=
  ⟨fun ⟨r, hp, hq⟩ => ⟨r, hq, hp⟩, fun ⟨r, hq, hp⟩ => ⟨r, hp, hq⟩⟩

/-- Actual maximal deciding antichain. The union of a chain of incompatible
deciding subsets is still an incompatible subset of the deciding set. -/
theorem exists_deciding_antichain {P : Type u} [Preorder P]
    (S : P → Prop) (hS : DenseBelow S) :
    ∃ A : Set P, (∀ p ∈ A, S p) ∧
      A.Pairwise (fun p q => ¬ Compatible p q) ∧
      ∀ p, ∃ q ∈ A, Compatible p q := by
  classical
  let F : Set (Set P) := {T : Set P | (∀ p ∈ T, S p) ∧ T.Pairwise (fun p q => ¬Compatible p q)}
  obtain ⟨A, hA⟩ := zorn_subset F (by
    intro C hc hchain
    refine ⟨⋃₀ C, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨T, hTC, hpt⟩ := mem_sUnion.1 hp
      exact (hc hTC).1 p hpt
    · intro p hp q hq hpq
      obtain ⟨T, hTC, hpt⟩ := mem_sUnion.1 hp
      obtain ⟨U, hUC, hqu⟩ := mem_sUnion.1 hq
      obtain h | h := hchain.total hTC hUC
      · exact (hc hUC).2 (h hpt) hqu hpq
      · exact (hc hTC).2 hpt (h hqu) hpq)
  have hA' := (maximal_iff.1 hA)
  refine ⟨A, hA'.1.1, hA'.1.2, ?_⟩
  intro p
  by_contra! hp
  obtain ⟨q, hqp, hq⟩ := hS p
  have hn : ∀ r ∈ A, ¬ Compatible q r := by
    intro r hr hqr
    obtain ⟨s, hsq, hsr⟩ := hqr
    exact hp r hr ⟨s, hsq.trans hqp, hsr⟩
  have hqA : q ∉ A := fun h => hn q h ⟨q, le_rfl, le_rfl⟩
  have hnew : insert q A ∈ F := by
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases mem_insert_iff.1 hr with rfl | hr
      · exact hq
      · exact hA'.1.1 r hr
    · intro a ha b hb hab
      rcases mem_insert_iff.1 ha with rfl | haa <;> rcases mem_insert_iff.1 hb with rfl | hbb
      · exact (hab rfl).elim
      · exact hn b hbb
      · exact fun h => hn a haa (compatible_comm.1 h)
      · exact hA'.1.2 haa hbb hab
  have eq := hA'.2 hnew (fun a ha => mem_insert_of_mem _ ha)
  exact hqA (eq.symm ▸ mem_insert _ _)

end SparseNames

namespace EastonGround
open Set Order

/-- Incompatible actual conditions have disjoint literal regular
opens. Both extensions are taken in the same original poset. -/
theorem condition_disjoint_of_incompatible {P : Type u} [Preorder P]
    {p q : P} (h : ¬SparseNames.Compatible p q) :
    Disjoint (condition p) (condition q) := by
  apply disjoint_iff_inf_le.mpr
  change ∀ x,x∈roSet (condition p⊓condition q)→x∈roSet (⊥ : PosetRO P)
  intro x hx
  obtain ⟨hp,hq⟩ := (roSet_inf (condition p) (condition q) x).mp hx
  have fp : ∀ r≤x,∃ s≤r,s≤p := (lower_mem_double (principalDown P p) x).mp hp
  have fq : ∀ r≤x,∃ s≤r,s≤q := (lower_mem_double (principalDown P q) x).mp hq
  obtain ⟨r,hrx,hrp⟩ := fp x le_rfl
  obtain ⟨t,htr,htq⟩ := fq r hrx
  exact (h ⟨t,htr.trans hrp,htq⟩).elim

end EastonGround

#print axioms SparseNames.exists_deciding_antichain
#print axioms EastonGround.condition_disjoint_of_incompatible
