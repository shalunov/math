import IU1851CompactSubsetOfActualKRealization

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- Small means covered by countably many compact subsets of the
same P, not just sigma-compact in the subspace topology of A. -/
def SmallIn (P A : Set Cantor) : Prop :=
  ∃ C : ℕ→Set Cantor, (∀ n,IsCompact (C n) ∧ C n⊆P) ∧ A⊆⋃ n,C n

theorem smallIn_empty (P : Set Cantor) : SmallIn P ∅ :=
  ⟨fun _ => ∅,fun _ => ⟨isCompact_empty,empty_subset _⟩,empty_subset _⟩

theorem SmallIn.mono {P A B : Set Cantor} (hB : SmallIn P B) (h : A⊆B) :
    SmallIn P A := by
  obtain ⟨C,hC,hCover⟩ := hB
  exact ⟨C,hC,h.trans hCover⟩

theorem SmallIn.of_isCompact {P F : Set Cantor} (hF : IsCompact F) (hFP : F⊆P) :
    SmallIn P F :=
  ⟨fun _ => F,fun _ => ⟨hF,hFP⟩,fun _ hx => mem_iUnion.2 ⟨0,hx⟩⟩

theorem SmallIn.iUnion_nat {P : Set Cantor} {A : ℕ→Set Cantor}
    (hA : ∀ n,SmallIn P (A n)) : SmallIn P (⋃ n,A n) := by
  classical
  choose C hC hCover using hA
  refine ⟨fun k => C (Nat.unpair k).1 (Nat.unpair k).2,fun k => hC _ _,?_⟩
  intro p hp
  obtain ⟨n,hn⟩ := mem_iUnion.1 hp
  obtain ⟨k,hk⟩ := mem_iUnion.1 (hCover n hn)
  exact mem_iUnion.2 ⟨Nat.pair n k,by simpa only [Nat.unpair_pair] using hk⟩

theorem SmallIn.iUnion_countable {ι : Type*} [Countable ι] {P : Set Cantor} {A : ι→Set Cantor}
    (hA : ∀ i,SmallIn P (A i)) : SmallIn P (⋃ i,A i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let _ : IsEmpty ι := h
    have he : (⋃ i,A i)=∅ := iUnion_of_empty A
    rw [he]
    exact smallIn_empty P
  | inr h =>
    let _ : Nonempty ι := h
    obtain ⟨e,he⟩ := exists_surjective_nat ι
    apply (SmallIn.iUnion_nat (fun n => hA (e n))).mono
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.1 hp
    obtain ⟨n,rfl⟩ := he i
    exact mem_iUnion.2 ⟨n,hi⟩

theorem SmallIn.union {P A B : Set Cantor} (hA : SmallIn P A) (hB : SmallIn P B) :
    SmallIn P (A∪B) := by
  let S : Bool→Set Cantor := fun b => if b then A else B
  have hS (b : Bool) : SmallIn P (S b) := by
    cases b
    · exact hB
    · exact hA
  apply (SmallIn.iUnion_countable hS).mono
  intro p hp
  exact hp.elim (fun ha => mem_iUnion.2 ⟨true,ha⟩) (fun hb => mem_iUnion.2 ⟨false,hb⟩)

/-- Remove the union of the relatively small basic open parts of A.
Every removed part is counted using the actual finite-cylinder base. -/
def discardedBasicSmall (P A : Set Cantor) : Set Cantor :=
  ⋃ F : Finset (ℕ×Bool), ⋃ (_ : SmallIn P (A∩finiteCylinder F)), A∩finiteCylinder F

def nonSmallCore (P A : Set Cantor) : Set Cantor := A \ discardedBasicSmall P A

theorem discardedBasicSmall_small (P A : Set Cantor) :
    SmallIn P (discardedBasicSmall P A) :=
  SmallIn.iUnion_countable fun F => by
    by_cases h : SmallIn P (A∩finiteCylinder F)
    · exact h.mono (iUnion_subset fun _ => subset_rfl)
    · exact (smallIn_empty P).mono (iUnion_subset fun h' => (h h').elim)

theorem nonSmallCore_not_small {P A : Set Cantor} (hA : ¬ SmallIn P A) :
    ¬ SmallIn P (nonSmallCore P A) := by
  classical
  intro hc
  apply hA
  apply (hc.union (discardedBasicSmall_small P A)).mono
  intro p hp
  by_cases h : p∈discardedBasicSmall P A
  · exact Or.inr h
  · exact Or.inl ⟨hp,h⟩

theorem not_small_inter_open_of_mem_nonSmallCore {P A O : Set Cantor} {p : Cantor}
    (hp : p∈nonSmallCore P A) (hO : IsOpen O) (hpO : p∈O) :
    ¬ SmallIn P (A∩O) := by
  intro hSmall
  obtain ⟨F,hpF,hFO⟩ := exists_finiteCylinder_subset_of_mem_nhds (hO.mem_nhds hpO)
  have hSmallF : SmallIn P (A∩finiteCylinder F) :=
    hSmall.mono (fun _ h => ⟨h.1,hFO h.2⟩)
  exact hp.2 (mem_iUnion.2 ⟨F,mem_iUnion.2 ⟨hSmallF,hp.1,hpF⟩⟩)

theorem nonSmallCore_has_actual_exterior_cluster {P A K : Set Cantor} (hK : IsClosed K)
    (hP : P⊆K) (hAP : A⊆P) (hA : ¬ SmallIn P A) :
    ∃ p, p∈K ∧ p∉P ∧ p∈closure (nonSmallCore P A) := by
  classical
  have hSub : closure (nonSmallCore P A)⊆K := closure_minimal
    (Set.Subset.trans sdiff_subset (hAP.trans hP)) hK
  by_contra h
  have hCl : closure (nonSmallCore P A)⊆P := by
    intro p hp
    by_contra hn
    exact h ⟨p,hSub hp,hn,hp⟩
  have hSmall : SmallIn P (closure (nonSmallCore P A)) := .of_isCompact isClosed_closure.isCompact hCl
  exact nonSmallCore_not_small hA (hSmall.mono subset_closure)

#print axioms nonSmallCore_has_actual_exterior_cluster
#print axioms not_small_inter_open_of_mem_nonSmallCore

end InvariantsUniversality.Return.CountableSeparation
