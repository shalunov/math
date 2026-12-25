import IU1851ChristensenPrefixRegions

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

structure PrefixNode (H : Set Cantor) (Φ : BaireCode→CompactHitCode) (n : ℕ) where
  region : Set Cantor
  clopen : IsClopen region
  word : Fin n→ℕ
  good : H∩region⊆prefixRegion H Φ word

namespace PrefixNode

variable {H : Set Cantor} {Φ : BaireCode→CompactHitCode} {n : ℕ}

def childDigit (k : ℕ) : ℕ := (Nat.unpair k).1

def childCylinder (k : ℕ) : Set Cantor := finiteCylinder
  ((Encodable.decode (α:=Finset (ℕ×Bool)) (Nat.unpair k).2).getD ∅)

theorem childCode_read (a : ℕ) (U : Finset (ℕ×Bool)) :
    childDigit (Nat.pair a (Encodable.encode U))=a ∧
      childCylinder (Nat.pair a (Encodable.encode U))=finiteCylinder U := by
  simp only [childDigit,childCylinder,Nat.unpair_pair,Encodable.encodek,Option.getD_some,and_self]

def qualifies (N : PrefixNode H Φ n) (k : ℕ) : Prop :=
  H∩(N.region∩childCylinder k)⊆prefixRegion H Φ (Fin.snoc N.word (childDigit k)) ∧
    ∃ p∈H, N.region∩childCylinder k⊆prefixNeighborhood p (n+1)

noncomputable def candidate (N : PrefixNode H Φ n) (k : ℕ) : Set Cantor := by
  classical
  exact if N.qualifies k then N.region∩childCylinder k else ∅

theorem candidate_clopen (N : PrefixNode H Φ n) (k : ℕ) : IsClopen (N.candidate k) := by
  classical
  unfold candidate
  split
  · exact N.clopen.inter (isClopen_finiteCylinder _)
  · exact isClopen_empty

theorem qualifies_of_mem_candidate (N : PrefixNode H Φ n) {k : ℕ} {p : Cantor}
    (hp : p∈N.candidate k) : N.qualifies k := by
  classical
  by_contra h
  simpa only [candidate,ite_eq_right h,Set.notMem_empty] using hp

theorem mem_region_cylinder_of_mem_candidate (N : PrefixNode H Φ n) {k : ℕ}
    {p : Cantor} (hp : p∈N.candidate k) : p∈N.region∩childCylinder k := by
  classical
  simpa only [candidate,ite_eq_left (N.qualifies_of_mem_candidate hp)] using hp

theorem accumulates_to_child_candidate (N : PrefixNode H Φ n) {p : Cantor}
    (hp : p∈H∩N.region) : ∃ k, p∈N.candidate k := by
  classical
  have hpW := N.good hp
  rw [prefixRegion_eq_union_children N.word] at hpW
  obtain ⟨a,hpa⟩ := mem_iUnion.1 hpW
  obtain ⟨O,oO,hpO,hDom⟩ := prefixRegion_relative_open hpa
  have hOpen := ((N.clopen.isOpen.inter oO).inter (isOpen_prefixNeighborhood p (n+1)))
  have hpN : p∈(N.region∩O)∩prefixNeighborhood p (n+1) :=
    ⟨⟨hp.2,hpO⟩,fun _ _ => rfl⟩
  obtain ⟨U,hpU,hSub⟩ :=
    exists_finiteCylinder_subset_of_mem_nhds (hOpen.mem_nhds hpN)
  let k := Nat.pair a (Encodable.encode U)
  obtain ⟨hkDigit,hkCyl⟩ := childCode_read a U
  have hK : N.qualifies k := by
    constructor
    · intro q hq
      have hqU : q∈finiteCylinder U := hkCyl ▸ hq.2.2
      rw [show childDigit k=a from hkDigit]
      exact hDom ⟨hq.1,(hSub hqU).1.2⟩
    · refine ⟨p,hp.1,fun q hq => ?_⟩
      have hqU : q∈finiteCylinder U := hkCyl ▸ hq.2
      exact (hSub hqU).2
  exact ⟨k,by simpa only [candidate,ite_eq_left hK] using
    (show p∈N.region∩childCylinder k from ⟨hp.2,hkCyl.symm ▸ hpU⟩)⟩

noncomputable def stripped (N : PrefixNode H Φ n) (k : ℕ) : Set Cantor :=
  N.candidate k \ ⋃ i∈{i : ℕ | i<k},N.candidate i

theorem stripped_clopen (N : PrefixNode H Φ n) (k : ℕ) : IsClopen (N.stripped k) := by
  have hEarlier : IsClopen (⋃ i∈{i : ℕ | i<k},N.candidate i) :=
    ⟨(finite_lt_nat k).isClosed_biUnion (fun i _ => (N.candidate_clopen i).isClosed),
      isOpen_biUnion (fun i _ => (N.candidate_clopen i).isOpen)⟩
  exact (N.candidate_clopen k).inter hEarlier.compl

noncomputable def childRegion (N : PrefixNode H Φ n) (k : ℕ) : Set Cantor := by
  classical
  exact if (H∩N.stripped k).Nonempty then N.stripped k else ∅

theorem childRegion_subset_stripped (N : PrefixNode H Φ n) (k : ℕ) :
    N.childRegion k⊆N.stripped k := by
  classical
  unfold childRegion
  split
  · exact subset_rfl
  · exact empty_subset _

noncomputable def child (N : PrefixNode H Φ n) (k : ℕ) : PrefixNode H Φ (n+1) where
  region := N.childRegion k
  clopen := by
    classical
    unfold childRegion
    split
    · exact N.stripped_clopen k
    · exact isClopen_empty
  word := Fin.snoc N.word (childDigit k)
  good := by
    intro q hq
    have hqC : q∈N.candidate k := (N.childRegion_subset_stripped k hq.2).1
    exact (N.qualifies_of_mem_candidate hqC).1
      ⟨hq.1,N.mem_region_cylinder_of_mem_candidate hqC⟩

theorem child_subset (N : PrefixNode H Φ n) (k : ℕ) : (N.child k).region⊆N.region :=
  fun _ hp => (N.mem_region_cylinder_of_mem_candidate (N.childRegion_subset_stripped k hp).1).1

theorem child_has_member_H (N : PrefixNode H Φ n) (k : ℕ) {p : Cantor}
    (hp : p∈(N.child k).region) : (H∩(N.child k).region).Nonempty := by
  classical
  change p∈N.childRegion k at hp
  change (H∩N.childRegion k).Nonempty
  by_cases h : (H∩N.stripped k).Nonempty
  · simpa only [childRegion,ite_eq_left h] using h
  · have hE : p∈(∅ : Set Cantor) := by
      simpa only [childRegion,ite_eq_right h] using hp
    exact (notMem_empty _ hE).elim

theorem child_same_prefix (N : PrefixNode H Φ n) (k : ℕ) {p q : Cantor}
    (hp : p∈(N.child k).region) (hq : q∈(N.child k).region) :
    q∈prefixNeighborhood p (n+1) := by
  have hpC := (N.childRegion_subset_stripped k hp).1
  have hqC := (N.childRegion_subset_stripped k hq).1
  obtain ⟨r,_,hR⟩ := (N.qualifies_of_mem_candidate hpC).2
  intro i hi
  exact (hR (N.mem_region_cylinder_of_mem_candidate hqC) i hi).trans
    (hR (N.mem_region_cylinder_of_mem_candidate hpC) i hi).symm

theorem child_unique (N : PrefixNode H Φ n) {i j : ℕ} {p : Cantor}
    (hi : p∈(N.child i).region) (hj : p∈(N.child j).region) : i=j := by
  have hiS := N.childRegion_subset_stripped i hi
  have hjS := N.childRegion_subset_stripped j hj
  rcases lt_trichotomy i j with h|h|h
  · exact (hjS.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨h,hiS.1⟩⟩)).elim
  · exact h
  · exact (hiS.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨h,hjS.1⟩⟩)).elim

theorem exists_child_cover (N : PrefixNode H Φ n) {p : Cantor} (hp : p∈H∩N.region) :
    ∃ k, p∈(N.child k).region := by
  classical
  have h := N.accumulates_to_child_candidate hp
  let k := Nat.find h
  have hpS : p∈N.stripped k := by
    refine ⟨Nat.find_spec h,?_⟩
    intro hpE
    obtain ⟨i,hi⟩ := mem_iUnion.1 hpE
    obtain ⟨hiL,hiC⟩ := mem_iUnion.1 hi
    exact (not_le_of_gt hiL) (Nat.find_min' h hiC)
  have hNE : (H∩N.stripped k).Nonempty := ⟨p,hp.1,hpS⟩
  exact ⟨k,by
    change p∈N.childRegion k
    simpa only [childRegion,ite_eq_left hNE] using hpS⟩

end PrefixNode

#print axioms PrefixNode.exists_child_cover
#print axioms PrefixNode.child_same_prefix

end InvariantsUniversality.Return.CountableSeparation
