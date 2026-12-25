import IU1852ActualExteriorWindows
import IU1851ChristensenPrefixRegions

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

abbrev BaireWord := Σ n : ℕ, Fin n→ℕ

namespace BaireWord

def cylinder (s : BaireWord) : Set BaireCode := {z | ExtendsWord s.2 z}

def take (z : BaireCode) (n : ℕ) : BaireWord := ⟨n,fun i => z i.val⟩

theorem self_mem_take (z : BaireCode) (n : ℕ) : z∈(take z n).cylinder :=
  fun _ => rfl

theorem cylinder_isOpen (s : BaireWord) : IsOpen s.cylinder := by
  have e : s.cylinder = ⋂ i∈(univ : Set (Fin s.1)),
      (fun z : BaireCode => z i.val) ⁻¹' {s.2 i} := by
    ext z
    simp only [cylinder,mem_ofPred_eq,ExtendsWord,mem_iInter,mem_univ,mem_preimage,
      mem_singleton_iff,true_implies]
  rw [e]
  exact (finite_univ : (univ : Set (Fin s.1)).Finite).isOpen_biInter fun i _ =>
    (isOpen_discrete _).preimage (continuous_apply i.val)

theorem exists_take_subset_of_mem_nhds {z : BaireCode} {O : Set BaireCode}
    (hz : O∈𝓝 z) (B : ℕ) : ∃ n≥B,(take z n).cylinder⊆O := by
  classical
  obtain ⟨_,⟨A,J,_hA,rfl⟩,hzJ,hJO⟩ :=
    (isTopologicalBasis_pi (fun _ : ℕ => isTopologicalBasis_singletons ℕ)).mem_nhds_iff.1 hz
  obtain ⟨M,hM⟩ := J.finite_toSet.bddAbove
  let n := max B (M+1)
  refine ⟨n,le_max_left _ _,?_⟩
  intro w hw
  apply hJO
  intro i hi
  have hiN : i<n := (Nat.lt_succ_of_le (hM hi)).trans_le (le_max_right _ _)
  have hwZ : w i=z i := hw ⟨i,hiN⟩
  rw [hwZ]
  exact hzJ i hi

theorem exists_nonsmall_subcylinder {P : Set Cantor} {Φ : BaireCode→Cantor}
    {O : Set BaireCode} (hO : IsOpen O) (hLarge : ¬ SmallIn P (Φ '' O)) (B : ℕ) :
    ∃ s : BaireWord, B≤s.1 ∧ s.cylinder⊆O ∧ ¬ SmallIn P (Φ '' s.cylinder) := by
  classical
  let S := {s : BaireWord // B≤s.1 ∧ s.cylinder⊆O}
  have hCover : Φ '' O⊆⋃ s : S,Φ '' s.val.cylinder := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn,hSub⟩ := exists_take_subset_of_mem_nhds (hO.mem_nhds hz) B
    exact mem_iUnion.2 ⟨⟨take z n,hn,hSub⟩,⟨z,self_mem_take z n,rfl⟩⟩
  have hOne : ∃ s : S,¬ SmallIn P (Φ '' s.val.cylinder) := by
    by_contra h
    have hEach (s : S) : SmallIn P (Φ '' s.val.cylinder) :=
      not_not.1 (fun hS => h ⟨s,hS⟩)
    exact hLarge ((SmallIn.iUnion_countable hEach).mono hCover)
  obtain ⟨s,hs⟩ := hOne
  exact ⟨s.val,s.property.1,s.property.2,hs⟩

end BaireWord

/-- This is the exact missing source-cylinder step in the printed
argument. The domain cylinder is inside the actual parent, images
land in the actual disjoint windows, and their opposite subset is
still nonsmall. Prefix lengths increase, not just their labels. -/
theorem actual_nonsmall_baire_children {P K : Set Cantor} (hK : IsClosed K) (hPK : P⊆K)
    {Φ : BaireCode→Cantor} (hCont : Continuous Φ) (hRange : range Φ=P)
    (s : BaireWord) (hLarge : ¬ SmallIn P (Φ '' s.cylinder)) :
    ∃ p∈K,p∉P ∧ ∃ V : ℕ→Set Cantor,∃ child : ℕ→BaireWord,
      (∀ n, IsClopen (V n) ∧ V n⊆prefixNeighborhood p n) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ n, s.1< (child n).1 ∧ (child n).cylinder⊆s.cylinder ∧
        Φ '' (child n).cylinder⊆V n ∧ ¬ SmallIn P (Φ '' (child n).cylinder) := by
  have hAP : Φ '' s.cylinder⊆P := fun _ ⟨z,_,hz⟩ => hRange ▸ (show _ ∈ range Φ from ⟨z,hz⟩)
  obtain ⟨p,hpK,hpP,V,hV,hDis⟩ := actual_nonsmall_exterior_windows hK hPK hAP hLarge
  have hChild (n : ℕ) : ∃ t : BaireWord, s.1<t.1 ∧ t.cylinder⊆s.cylinder ∧
      Φ '' t.cylinder⊆V n ∧ ¬ SmallIn P (Φ '' t.cylinder) := by
    let O := s.cylinder∩Φ ⁻¹' V n
    have hO : IsOpen O := s.cylinder_isOpen.inter ((hV n).1.isOpen.preimage hCont)
    have e : Φ '' O=(Φ '' s.cylinder)∩V n := by
      ext q
      constructor
      · rintro ⟨z,⟨hz,hV⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,hV⟩
      · rintro ⟨⟨z,hz,rfl⟩,hV⟩
        exact ⟨z,⟨hz,hV⟩,rfl⟩
    have hLargeO : ¬ SmallIn P (Φ '' O) := e.symm ▸ (hV n).2.2
    obtain ⟨t,hlen,hSub,ht⟩ := BaireWord.exists_nonsmall_subcylinder hO hLargeO (s.1+1)
    exact ⟨t,hlen,fun _ h => (hSub h).1,fun _ ⟨z,hz,he⟩ => he ▸ (hSub hz).2,ht⟩
  choose child hLen hNest hInto hNonSmall using hChild
  exact ⟨p,hpK,hpP,V,child,fun n => ⟨(hV n).1,(hV n).2.1⟩,hDis,
    fun n => ⟨hLen n,hNest n,hInto n,hNonSmall n⟩⟩

#print axioms actual_nonsmall_baire_children

end InvariantsUniversality.Return.CountableSeparation
