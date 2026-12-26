import IU254PairTransfer

open Set TopologicalSpace

namespace InvariantsUniversality.LeastSupports.IdealField

theorem clopen_prefix_box {I : Type} (F : Finset I) (V : I → Set Shift)
    (h : ∀ i ∈ F, ∃ x : Shift, ∃ n : ℕ, V i = PiNat.cylinder x n) :
    IsClopen ((F : Set I).pi V) := by
  constructor
  · apply isClosed_set_pi
    intro i hi
    obtain ⟨x,n,e⟩ := h i hi
    rw [e,PiNat.cylinder_eq_pi]
    exact isClosed_set_pi fun _ _ => isClosed_singleton
  · apply isOpen_set_pi F.finite_toSet
    intro i hi
    obtain ⟨x,n,e⟩ := h i hi
    rw [e]
    exact PiNat.isOpen_cylinder (fun _ => Bool) x n

/-- Restrict the base to a finite box. Tail translations preserve its
cell restrictions, and the new slot lies outside both the previously
used slots and the slots read by the box. -/
theorem fresh_box {L : Type} (i : L × ℕ) (N : ℕ) (used : Finset (SlotIndex L))
    {B : Set (Parameters L)} (ho : IsOpen B) (hne : B.Nonempty) :
    ∃ s : SlotIndex L, s.1 = i ∧ N ≤ s.2.1 ∧ s ∉ used ∧
      ∃ A : Set (Reduced s), IsClopen A ∧ A.Nonempty ∧ (redact s ⁻¹' A) ⊆ B ∧
        ∀ d ∈ A, ∀ t, tailAction s d t ∈ A := by
  classical
  obtain ⟨⟨x,u⟩,h⟩ := hne
  obtain ⟨P,Q,hP,hQ,hx,hu,hPQ⟩ := isOpen_prod_iff.mp ho x u h
  obtain ⟨_,⟨V,F,hV,rfl⟩,hxF,hFP⟩ :=
    (isTopologicalBasis_pi (fun _ : L × ℕ =>
      PiNat.isTopologicalBasis_cylinders (fun _ => Bool))).exists_subset_of_mem_open hx hP
  obtain ⟨_,⟨W,G,hW,rfl⟩,huG,hGQ⟩ :=
    (isTopologicalBasis_pi (fun _ : SlotIndex L =>
      PiNat.isTopologicalBasis_cylinders (fun _ => Bool))).exists_subset_of_mem_open hu hQ
  have ht : ∃ T ≥ N, ∀ y ∈ V i, ∀ z : Shift, (∀ k < T, z k = y k) → i ∈ F → z ∈ V i := by
    by_cases hi : i ∈ F
    · obtain ⟨v,n,hv⟩ := hV i hi
      refine ⟨max N n,le_max_left _ _,?_⟩
      rw [hv]
      exact fun y hy z hz _ k hk => (hz k (hk.trans_le (le_max_right _ _))).trans (hy k hk)
    · exact ⟨N,le_rfl,fun _ _ _ _ h' => (hi h').elim⟩
  obtain ⟨T,hT,htail⟩ := ht
  obtain ⟨m,hm⟩ := ((used ∪ G).finite_toSet.image (fun p => p.2.2)).exists_notMem
  let s : SlotIndex L := (i,T,m)
  have hs : s ∉ used ∪ G := fun hs => hm ⟨s,hs,rfl⟩
  have hneq (j : SlotIndex L) (hj : j ∈ G) : j ≠ s := fun e =>
    hs (Finset.mem_union.2 (Or.inr (e ▸ hj)))
  let put (d : Reduced s) := pack s (d,u s)
  let A := put ⁻¹' ((F : Set (L × ℕ)).pi V ×ˢ (G : Set (SlotIndex L)).pi W)
  have read (d : Reduced s) (j : SlotIndex L) (hj : j ∈ G) :
      (put d).2 j = d.2 ⟨j,hneq j hj⟩ := pack_other s d _ ⟨j,hneq j hj⟩
  refine ⟨s,rfl,hT,fun h' => hs (Finset.mem_union.2 (Or.inl h')),A,?_,?_,?_,?_⟩
  · exact ((clopen_prefix_box F V hV).prod (clopen_prefix_box G W hW)).preimage
      ((pack s).continuous.comp (continuous_id.prodMk continuous_const))
  · let d : Reduced s := (x,fun j => u j.val)
    refine ⟨d,hxF,?_⟩
    intro j hj
    rw [read d j hj]
    exact huG j hj
  · intro q hq
    obtain ⟨⟨d,t⟩,rfl⟩ := (pack s).surjective q
    rw [mem_preimage,redact_pack] at hq
    apply hPQ
    refine ⟨hFP hq.1,hGQ ?_⟩
    intro j hj
    have hj' := hq.2 j hj
    rw [read d j hj] at hj'
    exact (pack_other s d t ⟨j,hneq j hj⟩).symm ▸ hj'
  · intro d hd t
    constructor
    · intro j hj
      change (tailAction s d t).1 j ∈ V j
      by_cases e : j = i
      · subst j
        apply htail (d.1 i) (hd.1 i hj) _ _ hj
        intro k hk
        simp only [tailAction,slotShift_outside s (fun _ => t) i k (Or.inr hk),Bool.xor_false]
      · have he : (tailAction s d t).1 j = d.1 j := by
          funext k
          simp only [tailAction,slotShift_outside s (fun _ => t) j k (Or.inl e),Bool.xor_false]
        rw [he]
        exact hd.1 j hj
    · intro j hj
      rw [read _ j hj]
      have hj' := hd.2 j hj
      rw [read d j hj] at hj'
      exact hj'

#print axioms clopen_prefix_box
#print axioms fresh_box

end InvariantsUniversality.LeastSupports.IdealField
