module
public import JointGroupsPPCountableExact

@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem PPInstance.fiber_subset_of_same_shape {A : Type u} [AddCommGroup A]
    (P Q : PPInstance A) (h : P.1 = Q.1) {x : A}
    (hp : x ∈ P.solutions) (hq : x ∈ Q.solutions) : P.solutions ⊆ Q.solutions := by
  rcases P with ⟨S,c⟩
  rcases Q with ⟨T,d⟩
  change S = T at h
  subst T
  exact PPShape.fiber_subset_of_intersects S hp hq

theorem pp_compactness_of_sequenceQuotient {A : Type u} [AddCommGroup A]
    (F : Set (PPInstance (SequenceQuotient A))) (hF : FinitePrefixSatisfiable F) :
    ∃ x, ∀ P ∈ F, x ∈ P.solutions := by
  by_cases h0 : F.Nonempty
  · obtain ⟨P₀,hP₀⟩ := h0
    obtain ⟨f,hfi⟩ := exists_injective_nat PPShape
    let G (k : ℕ) : PPInstance (SequenceQuotient A) :=
      if h : ∃ P ∈ F, f P.1 = k then h.choose else P₀
    have hG (k : ℕ) : G k ∈ F := by
      unfold G
      split_ifs with h
      · exact h.choose_spec.1
      · exact hP₀
    have hg (P : PPInstance (SequenceQuotient A)) (hP : P ∈ F) :
        (G (f P.1)).1 = P.1 := by
      have h : ∃ Q ∈ F, f Q.1 = f P.1 := ⟨P,hP,rfl⟩
      apply hfi
      unfold G
      rw [dite_eq_left h]
      exact h.choose_spec.2
    have hs (n : ℕ) : ∃ x, ∀ i < n, x ∈ (G i).solutions := by
      obtain ⟨x,hx⟩ := hF ((Finset.range n).image G) (by
        intro z hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        exact hG i)
      exact ⟨x,fun i hi => hx (G i) (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)⟩
    obtain ⟨x,hx⟩ := countable_pp_compactness_of_sequenceQuotient G hs
    refine ⟨x,fun P hP => ?_⟩
    let Q := G (f P.1)
    obtain ⟨y,hy⟩ := hF {P,Q} (by
      intro z hz
      change z ∈ ({P,Q} : Finset _) at hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hP
      · exact hG _)
    exact PPInstance.fiber_subset_of_same_shape Q P (hg P hP)
      (hy Q (by simp)) (hy P (by simp)) (hx (f P.1))
  · exact ⟨0,fun P hP => False.elim (h0 ⟨P,hP⟩)⟩

#print axioms pp_compactness_of_sequenceQuotient
end
end IU.Root.Ch17.JointGroups
