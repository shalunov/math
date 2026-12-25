import IU1853PrintedPolar

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

/-- A single countable list separates arbitrary pairs modulo finite sets.
For the exact separating test use complements, deleting the finite part
of the first set that was missed by the original separator. -/
theorem separation_of_readers_mod_finite {N : Type*} [Countable N] (I : PrintedIdeal N)
    (hF : IsFrechet I) (C : ℕ → Set N)
    (h : ∀ A ∈ I.carrier, ∀ B ∈ (polar I).carrier,
      ∃ k, (A \ C k).Finite ∧ (B ∩ C k).Finite) :
    IsCountablySeparated I := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × Finset N)
  let D (t : ℕ × Finset N) := (C t.1 ∪ (t.2 : Set N))ᶜ
  refine ⟨D ∘ e,?_⟩
  intro A hA U hU
  obtain ⟨B,hBU,hB,hInf⟩ := exists_infinite_orthogonal_subset I hF hU
  obtain ⟨k,ha,hb⟩ := h A hA B hB
  obtain ⟨n,hn⟩ := he (k,ha.toFinset)
  refine ⟨n,?_⟩
  rw [comp_apply,hn]
  change Disjoint (C k ∪ (ha.toFinset : Set N))ᶜ A ∧ U ∩ (C k ∪ (ha.toFinset : Set N))ᶜ ∉ I.carrier
  rw [ha.coe_toFinset]
  constructor
  · apply Set.disjoint_left.2
    intro x hx hxA
    exact hx (or_iff_not_imp_left.2 fun hxc => ⟨hxA,hxc⟩)
  · intro hBad
    have hrest := hB _ hBad
    apply hInf
    refine ((hb.union ha).union hrest).subset ?_
    intro x hx
    by_cases hxc : x ∈ C k ∪ (A \ C k)
    · exact Or.inl (hxc.elim (fun hc => Or.inl ⟨hx,hc⟩) Or.inr)
    · exact Or.inr ⟨⟨hBU hx,hxc⟩,hx⟩

/-- Two sets with finite overlap suffice at each index. Replacing the
second by the complement of the first changes only finitely many
relevant points of B. -/
theorem separation_of_weak_readers {N : Type*} [Countable N] (I : PrintedIdeal N)
    (hF : IsFrechet I) (C D : ℕ → Set N) (hf : ∀ k, (C k ∩ D k).Finite)
    (h : ∀ A ∈ I.carrier, ∀ B ∈ (polar I).carrier,
      ∃ k, (A \ C k).Finite ∧ (B \ D k).Finite) :
    IsCountablySeparated I := by
  apply separation_of_readers_mod_finite I hF C
  intro A hA B hB
  obtain ⟨k,ha,hb⟩ := h A hA B hB
  refine ⟨k,ha,(hb.union (hf k)).subset ?_⟩
  intro x hx
  by_cases hd : x ∈ D k
  · exact Or.inr ⟨hx.2,hd⟩
  · exact Or.inl ⟨hx.1,hd⟩

/-- Exact readers on the space of disjoint pairs apply to every pair
after removing the finite intersection from the second coordinate. -/
theorem separation_of_disjoint_readers {N : Type*} [Countable N] (I : PrintedIdeal N)
    (hF : IsFrechet I) (C : ℕ → Set N)
    (h : ∀ A ∈ I.carrier, ∀ B ∈ (polar I).carrier, Disjoint A B →
      ∃ k, A ⊆ C k ∧ Disjoint B (C k)) :
    IsCountablySeparated I := by
  apply separation_of_readers_mod_finite I hF C
  intro A hA B hB
  have hd : Disjoint A (B \ A) := Set.disjoint_left.2 (fun _ hx hy => hy.2 hx)
  obtain ⟨k,ha,hb⟩ := h A hA (B \ A) ((polar I).subset_mem sdiff_subset hB) hd
  refine ⟨k,?_,(hB A hA).subset ?_⟩
  · rw [sdiff_eq_empty.mpr ha]
    exact finite_empty
  · intro x hx
    refine ⟨?_,hx.1⟩
    by_contra hn
    exact Set.disjoint_left.1 hb ⟨hx.1,hn⟩ hx.2

#print axioms separation_of_readers_mod_finite
#print axioms separation_of_weak_readers
#print axioms separation_of_disjoint_readers

end InvariantsUniversality.Return.CountableSeparation
