import IU1853UnsyncedMatrix

open Set Function Filter
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Compactness in the countable product of the two colours yields a
single limiting colouring. Every finite matrix sees that colouring
simultaneously after padding all coordinates to one arbitrarily late
level. Empty factors impose no condition on the other length bounds. -/
theorem compact_level_colouring {n : ℕ} (c : (Front n → BinNode) → Bool) :
    ∃ f : (Front n → BinNode) → Bool, ∀ X : Front n → Set BinNode,
      (∀ i, (X i).Finite) → ∀ k : ℕ, ∃ L : ℕ, k ≤ L ∧
      (∀ i, ∀ x ∈ X i, x.length ≤ L) ∧
      ∀ x : Front n → BinNode, (∀ i, x i ∈ X i) →
        c (fun i => padLevel L (x i)) = f x := by
  classical
  let g (m : ℕ) (x : Front n → BinNode) := c (fun i => padLevel m (x i))
  obtain ⟨f,l,hl,hf⟩ := CompactSpace.tendsto_subseq g
  refine ⟨f,?_⟩
  intro X hX k
  let _ : ∀ i, Finite (X i) := fun i => Set.finite_coe_iff.2 (hX i)
  have lengths : ∀ᶠ j in atTop, ∀ i, ∀ x ∈ X i, x.length ≤ l j := by
    refine eventually_all.2 fun i => (hX i).eventually_all.2 fun x _ => ?_
    exact (eventually_ge_atTop x.length).mono (fun j hj => hj.trans (hl.id_le j))
  have stable (x : Front n → BinNode) : ∀ᶠ j in atTop, g (l j) x = f x :=
    (tendsto_pi_nhds.1 hf x).eventually_mem
      ((isOpen_discrete {f x}).mem_nhds (mem_singleton (f x)))
  have colours : ∀ᶠ j in atTop, ∀ y : ∀ i, X i,
      g (l j) (fun i => (y i).val) = f (fun i => (y i).val) :=
    eventually_all.2 fun y => stable (fun i => (y i).val)
  obtain ⟨j,hk,hLen,hCol⟩ := ((eventually_ge_atTop k).and (lengths.and colours)).exists
  exact ⟨l j,hk.trans (hl.id_le j),hLen,fun x hx => hCol (fun i => ⟨x i,hx i⟩)⟩

#print axioms compact_level_colouring

end InvariantsUniversality.Return.CountableSeparation.Milliken
