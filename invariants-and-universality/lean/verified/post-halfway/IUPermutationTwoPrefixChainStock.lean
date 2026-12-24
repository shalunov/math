import SameGraphEnvelope

namespace InvariantsUniversality.PolishPermutation
open Set Filter Function Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology

def TwoPrefixEq (n : ℕ) (a b : Equiv.Perm ℕ) : Prop :=
  ∀ i<n,a i=b i ∧ a.symm i=b.symm i

theorem left_correction_keeps_two_prefix (n : ℕ) (a v : Equiv.Perm ℕ)
    (h : ∀ k<n,v k=k ∧ v (a k)=a k) : TwoPrefixEq n (v*a) a := by
  intro k hk
  change (v (a k)=a k) ∧ a.symm (v.symm k)=a.symm k
  exact ⟨(h k hk).2,congrArg a.symm ((congrArg v.symm (h k hk).1).symm.trans (v.symm_apply_apply k))⟩

theorem exact_two_prefix_chain_converges (p : ℕ→Equiv.Perm ℕ)
    (h : ∀ n,TwoPrefixEq n (p (n+1)) (p n)) : ∃ q,Tendsto p atTop (𝓝 q) := by
  let a (i : ℕ) := p (i+1) i
  let b (i : ℕ) := (p (i+1)).symm i
  have hv (i k : ℕ) : p (i+1+k) i=a i ∧ (p (i+1+k)).symm i=b i := by
    induction k with
    | zero=>exact ⟨rfl,rfl⟩
    | succ k ih =>
      have e := h (i+1+k) i (by omega)
      exact ⟨e.1.trans ih.1,e.2.trans ih.2⟩
  have he (i : ℕ) : ∀ᶠ n : ℕ in atTop,p n i=a i ∧ (p n).symm i=b i := by
    refine eventually_atTop.mpr ⟨i+1,fun n hn=>?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hv i k
  have hPair : Tendsto (pairCode ∘ p) atTop (𝓝 (a,b)) := by
    apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_const_nhds.congr' ((he i).mono fun _ e=>e.1.symm)
    · apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_const_nhds.congr' ((he i).mono fun _ e=>e.2.symm)
  have hm : (a,b)∈inversePairs := inversePairs_closed.mem_of_tendsto hPair
    (Eventually.of_forall (fun n=>pairCode_range ▸ mem_range_self (p n)))
  obtain ⟨q,hq⟩ := pairCode_range.symm ▸ hm
  refine ⟨q,pairCode_closedEmbedding.isEmbedding.isInducing.tendsto_nhds_iff.mpr ?_⟩
  rwa [hq]

end
end InvariantsUniversality.PolishPermutation

#print axioms InvariantsUniversality.PolishPermutation.exact_two_prefix_chain_converges
