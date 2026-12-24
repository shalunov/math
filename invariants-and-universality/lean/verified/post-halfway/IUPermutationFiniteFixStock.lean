import SameGraphEnvelope
import IUPermutationTwoPrefixChainStock

namespace InvariantsUniversality.PolishPermutation
open Set Filter Function Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

def fixFinite (F : Finset ℕ) : OpenSubgroup (Equiv.Perm ℕ) where
  toSubgroup := {
    carrier := {g | ∀ i∈F,g i=i}
    one_mem' := fun _ _=>rfl
    mul_mem' := fun {g h} hg hh i hi=>by change g (h i)=i; rw [hh i hi,hg i hi]
    inv_mem' := fun {g} hg i hi=>by
      change g.symm i=i
      exact (congrArg g.symm (hg i hi)).symm.trans (g.symm_apply_apply i)
  }
  isOpen' := by
    rw [show {g : Equiv.Perm ℕ | ∀ i∈F,g i=i}=
      ⋂ i : F,(fun g : Equiv.Perm ℕ=>g i.val) ⁻¹' {i.val} by ext g; simp only [mem_ofPred_eq,mem_iInter,Subtype.forall,
        mem_preimage,mem_singleton_iff]]
    exact isOpen_iInter_of_finite (fun i=>(isOpen_discrete _).preimage (continuous_perm_apply i.val))

theorem fixFinite_preserves_corrected_prefix {n : ℕ} (p : Equiv.Perm ℕ)
    (h : fixFinite ((Finset.range n) ∪ (Finset.range n).image p)) :
    TwoPrefixEq n (h.val*p) p := by
  apply left_correction_keeps_two_prefix
  intro k hk
  have e : k∈Finset.range n := Finset.mem_range.mpr hk
  have hfix : ∀ j∈((Finset.range n) ∪ (Finset.range n).image p),h.val j=j := h.property
  exact ⟨hfix k (Finset.mem_union.mpr (.inl e)),
    hfix (p k) (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨k,e,rfl⟩)))⟩

end
end InvariantsUniversality.PolishPermutation

#print axioms InvariantsUniversality.PolishPermutation.fixFinite_preserves_corrected_prefix
