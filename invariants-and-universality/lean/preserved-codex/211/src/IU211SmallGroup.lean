import IURowPermutation211
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish

/-! The full group of permutations within parts, with pointwise convergence
of both the permutation and its inverse, for Least-Supports.tex 65–67. -/
open Set Filter InvariantsUniversality.RowPermutation
open scoped Topology
noncomputable section
namespace InvariantsUniversality.RowCore

variable {κ : Type*} {part : ℕ → κ}

def goodPair (part : ℕ → κ) :=
  {z : (ℕ → ℕ) × (ℕ → ℕ) | (∀ i, z.1 (z.2 i) = i) ∧ (∀ i, z.2 (z.1 i) = i) ∧
    (∀ i, part (z.1 i) = part i)}

abbrev G (part : ℕ → κ) := ↥(goodPair part)

def permOf (z : G part) : Perm where
  toFun := z.val.1
  invFun := z.val.2
  left_inv := z.property.2.1
  right_inv := z.property.1

def ofPerm (σ : Perm) (h : ∀ i, part (σ i) = part i) : G part :=
  ⟨(σ, σ.symm), σ.apply_symm_apply, σ.symm_apply_apply, h⟩

instance (part : ℕ → κ) : Nonempty (G part) := ⟨ofPerm (Equiv.refl _) fun _ => rfl⟩

lemma continuous_at_index {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℕ → Y} {g : X → ℕ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x (g x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ((continuous_apply (g x)).comp hf).continuousAt.congr
  have h : Tendsto g (𝓝 x) (pure (g x)) := by
    rw [← nhds_discrete ℕ]
    exact hg.continuousAt
  filter_upwards [tendsto_pure.mp h] with y hy
  exact congrArg (f y) hy.symm

lemma goodPair_closed (part : ℕ → κ) : IsClosed (goodPair part) := by
  unfold goodPair
  rw [ofPred_and, ofPred_and, ofPred_forall, ofPred_forall, ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_eq
    (continuous_at_index continuous_fst ((continuous_apply i).comp continuous_snd))
    continuous_const).inter ((isClosed_iInter fun i => isClosed_eq
    (continuous_at_index continuous_snd ((continuous_apply i).comp continuous_fst))
    continuous_const).inter (isClosed_iInter fun i => ?_))
  have hc : Continuous (fun z : (ℕ → ℕ) × (ℕ → ℕ) => z.1 i) := (continuous_apply i).comp continuous_fst
  exact (isClosed_discrete {j | part j = part i}).preimage hc

instance (part : ℕ → κ) : PolishSpace (G part) := (goodPair_closed part).polishSpace

lemma flip_neighborhood (W : Set (ℕ → ℕ)) (g : ℕ → ℕ) (ho : IsOpen W) (hg : g ∈ W) :
    ∃ F : Window, ∀ h : ℕ → ℕ, (∀ i ∈ F, h i = g i) → h ∈ W := by
  obtain ⟨I,u,hu,hw⟩ := isOpen_pi_iff.mp ho g hg
  exact ⟨I, fun h e => hw fun i hi => (e i hi).symm ▸ (hu i hi).2⟩

lemma perm_neighborhood (W : Set (G part)) (g : G part) (ho : IsOpen W) (hg : g ∈ W) :
    ∃ F : Window, ∀ h : G part, (∀ i ∈ F, permOf h i = permOf g i) → h ∈ W := by
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨s,t,hs,ht,gs,gt,sub⟩ := isOpen_prod_iff.mp hU g.val.1 g.val.2 hg
  obtain ⟨I,hI⟩ := flip_neighborhood s _ hs gs
  obtain ⟨J,hJ⟩ := flip_neighborhood t _ ht gt
  refine ⟨I ∪ J.image g.val.2, fun h e => sub ⟨hI _ (fun i hi => e i
    (Finset.mem_union_left _ hi)), hJ _ ?_⟩⟩
  intro j hj
  apply (permOf h).injective
  rw [e (g.val.2 j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))]
  exact (h.property.1 j).trans (g.property.1 j).symm

end InvariantsUniversality.RowCore
