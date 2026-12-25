import IU1853StrongFiniteFront
import IU1853StrongFusion

open Set Function TopologicalSpace MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- A product-open condition is fixed by agreement up to a bound
on the ranks of the coordinates in one basic neighbourhood. -/
theorem open_product_rank_bound {X Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {O : Set (X → Y)} (ho : IsOpen O) {z : X → Y} (hz : z ∈ O) (rank : X → ℕ) :
    ∃ n, ∀ w : X → Y, (∀ x, rank x < n → w x = z x) → w ∈ O := by
  obtain ⟨_,⟨A,F,_,rfl⟩,hzF,hFO⟩ :=
    (isTopologicalBasis_pi (fun _ : X => isTopologicalBasis_singletons Y)).mem_nhds_iff.1
      (ho.mem_nhds hz)
  refine ⟨F.sup (fun x => rank x + 1),fun w hw => hFO ?_⟩
  intro x hx
  have hx' : rank x < F.sup (fun x => rank x + 1) :=
    Finset.le_sup (f := fun x => rank x + 1) hx
  rw [hw x hx']
  exact hzF x hx

/-- Every open condition on the selected nodes is settled by a finite
initial sequence of levels, even when the branch heights skip levels. -/
theorem open_strongTreeBits {O : Set (BinNode → Bool)} (ho : IsOpen O)
    (T : Tree) (hT : strongTreeBits T.val ∈ O) :
    ∃ n, ∀ S : Tree, Agree n S T → strongTreeBits S.val ∈ O := by
  obtain ⟨n,hn⟩ := open_product_rank_bound ho hT List.length
  exact ⟨n,fun S h => hn (strongTreeBits S.val) h.bits_eq⟩

section ApproximationTopology

local instance levelSetTopology : TopologicalSpace (Set BinNode) := ⊥
local instance levelSetDiscrete : DiscreteTopology (Set BinNode) := ⟨rfl⟩

/-- The approximation topology is induced by the sequence of initial
trees, with each coordinate in the discrete space of node sets. -/
def approximationTopology : TopologicalSpace Tree :=
  TopologicalSpace.induced (fun T : Tree => fun n => approx n T) inferInstance

attribute [local instance] approximationTopology

theorem isOpen_agree (n : ℕ) (T : Tree) : IsOpen {S : Tree | Agree n S T} := by
  refine isOpen_induced_iff.2 ⟨(fun a : ℕ → Set BinNode => a n) ⁻¹' {approx n T},
    (isOpen_discrete _).preimage (continuous_apply n),?_⟩
  ext S
  exact approx_eq_iff

theorem isOpen_approximation_iff {U : Set Tree} :
    IsOpen U ↔ ∀ T ∈ U, ∃ n, ∀ S : Tree, Agree n S T → S ∈ U := by
  constructor
  · intro hU
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.1 hU
    intro T hT
    obtain ⟨n,hn⟩ := open_product_rank_bound hV
      (show (fun i => approx i T) ∈ V from hT) id
    refine ⟨n,fun S h => hn (fun i => approx i S) ?_⟩
    intro i hi
    exact (h.mono (Nat.le_of_lt hi)).approx_eq
  · intro h
    apply isOpen_iff_forall_mem_open.2
    intro T hT
    obtain ⟨n,hn⟩ := h T hT
    exact ⟨{S | Agree n S T},fun S hS => hn S hS,isOpen_agree n T,fun _ _ => rfl⟩

theorem continuous_strongTreeBits :
    Continuous (fun T : Tree => strongTreeBits T.val) := by
  rw [continuous_def]
  intro O ho
  exact isOpen_approximation_iff.2 fun T hT => open_strongTreeBits ho T hT

/-- A Borel condition on the ambient tree bits is Borel for the
initial-approximation topology on infinite strong trees. -/
theorem measurable_strongTreeBits :
    @Measurable Tree (BinNode → Bool) (borel Tree) _ (fun T => strongTreeBits T.val) := by
  let _ : MeasurableSpace Tree := borel Tree
  let _ : BorelSpace Tree := ⟨rfl⟩
  exact continuous_strongTreeBits.measurable

end ApproximationTopology

#print axioms open_strongTreeBits
#print axioms isOpen_approximation_iff
#print axioms continuous_strongTreeBits
#print axioms measurable_strongTreeBits

end InvariantsUniversality.Return.CountableSeparation.Milliken
