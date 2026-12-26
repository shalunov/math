import Base
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Compactness.Compact

namespace RMatching
open Set Equiv
variable {J : Type*} {H : Subgroup (Perm J)}

structure Stages (H : Subgroup (Perm J)) where
  seq : FiniteExhaustion (univ : Set J)
  stable : ∀ n, ∀ h : H, ∀ j ∈ seq n, h.val j ∈ seq n

def aligns (H : Subgroup (Perm J)) (S : Set J) (P : J → J → Prop) : Set H :=
  {h | ∀ j ∈ S, P j (h.val j)}

variable [TopologicalSpace J]
local instance pointwise : TopologicalSpace (Perm J) :=
  TopologicalSpace.induced (fun h : Perm J => (h : J → J)) inferInstance

def CompactTarget (H : Subgroup (Perm J)) := IsCompact (H : Set (Perm J))

theorem eval_cont (j : J) : Continuous (fun h : Perm J => h j) :=
  (continuous_apply j).comp continuous_induced_dom

variable [DiscreteTopology J]

theorem orbit_finite (c : CompactTarget H) (j : J) :
    (range fun h : H => h.val j).Finite := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp c
  exact (isCompact_range ((eval_cont j).comp continuous_subtype_val)).finite_of_discrete

noncomputable def stages [Countable J] (c : CompactTarget H) : Stages H := by
  let E := (countable_univ (α := J)).finiteExhaustion
  let O := fun i : J => range fun h : H => h.val i
  refine ⟨⟨fun n => ⋃ i ∈ E n, O i, fun n => (E.finite n).biUnion
    (fun i _ => orbit_finite c i), fun n => biUnion_subset_biUnion_left (E.subset_succ n),
    eq_univ_of_forall fun j => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (show j ∈ ⋃ n, E n by rw [E.iUnion_eq]; trivial)
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨j, hn, 1, rfl⟩⟩
  · intro n h j hj
    obtain ⟨i, hi, k, rfl⟩ := mem_iUnion₂.mp hj
    exact mem_iUnion₂.mpr ⟨i, hi, h * k, rfl⟩

theorem fix_compact (c : CompactTarget H) (K : Set J) : CompactTarget (fixAt H K) := by
  change IsCompact ((H : Set (Perm J)) ∩ {h : Perm J | ∀ j : K, h j = j.val})
  apply IsCompact.inter_right c
  rw [ofPred_forall]
  exact isClosed_iInter fun j => (isClosed_discrete {j.val}).preimage (eval_cont j.val)

theorem aligns_closed (H : Subgroup (Perm J)) (S : Set J) (P : J → J → Prop) :
    IsClosed (aligns H S P) := by
  simp only [aligns, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_discrete {k | P j k}).preimage ((eval_cont j).comp continuous_subtype_val)

theorem align_all (c : CompactTarget H) (s : Stages H) {P : J → J → Prop}
    (atStage : ∀ n, ∃ h : H, ∀ j ∈ s.seq n, P j (h.val j)) :
    ∃ h : H, ∀ j, P j (h.val j) := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp c
  let A := fun n => aligns H (s.seq n) P
  have closed (n) : IsClosed (A n) := aligns_closed _ _ _
  have nested (n) : A (n+1) ⊆ A n :=
    fun _ ha j hj => ha j (s.seq.subset_succ n hj)
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A nested atStage (closed 0).isCompact closed
  refine ⟨h, fun j => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show j ∈ ⋃ n, s.seq n by rw [s.seq.iUnion_eq]; trivial)
  exact mem_iInter.mp hh n j hn

end RMatching
