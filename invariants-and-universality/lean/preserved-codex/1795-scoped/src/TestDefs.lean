import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Bases
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.SetTheory.Cardinal.Basic

/-! Identity tests for §17.9, "One guest omitted by the whole list". -/
namespace IU179

universe u
open TopologicalSpace
open scoped Cardinal Topology

/-- A topological basis of cardinality at most κ. -/
def WeightAtMost (H : Type u) [TopologicalSpace H] (κ : Cardinal.{u}) : Prop :=
  ∃ B : Set (Set H), IsTopologicalBasis B ∧ #B ≤ κ

/-- Identity neighborhoods invariant under every conjugation form a local basis. -/
def HasInvBase (H : Type u) [Group H] [TopologicalSpace H] : Prop :=
  ∀ U ∈ 𝓝 (1 : H), ∃ V ∈ 𝓝 (1 : H), V ⊆ U ∧
    ∀ g x : H, x ∈ V → g * x * g⁻¹ ∈ V

/-- A small family of identity neighborhoods pulled back along continuous
homomorphisms to small topological groups. -/
structure Tests (H : Type u) [Group H] [TopologicalSpace H] (κ : Cardinal.{u}) where
  keys : Type u
  targets : keys → Type u
  groups : ∀ i, Group (targets i)
  keyCard : #keys ≤ κ
  targetCard : ∀ i, #(targets i) ≤ κ
  homs : ∀ i, letI := groups i; H →* targets i
  sets : ∀ i, Set (targets i)
  base : ∀ U ∈ 𝓝 (1 : H), ∃ j, letI := groups j
    homs j ⁻¹' sets j ∈ 𝓝 (1 : H) ∧ homs j ⁻¹' sets j ⊆ U
  topologies : ∀ i, TopologicalSpace (targets i)
  topGroups : ∀ i, letI := groups i; letI := topologies i; IsTopologicalGroup (targets i)
  continuous : ∀ i, letI := groups i; letI := topologies i; Continuous (homs i)
  neighborhoods : ∀ i, letI := groups i; letI := topologies i; sets i ∈ 𝓝 1

end IU179
