import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Polish

/-! The actual category pieces in the orbit argument of Theorem 9.1.1. -/

namespace InvariantsUniversality.OrbitCompact

open Set Filter TopologicalSpace
open scoped Topology

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
  {Z : Type v} [MulAction G Z] {Y : Type w}

/-- Comeager membership relative to an open set. The exceptions in U are meagre in G. -/
def piece (D : Set (Z × Y)) (U : Set G) (z : Z) : Set Y :=
  {y | ∀ᶠ g in residual G, g ∈ U → (g • z, y) ∈ D}

/-- Translate the set U. The family can be enumerated in different orders at two orbit points. -/
theorem piece_translate [IsTopologicalGroup G] (D : Set (Z × Y)) (U : Set G) (z : Z)
    (h : G) : piece D U (h • z) = piece D ((fun g => g * h) '' U) z := by
  ext y
  let e := Homeomorph.mulRight h
  change (∀ᶠ g in residual G, g ∈ U → (g • (h • z), y) ∈ D) ↔
    (∀ᶠ g in residual G, g ∈ e '' U → (g • z, y) ∈ D)
  conv_rhs => rw [← e.residual_map_eq, eventually_map]
  apply eventually_congr
  exact Eventually.of_forall fun g => by
    rw [e.injective.mem_set_image, ← mul_smul]
    rfl

section Compactness
variable [TopologicalSpace Y] [PolishSpace Y] {D : Set (Z × Y)}

/-- A single residual condition controls the closure of the whole section.
The dense set may be empty. There is no choice of a point of Y here. -/
theorem eventually_contains_closure (cD : ∀ x, IsCompact (Prod.mk x ⁻¹' D))
    (U : Set G) (z : Z) :
    ∀ᶠ g in residual G, g ∈ U → closure (piece D U z) ⊆ Prod.mk (g • z) ⁻¹' D := by
  obtain ⟨L, hL, hsub, hdense⟩ := exists_countable_dense_subset (piece D U z)
  let : Countable L := hL.to_subtype
  have h (y : L) : ∀ᶠ g in residual G, g ∈ U → (g • z, y.val) ∈ D := hsub y.property
  filter_upwards [eventually_countable_forall.mpr h] with g hg hU
  have hs : L ⊆ Prod.mk (g • z) ⁻¹' D := fun y hy => hg ⟨y, hy⟩ hU
  exact closure_minimal (hdense.trans (closure_minimal hs (cD _).isClosed)) (cD _).isClosed

theorem piece_closed (cD : ∀ x, IsCompact (Prod.mk x ⁻¹' D)) (U : Set G) (z : Z) :
    IsClosed (piece D U z) := by
  apply isClosed_of_closure_subset
  intro y hy
  filter_upwards [eventually_contains_closure cD U z] with g hg hU
  exact hg hU hy

theorem piece_common_witness [BaireSpace G] (cD : ∀ x, IsCompact (Prod.mk x ⁻¹' D))
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) (z : Z) :
    ∃ g ∈ U, piece D U z ⊆ Prod.mk (g • z) ⁻¹' D := by
  obtain ⟨g, hg, gu⟩ :=
    (dense_of_mem_residual (eventually_contains_closure cD U z)).exists_mem_open hU hne
  exact ⟨g, gu, subset_closure.trans (hg gu)⟩

theorem piece_compact [BaireSpace G] (cD : ∀ x, IsCompact (Prod.mk x ⁻¹' D))
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) (z : Z) :
    IsCompact (piece D U z) := by
  obtain ⟨g, _, hs⟩ := piece_common_witness cD hU hne z
  exact (cD (g • z)).of_isClosed_subset (piece_closed cD U z) hs

/-- The sections used to test a hit are sigma compact even in a non-locally compact target. -/
theorem compact_inter_open_sigmaCompact {K V : Set Y} (cK : IsCompact K) (oV : IsOpen V) :
    IsSigmaCompact (K ∩ V) := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  obtain ⟨F, hF, _, hcov, _⟩ := oV.exists_iUnion_isClosed
  refine ⟨fun n => K ∩ F n, fun n => cK.inter_right (hF n), ?_⟩
  rw [← inter_iUnion, hcov]

end Compactness
end InvariantsUniversality.OrbitCompact
