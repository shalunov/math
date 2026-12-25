import IUHaydonIndex
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! The topology at the terminal stage. A point with a singleton fiber
at a countable stage inherits a countable neighborhood basis from that
stage. Taking all these pullbacks at once gives the weight bound. -/

open Set TopologicalSpace Cardinal
open scoped Topology

namespace Haydon

theorem terminal_topology {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (Y : Index → Type) [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, SecondCountableTopology (Y i)] (q : ∀ i, C(X, Y i))
    (hs : ∀ x : X, ∃ i, ∀ y : X, q i x = q i y → x = y) :
    FirstCountableTopology X ∧ ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ 𝔠 := by
  -- A continuous projection from the compactum to a Hausdorff space
  -- is closed, so its pullback filter is the neighborhood of its fiber.
  have at_point (x : X) : ∃ i, 𝓝 x = Filter.comap (q i) (𝓝 (q i x)) := by
    obtain ⟨i, hi⟩ := hs x
    have fiber : q i ⁻¹' {q i x} = {x} := by
      ext y
      change q i y = q i x ↔ y = x
      exact ⟨fun h => (hi y h.symm).symm, congrArg (q i)⟩
    refine ⟨i, ?_⟩
    rw [(q i).continuous.isClosedMap.comap_nhds_eq (q i).continuous, fiber, nhdsSet_singleton]
  let U : Index → Set (Set X) :=
    fun i => (fun V => q i ⁻¹' V) '' countableBasis (Y i)
  refine ⟨⟨fun x => ?_⟩, ⋃ i, U i, ?_, ?_⟩
  · obtain ⟨i, h⟩ := at_point x
    rw [h]
    infer_instance
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro W hw
      obtain ⟨i, V, hv, rfl⟩ := mem_iUnion.mp hw
      exact (isOpen_of_mem_countableBasis hv).preimage (q i).continuous
    · intro x W hx hw
      obtain ⟨i, h⟩ := at_point x
      have hW := hw.mem_nhds hx
      rw [h] at hW
      obtain ⟨V, hv, sub⟩ := Filter.mem_comap.mp hW
      obtain ⟨T, ht, hxt, htv⟩ := (isBasis_countableBasis (Y i)).mem_nhds_iff.mp hv
      exact ⟨q i ⁻¹' T, mem_iUnion.mpr ⟨i, T, ht, rfl⟩, hxt, (preimage_mono htv).trans sub⟩
  · have hn : (⨆ i, #(U i)) ≤ ℵ₀ := by
      apply ciSup_le'
      intro i
      exact mk_le_aleph0_iff.mpr ((countable_countableBasis (Y i)).image _).to_subtype
    calc
      #(⋃ i, U i) ≤ #Index * ⨆ i, #(U i) := mk_iUnion_le U
      _ ≤ 𝔠 * ℵ₀ := mul_le_mul' (mk_index.le.trans aleph_one_le_continuum) hn
      _ = 𝔠 := continuum_mul_aleph0

#print axioms terminal_topology

end Haydon
