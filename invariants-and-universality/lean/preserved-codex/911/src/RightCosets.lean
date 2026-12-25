import IUTSINormalBasisStock
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! The right cosets used in the first proof of invariant compact decomposition. -/

namespace InvariantsUniversality.OrbitCompact

open Set Topology TopologicalSpace

/-- Inversion takes the right coset `H a` to the left coset of `a⁻¹`.
Only the countability lemma from the quotient construction is needed. -/
theorem countable_right_cosets {G : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [IsTopologicalGroup G] (H : OpenSubgroup G) :
    (range (fun a : G => (fun x => x * a) '' (H : Set G))).Countable := by
  let : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let : Countable (G ⧸ H.toSubgroup) :=
    NonarchimedeanTSI.countable_open_cosets H.toSubgroup H.isOpen
  let F (q : G ⧸ H.toSubgroup) : Set G := {x | QuotientGroup.mk x⁻¹ = q}
  apply (countable_range F).mono
  rintro _ ⟨a, rfl⟩
  refine ⟨QuotientGroup.mk a⁻¹, ?_⟩
  ext x
  change (QuotientGroup.mk x⁻¹ : G ⧸ H.toSubgroup) = QuotientGroup.mk a⁻¹ ↔ _
  rw [QuotientGroup.eq, inv_inv]
  exact (mem_rightCoset_iff (s := (H : Set G)) a).symm

/-- Take all right cosets of a sequence of open subgroups forming an
identity basis. Right multiplication acts on this one countable basis. -/
theorem exists_right_basis (G : Type*) [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] :
    ∃ B : Set (Set G), B.Countable ∧ ∅ ∉ B ∧ IsTopologicalBasis B ∧
      (∀ U ∈ B, ∀ h : G, (fun g => g * h) '' U ∈ B) ∧
      (∀ U ∈ B, ∃ H : OpenSubgroup G, ∃ a : G, U = (fun x => x * a) '' (H : Set G)) := by
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose H hH using fun n => NonarchimedeanGroup.is_nonarchimedean _ (hV.mem n)
  let C (n : ℕ) (a : G) := (fun x => x * a) '' (H n : Set G)
  let B := ⋃ n, range (C n)
  have center (n : ℕ) (a : G) : a ∈ C n a := ⟨1, (H n).one_mem, one_mul a⟩
  refine ⟨B, countable_iUnion (fun n => countable_right_cosets (H n)), ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨n, a, ha⟩ := mem_iUnion.mp h
    exact (show (C n a).Nonempty from ⟨a, center n a⟩).ne_empty ha
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U hU
      obtain ⟨n, a, rfl⟩ := mem_iUnion.mp hU
      exact isOpenMap_mul_right a _ (H n).isOpen
    · intro a U ha hU
      have h : (fun x => x * a) ⁻¹' U ∈ 𝓝 (1 : G) :=
        (hU.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa using ha)
      obtain ⟨n, hn⟩ := hV.mem_iff.mp h
      exact ⟨C n a, mem_iUnion.mpr ⟨n, a, rfl⟩, center n a,
        image_subset_iff.mpr ((hH n).trans hn)⟩
  · intro U hU h
    obtain ⟨n, a, rfl⟩ := mem_iUnion.mp hU
    refine mem_iUnion.mpr ⟨n, a * h, ?_⟩
    simp only [C, image_image, mul_assoc]
  · intro U hU
    obtain ⟨n, a, rfl⟩ := mem_iUnion.mp hU
    exact ⟨H n, a, rfl⟩

end InvariantsUniversality.OrbitCompact
