import ClarksonBanachHost
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The endpoint p = 2 of §17.9.6

The Clarkson inequality implies the parallelogram law by testing the two
diagonals. For each infinite κ the host is the real Hilbert space ℓ²(κ).
-/

namespace FixedCardinal

open Cardinal ClarksonHost
open scoped lp

universe u

/-- The usual upper half of the parallelogram law is equivalent to the
printed midpoint inequality at exponent two. -/
private theorem clarkson_two_iff (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    RealClarkson 2 G ↔ ∀ x y : G,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ ≤ 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  unfold RealClarkson
  refine forall_congr' fun x => forall_congr' fun y => ?_
  have hh : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
  simp only [Real.rpow_two, norm_smul, hh, sq]
  constructor <;> intro h <;> linarith only [h]

/-- The reverse inequality follows by applying the upper one to x+y and x-y. -/
theorem parallelogram_of_clarkson {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : RealClarkson 2 G) (x y : G) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  have hu := (clarkson_two_iff G).mp h
  refine le_antisymm (hu x y) ?_
  have hv := hu (x + y) (x - y)
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ x, ← two_smul ℝ y,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hv
  linarith only [hv]

/-- Points of a dense set chosen at distance less than 1/2 distinguish
orthonormal vectors. This also covers the empty basis of the zero space. -/
private theorem basis_le_dense {ι G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (b : HilbertBasis ι ℝ G) {S : Set G} (hS : Dense S) : #ι ≤ #↥S := by
  have h (i : ι) : ∃ s : S, dist (b i) s.val < 1 / 2 := by
    obtain ⟨s, hs, ht⟩ := hS.exists_dist_lt (b i) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨⟨s, hs⟩, ht⟩
  choose f hf using h
  refine mk_le_of_injective (f := f) ?_
  intro i j hij
  by_contra hne
  have ht : dist (b i) (b j) < 1 := by
    have hi := hf i
    rw [hij] at hi
    linarith only [hi, hf j, dist_triangle_right (b i) (b j) (f j).val]
  rw [dist_eq_norm] at ht
  have eq := norm_sub_sq_real (b i) (b j)
  rw [b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.inner_eq_zero hne, sq] at eq
  linarith only [eq, mul_self_lt_mul_self (norm_nonneg _) ht]

/-- The rational span is dense. Every real multiple of a basis vector is
in its closure and the Hilbert expansion converges in norm. -/
private theorem basis_density {ι H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (hι : ℵ₀ ≤ #ι) :
    ∃ S : Set H, Dense S ∧ #↥S ≤ #ι := by
  let _ := NormedSpace.restrictScalars ℚ ℝ H
  let D := Submodule.span ℚ (Set.range b)
  refine ⟨D, ?_, ?_⟩
  · have hm (i : ι) (r : ℝ) : r • b i ∈ D.topologicalClosure := by
      refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
        (D.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)) ?_
      intro q
      rw [Rat.cast_smul_eq_qsmul]
      exact D.le_topologicalClosure (D.smul_mem q (Submodule.subset_span ⟨i, rfl⟩))
    intro x
    refine D.isClosed_topologicalClosure.mem_of_tendsto (b.hasSum_repr x)
      (Filter.Eventually.of_forall fun t => ?_)
    exact D.topologicalClosure.sum_mem fun i _ => hm i _
  · have : Infinite ι := aleph0_le_mk_iff.mp hι
    change #(Submodule.span ℚ (Set.range b)) ≤ #ι
    rw [← Finsupp.range_linearCombination]
    refine (mk_le_of_surjective (LinearMap.surjective_rangeRestrict _)).trans ?_
    rw [mk_finsupp_lift_of_infinite]
    exact max_le (by simp) ((lift_le_aleph0.mpr mk_le_aleph0).trans hι)

/-- A single complete real host, chosen before any guest, at each infinite
density bound. No cardinal exponent assumption is used. -/
theorem hilbert_host {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, Dense S ∧ #↥S ≤ κ) ∧ RealClarkson 2 H ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
        (∃ S : Set G, Dense S ∧ #↥S ≤ κ) → RealClarkson 2 G → Nonempty (G →ₗᵢ[ℝ] H) := by
  let H := ℓ²(κ.out, ℝ)
  let b : HilbertBasis κ.out ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  refine ⟨H, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · simpa only [mk_out] using basis_density b (by rwa [mk_out])
  · exact (clarkson_two_iff H).mpr fun x y => (parallelogram_law_with_norm_mul ℝ x y).le
  intro G _ _ _ hd h
  let _ := InnerProductSpace.ofNorm ℝ (parallelogram_of_clarkson h)
  obtain ⟨S, hs, hc⟩ := hd
  obtain ⟨J, a, _⟩ := exists_hilbertBasis ℝ G
  have hJ : #↥J ≤ #κ.out := (basis_le_dense a hs).trans (hc.trans_eq (mk_out κ).symm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hJ
  have horth := b.orthonormal.comp e e.injective
  exact ⟨horth.orthogonalFamily.linearIsometry.comp a.repr.toLinearIsometry⟩

end FixedCardinal
