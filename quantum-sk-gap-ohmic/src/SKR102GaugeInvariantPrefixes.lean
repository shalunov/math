module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import SKTraceSplitHS

@[expose] public section


noncomputable section
open scoped InnerProductSpace ENNReal
open Set Submodule Filter InnerProductSpace
namespace SK.PhysicalRenewal.Mehl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gram–Schmidt on the image of the actual complete energy basis by
the bounded invertible spin gauge. Every prefix is the EXACT same
invariant space, not an approximation to its generators. -/
theorem r102_gauge_adapted_prefix_basis {I : Type} (b : HilbertBasis I ℝ E)
    (enc : ℕ ≃ I) (G R : E →L[ℝ] E)
    (hRG : Function.LeftInverse R G) (hGR : Function.RightInverse R G) :
    ∃ c : HilbertBasis ℕ ℝ E,
      ∀ m : ℕ, span ℝ ((c : ℕ→E) '' Iio m) =
        span ℝ ((fun j=>G (b (enc j))) '' Iio m) := by
  let f (j : ℕ) := G (b (enc j))
  have hi : LinearIndependent ℝ f := (b.orthonormal.linearIndependent.comp enc
    enc.injective).map' G.toLinearMap (LinearMap.ker_eq_bot.mpr hRG.injective)
  have hd : ⊤ ≤ (span ℝ (range f)).topologicalClosure := by
    intro x _
    have he : HasSum (fun j=>b.repr (R x) (enc j) • b (enc j)) (R x) :=
      enc.hasSum_iff.mpr (b.hasSum_repr (R x))
    have h := G.hasSum he
    simp only [hGR x] at h
    apply mem_closure_of_tendsto h
    exact Eventually.of_forall (fun s=>by
      change ∑ j ∈ s, G (b.repr (R x) (enc j) • b (enc j)) ∈ span ℝ (range f)
      simp only [map_smul]
      exact sum_mem (fun j _=>smul_mem _ _ (subset_span ⟨j,rfl⟩)))
  have ho := gramSchmidtNormed_orthonormal hi
  have hp : ⊤ ≤ (span ℝ (range (gramSchmidtNormed ℝ f))).topologicalClosure := by
    rw [span_gramSchmidtNormed_range,span_gramSchmidt]
    exact hd
  refine ⟨HilbertBasis.mk ho hp,?_⟩
  intro m
  rw [HilbertBasis.coe_mk,span_gramSchmidtNormed,span_gramSchmidt_Iio]

omit [CompleteSpace E] in
/-- If the gauge-transformed modes are eigenvectors, all prefix spaces
are invariant under the genuine coupled positive-time heat. -/
theorem r102_gauge_span_invariant (f : ℕ→E) (T : E→L[ℝ] E) (w : ℕ→ℝ)
    (he : ∀ j,T (f j)=w j • f j) (m : ℕ) :
    ∀ z ∈ span ℝ (f '' Iio m), T z ∈ span ℝ (f '' Iio m) := by
  intro z hz
  refine span_induction (fun x hx=>?_) (by simp) (fun x y _ _ hx hy=>?_ )
    (fun a x _ hx=>?_) hz
  · obtain ⟨j,hj,rfl⟩ := hx
    rw [he]
    exact smul_mem _ _ (subset_span ⟨j,hj,rfl⟩)
  · rw [map_add]
    exact add_mem hx hy
  · rw [map_smul]
    exact smul_mem _ _ hx

omit [CompleteSpace E] in
/-- No trace-norm approximation is needed: once both heat operators
leave each prefix invariant, the finite two-pin product trace is the
partial sum of their absolutely summable Hilbert–Schmidt pairing. -/
theorem r102_gauge_pairing_summable (c : HilbertBasis ℕ ℝ E) (A B : E→L[ℝ] E)
    (hA : hsMass c A≠⊤) (hB : hsMass c B≠⊤) :
    Summable (fun i=>⟪A (c i),B (c i)⟫_ℝ) := by
  let f (i : ℕ) := ⟪A (c i),B (c i)⟫_ℝ
  have hb (i : ℕ) : |f i|≤‖A (c i)‖^2+‖B (c i)‖^2 := by
    have h := abs_real_inner_le_norm (A (c i)) (B (c i))
    nlinarith only [h,sq_nonneg (‖A (c i)‖-‖B (c i)‖),norm_nonneg (A (c i)),norm_nonneg (B (c i))]
  have h1 : (∑' i,ENNReal.ofReal |f i|) ≤ hsMass c A+hsMass c B := by
    unfold hsMass
    rw [←ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro i
    exact (ENNReal.ofReal_le_ofReal (hb i)).trans_eq
      (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _))
  have h2 := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) h1
  have H := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top h2)
  exact Summable.of_norm (by simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,
    (ENNReal.toReal_ofReal (abs_nonneg _)),Real.norm_eq_abs] using H)

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_adapted_prefix_basis
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_span_invariant
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_pairing_summable
