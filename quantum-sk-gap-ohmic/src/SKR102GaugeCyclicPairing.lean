module

public import SKR102GaugeInvariantPrefixes
public import SKOriginalMarkedSpinPath

@[expose] public section


noncomputable section
open scoped InnerProductSpace ENNReal
open Filter Set Topology
namespace SK.PhysicalRenewal.Mehl

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem left_hs_finite (c : HilbertBasis I ℝ E) (A S : E→L[ℝ] E)
    (h : hsMass c S≠⊤) : hsMass c (A ∘L S)≠⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (hsMass_comp_left c A S)

private theorem right_hs_finite (c : HilbertBasis I ℝ E) (S B : E→L[ℝ] E)
    (h : hsMass c S≠⊤) : hsMass c (S ∘L B)≠⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (hsMass_comp_right c S B)

/-- The exact ordered two-tag trace is the Hilbert–Schmidt pairing
of the two heat operators conjugated by the same half-gauge. G∘G
is the initial mark and R∘R is the mark after the first slab. -/
theorem r102_gauge_cyclic_pairing (c : HilbertBasis I ℝ E)
    (U V G R : E→L[ℝ] E) (hU : hsMass c U≠⊤) (hV : hsMass c V≠⊤)
    (sU : U.IsSymmetric) (sG : G.IsSymmetric) (sR : R.IsSymmetric) :
    (∑' i,⟪(G ∘L U ∘L R) (c i),(G ∘L V ∘L R) (c i)⟫_ℝ) =
      ∑' i,⟪c i,V (R (R (U (G (G (c i))))))⟫_ℝ := by
  let A := R ∘L (U ∘L (G ∘L G))
  let B := V ∘L R
  have hA : hsMass c A≠⊤ := by
    unfold A
    exact left_hs_finite _ _ _ (right_hs_finite _ _ _ hU)
  have hB : hsMass c B≠⊤ := right_hs_finite _ _ _ hV
  have h := actual_cross_frame_trace_cyclic c c A B hA hB
  have e :
      (∑' i,⟪(G ∘L U ∘L R) (c i),(G ∘L V ∘L R) (c i)⟫_ℝ) =
        ∑' i,⟪c i,A (B (c i))⟫_ℝ := by
    apply tsum_congr
    intro i
    change ⟪G (U (R (c i))),G (V (R (c i)))⟫_ℝ =
      ⟪c i,R (U (G (G (V (R (c i))))))⟫_ℝ
    exact (sG _ _).trans ((sU _ _).trans (sR _ _))
  exact e.trans h

omit [CompleteSpace E] in
/-- The exact dyadic prefix trace inequalities give the actual full
heat pairing bound, by the already proved absolute convergence. -/
theorem r102_gauge_pairing_le_of_dyadic_prefixes (c : HilbertBasis ℕ ℝ E)
    (A B : E→L[ℝ] E) (hA : hsMass c A≠⊤) (hB : hsMass c B≠⊤)
    (Z : ℝ) (hf : ∀ k : ℕ, (∑ i ∈ Finset.range (2^k),⟪A (c i),B (c i)⟫_ℝ)≤Z) :
    (∑' i,⟪A (c i),B (c i)⟫_ℝ)≤Z := by
  have h := (r102_gauge_pairing_summable c A B hA hB).hasSum.tendsto_sum_nat
  have h₂ := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  exact le_of_tendsto ((h.comp h₂).congr (fun _=>rfl)) (Eventually.of_forall hf)

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_cyclic_pairing
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_pairing_le_of_dyadic_prefixes
