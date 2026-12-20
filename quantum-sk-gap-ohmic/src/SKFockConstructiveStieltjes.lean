module

public import SKFockTransition
public import SKFockSchurAlgebra
public import SKFockShortedMeasure

@[expose] public section

namespace SKFock

open MeasureTheory Submodule
open scoped BigOperators ENNReal

variable {L I : Type*} [Fintype L] [DecidableEq L]

/-- Sole analytic input is the actual force row, including the physical delta.
A fixed compact compression produces one finite positive representing measure
for every positive argument. No general Herglotz theorem is postulated. -/
theorem original_axis_data_stieltjes [Countable I] (w : I → ℝ) (a : Option L → I → ℝ)
    (Ω c : L → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    (hfin : ∀ T, {i | w i ≤ T}.Finite)
    (hm : ∀ r, Summable (fun i => w i * |a r i * a r i|))
    (hrow : ∀ (x : ℝ), 0 < x → ∀ j r,
      ((Ω j)^2+x) * axisCross w (a (some j)) (a r) x =
        c j * axisCross w (a none) (a r) x + (if r = some j then 1 else 0)) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ t ∂σ, 0 < t) ∧
      ∀ x : ℝ, 0 < x →
        properResponse (fun j => (Ω j)^2+x) c (fun r s => axisCross w (a r) (a s) x) =
          ∫ t, t^2/(t^2+x) ∂σ := by
  classical
  let E := SKDiag.Seq I
  let A : E →L[ℝ] E := transitionSqrt w d hd hw
  have hAn : ‖A‖ < 1 := transitionSqrt_norm_lt w d hd hw
  have hAc : IsCompactOperator A := transitionSqrt_compact w d hd hw hfin
  have hAs : A.toLinearMap.IsSymmetric := SKDiag.diagonal_symm _ _ _ _
  have hw0 (i : I) := hd.le.trans (hw i)
  let q (r : Option L) : E := transitionVector w (a r) hw0 (hm r)
  let P := span ℝ (Set.range fun j : L => A (q (some j)))
  let inst : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let T := shorted A P
  have hTc : IsCompactOperator T := shorted_compact A hAc P
  have hTs : T.toLinearMap.IsSymmetric := shorted_symmetric A hAs P
  have hTpos (y : E) : 0 ≤ inner ℝ (T y) y :=
    (shorted_quadratic A hAs P y).symm ▸ sq_nonneg _
  have hTn : ‖T‖ < 1 := by
    change ‖A.comp (Pᗮ.starProjection.comp A)‖ < 1
    calc
      _ ≤ ‖A‖ * (‖Pᗮ.starProjection‖ * ‖A‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖A‖ * (1 * ‖A‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Pᗮ.starProjection_norm_le (norm_nonneg _))
          (norm_nonneg _)
      _ < 1 := by nlinarith [norm_nonneg A]
  obtain ⟨σ, hσ, hσp, hrep⟩ := compact_short_stieltjes T hTc hTs hTpos hTn transition_hilbert_basis_countable (q none)
  refine ⟨σ, hσ, hσp, ?_⟩
  intro x hx
  let M : Option L → Option L → ℝ := fun r s => axisCross w (a r) (a s) x
  let f : L → ℝ := fun j => (Ω j)^2+x
  let η := -(properResponse f c M)
  let R : E →L[ℝ] E := positiveAxisResolvent w x hx
  let t := η • (∑ j, c j • q (some j))
  let y := R (q none + t)
  have him (r s : Option L) : inner ℝ (q r) (R (q s)) = M r s :=
    transition_axis_pairing w (a r) (a s) hw0 (hm r) (hm s) x hx
  have hMs (r s : Option L) : M r s = M s r := axisCross_swap w (a r) (a s) x
  have hA₀ (j : L) : f j ≠ 0 := by dsimp [f]; positivity
  have hD : bathDenominator f c M ≠ 0 := by
    have hS : 0 ≤ coupledSpin M := axisCross_self_nonneg w (a none) hw0 x hx
    have hB : 0 ≤ bathLoading f c :=
      Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (by dsimp [f]; positivity)
    exact (show 0 < bathDenominator f c M by
      rw [bathDenominator]; exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hS hB)).ne'
  have hYr (r : Option L) : inner ℝ (q r) y =
      M r none + η * (∑ j, c j * M r (some j)) := by
    dsimp only [y, t]
    simp only [map_add, map_smul, map_sum, inner_add_right, inner_smul_right, inner_sum, him]
  have hrow' : ∀ j r, f j * M (some j) r =
      c j * M none r + (if r = some j then 1 else 0) := hrow x hx
  have hYb (j : L) : inner ℝ (q (some j)) y = 0 := by
    rw [hYr]
    exact axis_schur_row_cancel f c M hA₀ hMs hrow' hD j
  have hYs : inner ℝ (q none) y = properResponse f c M := by
    rw [hYr]
    exact axis_schur_spin_output f c M hA₀ hMs (fun j => by simpa using hrow' j none) hD
  have ht : A t ∈ P := by
    dsimp only [t, P]
    rw [map_smul, map_sum]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩))
  have hy : A (A (q none + t + (1-x) • y)) = y :=
    transition_shift w d hd hw x hx (q none + t)
  have hP : A (q none + t + (1-x) • y) ∈ Pᗮ :=
    span_constraint A hAs (fun j => q (some j)) _ (fun j => by rw [hy]; exact hYb j)
  have hshift := shorted_shift_identity A P (q none) t y x ht hy hP
  exact hYs.symm.trans (hrep x hx.le y hshift)

end SKFock

#print axioms SKFock.original_axis_data_stieltjes
