module

public import SKFockAxisRows
public import SKTransitionDiagonal
public import SKFockShorted

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {I : Type*}

noncomputable def transitionVector (w a : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : Summable (fun i => w i * |a i * a i|)) : SKDiag.Seq I :=
  ⟨fun i => Real.sqrt (2 * w i) * a i, (square_summable_iff _).mp
    ((h.mul_left 2).congr fun i => by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hw i)), abs_of_nonneg (mul_self_nonneg _)]
      ring)⟩

@[simp] theorem transitionVector_at (w a : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : Summable (fun i => w i * |a i * a i|)) (i : I) :
    transitionVector w a hw h i = Real.sqrt (2*w i) * a i := rfl

theorem trans_res_coeff (w : I → ℝ) (x : ℝ) (hx : 0 < x) (i : I) :
    |1 / ((w i)^2 + x)| ≤ 1 / x := by
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hx (by nlinarith [sq_nonneg (w i)])

noncomputable def positiveAxisResolvent (w : I → ℝ) (x : ℝ) (hx : 0 < x) :
    SKDiag.Seq I →L[ℝ] SKDiag.Seq I :=
  SKDiag.diagonal (fun i => 1/((w i)^2+x)) (1/x) (by positivity) (trans_res_coeff w x hx)

@[simp] theorem positiveAxisResolvent_at (w : I → ℝ) (x : ℝ) (hx : 0 < x)
    (u : SKDiag.Seq I) (i : I) :
    positiveAxisResolvent w x hx u i = (1/((w i)^2+x)) * u i := rfl

theorem transition_axis_pairing (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : Summable (fun i => w i * |a i * a i|)) (hb : Summable (fun i => w i * |b i * b i|))
    (x : ℝ) (hx : 0 < x) :
    inner ℝ (transitionVector w a hw ha) (positiveAxisResolvent w x hx (transitionVector w b hw hb)) =
      axisCross w a b x := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [positiveAxisResolvent_at, transitionVector_at, transitionVector_at, Real.inner_apply]
  have hh := Real.sq_sqrt (mul_nonneg (by norm_num) (hw i) : 0 ≤ 2*w i)
  rw [div_eq_mul_inv]
  linear_combination (a i * b i * ((w i)^2 + x)⁻¹) * hh

theorem sqrt_res_coeff (w : I → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i) (i : I) :
    |Real.sqrt (1/((w i)^2+1))| ≤ Real.sqrt (1/(d^2+1)) := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [(sq_le_sq₀ hd.le (hd.le.trans (hw i))).2 (hw i)])

noncomputable def transitionSqrt (w : I → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i) :
    SKDiag.Seq I →L[ℝ] SKDiag.Seq I :=
  SKDiag.diagonal (fun i => Real.sqrt (1/((w i)^2+1))) (Real.sqrt (1/(d^2+1)))
    (Real.sqrt_nonneg _) (sqrt_res_coeff w d hd hw)

@[simp] theorem transitionSqrt_at (w : I → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    (u : SKDiag.Seq I) (i : I) :
    transitionSqrt w d hd hw u i = Real.sqrt (1/((w i)^2+1)) * u i := rfl

theorem transitionSqrt_norm_lt (w : I → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i) :
    ‖transitionSqrt w d hd hw‖ < 1 := by
  apply lt_of_le_of_lt (SKDiag.diagonal_opnorm_le _ _ (Real.sqrt_nonneg _) _)
  rw [← Real.sqrt_one]
  apply Real.sqrt_lt_sqrt (by positivity)
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [sq_pos_of_pos hd]

theorem transitionSqrt_compact (w : I → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    (hfin : ∀ T : ℝ, {i | w i ≤ T}.Finite) : IsCompactOperator (transitionSqrt w d hd hw) := by
  unfold transitionSqrt
  apply SKDiag.compact_diagonal_of_finite_superlevel
  intro ε hε
  apply (hfin (1/ε^2)).subset
  intro i hi
  have hh : ε < Real.sqrt (1/((w i)^2+1)) := by
    simpa only [Set.mem_ofPred_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hi
  have hs := (sq_lt_sq₀ hε.le (Real.sqrt_nonneg _)).2 hh
  rw [Real.sq_sqrt (by positivity)] at hs
  have hp := (lt_div_iff₀ (by positivity : (0 : ℝ) < (w i)^2+1)).1 hs
  change w i ≤ 1/ε^2
  apply (le_div_iff₀ (show 0 < ε^2 by positivity)).2
  have hbase : w i ≤ (w i)^2 + 1 := by nlinarith [sq_nonneg (w i - 1/2)]
  have hprod := mul_le_mul_of_nonneg_right hbase (sq_nonneg ε)
  nlinarith

theorem transition_shift (w : I → ℝ) (d : ℝ) (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    (x : ℝ) (hx : 0 < x) (u : SKDiag.Seq I) :
    transitionSqrt w d hd hw (transitionSqrt w d hd hw
      (u + (1-x) • positiveAxisResolvent w x hx u)) = positiveAxisResolvent w x hx u := by
  apply lp.ext
  funext i
  change transitionSqrt w d hd hw
    (transitionSqrt w d hd hw (u + (1-x) • positiveAxisResolvent w x hx u)) i = _
  rw [transitionSqrt_at, transitionSqrt_at]
  change Real.sqrt (1/((w i)^2+1)) * (Real.sqrt (1/((w i)^2+1)) *
    (u i + (1-x) * positiveAxisResolvent w x hx u i)) = positiveAxisResolvent w x hx u i
  rw [positiveAxisResolvent_at, ← mul_assoc (Real.sqrt _) (Real.sqrt _), ← pow_two,
    Real.sq_sqrt (by positivity)]
  have h₁ : (w i)^2 + 1 ≠ 0 := by positivity
  have h₂ : (w i)^2 + x ≠ 0 := by positivity
  field_simp [h₁,h₂]
  ring

theorem transition_hilbert_basis_countable [Countable I] {J : Type*}
    (b : HilbertBasis J ℝ (SKDiag.Seq I)) : Countable J := by
  classical
  have hc (q : I) : (Function.support (fun j => (b j) q)).Countable := by
    let u : SKDiag.Seq I := lp.single 2 q 1
    have hs := (square_summable_iff (b.repr u)).2 (lp.memℓp (b.repr u))
    have hh := hs.countable_support
    convert hh using 1
    ext j
    change ((b j) q ≠ 0) ↔ (b.repr u j)^2 ≠ 0
    rw [b.repr_apply_apply, show inner ℝ (b j) u = (b j) q by simp [u, lp.inner_single_right]]
    simp
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hc).mono
  intro j _
  have h : ∃ q, (b j) q ≠ 0 := by
    by_contra! h
    have hz : b j = 0 := lp.ext (funext h)
    simpa [hz] using b.orthonormal.1 j
  obtain ⟨q, hq⟩ := h
  exact Set.mem_iUnion.2 ⟨q, hq⟩

end SKFock

#print axioms SKFock.transition_axis_pairing
#print axioms SKFock.transitionSqrt_compact
#print axioms SKFock.transition_shift
