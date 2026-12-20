module

public import SKFockGroundExistence

@[expose] public section

namespace SKFock

open scoped BigOperators

variable {I : Type*}

noncomputable def axisCross (w a b : I → ℝ) (x : ℝ) : ℝ :=
  ∑' i, 2 * w i * a i * b i / ((w i)^2 + x)

theorem axisCross_summable (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : Summable (fun i => w i * |a i * b i|)) (x : ℝ) (hx : 0 < x) :
    Summable (fun i => 2 * w i * a i * b i / ((w i)^2 + x)) := by
  have hh : Summable (fun i => 2 * (w i * |a i * b i|) / x) := (h.mul_left 2).div_const x
  apply Summable.of_norm_bounded hh
  intro i
  have hi := hw i
  have hpos : 0 < (w i)^2 + x := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, mul_assoc (2 * w i), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * w i), ← mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hx (by nlinarith [sq_nonneg (w i)])

theorem axisCross_swap (w a b : I → ℝ) (x : ℝ) :
    axisCross w a b x = axisCross w b a x := by
  apply tsum_congr
  intro i
  ring

theorem axisCross_self_nonneg (w a : I → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ℝ) (hx : 0 < x) :
    0 ≤ axisCross w a a x := by
  apply tsum_nonneg
  intro i
  rw [mul_assoc (2 * w i), ← pow_two]
  have hi := hw i
  positivity

theorem axisCross_row (w a s b : I → ℝ) (Ω c x : ℝ) (hw : ∀ i, 0 ≤ w i) (hx : 0 < x)
    (ha : Summable (fun i => w i * |a i * b i|)) (hs : Summable (fun i => w i * |s i * b i|))
    (he : ∀ i, (Ω^2-(w i)^2)*a i = c*s i) :
    (Ω^2+x)*axisCross w a b x = c*axisCross w s b x + ∑' i, 2*w i*a i*b i := by
  have hmass : Summable (fun i => 2*w i*a i*b i) := by
    apply Summable.of_norm_bounded (ha.mul_left 2)
    intro i
    have hi := hw i
    rw [Real.norm_eq_abs, mul_assoc (2*w i), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*w i)]
    exact (mul_assoc _ _ _).le
  unfold axisCross
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((axisCross_summable w s b hw hs x hx).mul_left c).tsum_add hmass]
  apply tsum_congr
  intro i
  have hden : ((w i)^2+x) ≠ 0 := by positivity
  field_simp [hden]
  linear_combination (w i * b i) * he i

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Exact original ground row on the positive real axis, without appealing to a
boundary-value limit or the upper-half-plane characterization. -/
theorem original_axis_force_row (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I)
    (hmin : ∀ i, ell i₀ ≤ ell i) (r : Option L) (j : L) (x : ℝ) (hx : 0 < x) :
    let w : I → ℝ := fun i => ell i - ell i₀
    let a : Option L → I → ℝ := fun r i => fockEntry Ω hΩ b u r i₀ i
    let c : ℝ := -Real.sqrt (2 * Ω j) * g j
    ((Ω j)^2 + x) * axisCross w (a (some j)) (a r) x =
      c * axisCross w (a none) (a r) x + (if r = some j then 1 else 0) := by
  dsimp only
  let w : I → ℝ := fun i => ell i - ell i₀
  let a : Option L → I → ℝ := fun r i => fockEntry Ω hΩ b u r i₀ i
  let c : ℝ := -Real.sqrt (2 * Ω j) * g j
  have hE (i : I) : coupled Ω hΩ Γ g (u i) = ell i • (u i : Fock L) := (hu i).symm ▸ he i
  have hmode (i : I) : ((Ω j)^2 - (w i)^2) * a (some j) i = c * a none i := by
    have h := actual_force_matrix_eom Ω hΩ Γ g (ell i₀) (ell i) (u i₀) (u i)
      (hE i₀) (hE i) j
    rw [hu i] at h
    change ((Ω j)^2 - (w i)^2) * inner ℝ (b i) (physicalQ Ω hΩ j (u i₀)) =
      c * inner ℝ (b i) (spinZ (u i₀ : Fock L))
    rw [real_inner_comm (physicalQ Ω hΩ j (u i₀)), real_inner_comm (spinZ (u i₀ : Fock L))]
    exact h
  have hm := (original_force_mass Ω hΩ Γ g b ell u hu he i₀ r j).2
  rw [← hm]
  exact axisCross_row w (a (some j)) (a none) (a r) (Ω j) c x
    (fun i => sub_nonneg.mpr (hmin i)) hx
    (original_observed_weighted_entry_abs Ω hΩ Γ g b ell u hu he i₀ hmin (some j) r)
    (original_observed_weighted_entry_abs Ω hΩ Γ g b ell u hu he i₀ hmin none r)
    hmode

end SKFock

#print axioms SKFock.axisCross_row
#print axioms SKFock.original_axis_force_row
