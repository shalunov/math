import RR.Spectral
import RR.Expansion
open Finset MeasureTheory Filter
open scoped Classical ENNReal symmDiff Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteHead
open RR.Generators RR.Prune RR.Transport
namespace RR.Fourier
noncomputable section

variable {n : ℕ}
theorem finite_variance (side : Bool) (u : 0 < Fintype.card (Letter n))
    {k : ℕ} {B : Set Tape} (h : PrefixDetermined k B) :
    (∫ x, (fraction (@action n side) B x - fairHaar.real B)^2 ∂fairHaar) ≤
      4 / (Fintype.card (Letter n) : ℝ) * fairHaar.real B := by
  obtain ⟨D,c,z,y⟩ := center h
  have v := spectral side D c n z
  have q := energy h
  simp_rw [y] at q
  rw [parseval _ _ _ Function.injective_id.injOn] at q
  let d : ℝ := Fintype.card (Letter n)
  have l : 0 < d := by unfold d; exact_mod_cast u
  have e (x : Tape) : (∑ s : Letter n, poly D id c (action side s x))^2 =
      d^2 * (fraction (@action n side) B x - fairHaar.real B)^2 := by
    simp_rw [← y]
    have a : (∑ s : Letter n, tag B (action side s x)) =
        (count (fun s : Letter n => action side s x ∈ B) : ℝ) := by simp [tag,count]
    rw [sum_sub_distrib,a,sum_const,card_univ,nsmul_eq_mul,← mul_pow]
    unfold fraction
    change (_ - d * _)^2 = (d * (_ / d - _))^2
    rw [mul_sub,mul_div_cancel₀ _ l.ne']
  simp_rw [e] at v
  rw [integral_const_mul] at v
  apply (mul_le_mul_iff_right₀ (pow_pos l 2)).mp
  refine v.trans ((mul_le_mul_of_nonneg_left q (show 0 ≤ 4*d by positivity)).trans ?_)
  change 4*d*_ ≤ d^2 * (4/d*_)
  field_simp
  exact le_rfl

theorem approximants {B : Set Tape} (b : MeasurableSet B) :
    ∃ C : ℕ → Set Tape, (∀ i, ∃ k, PrefixDetermined k (C i)) ∧
      (∀ᵐ x ∂fairHaar, ∀ᶠ i in atTop, x ∈ B ↔ x ∈ C i) ∧
      Tendsto (fun i => fairHaar.real (C i)) atTop (𝓝 (fairHaar.real B)) := by
  choose k C h l using fun i : ℕ => finite_read_approximates_borel_event b
    (show 0 < ((2:ℝ)⁻¹)^i by positivity)
  have t : (∑' i, fairHaar (B ∆ C i)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun i => (l i).le)
    simp only [ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ (2:ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat,
      ENNReal.tsum_geometric_two]
    norm_num
  have z : ∀ᵐ x ∂fairHaar, ∀ᶠ i in atTop, x ∈ B ↔ x ∈ C i := by
    filter_upwards [ae_eventually_notMem t] with x hx
    filter_upwards [hx] with i hi
    exact ⟨fun w => by_contra fun d => hi (.inl ⟨w,d⟩),fun w => by_contra fun d => hi (.inr ⟨w,d⟩)⟩
  refine ⟨C,fun i => ⟨k i,h i⟩,z,?_⟩
  have p : Tendsto (fun i => ∫ x, tag (C i) x ∂fairHaar) atTop (𝓝 (∫ x, tag B x ∂fairHaar)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun i => (tag_cont (h i)).aestronglyMeasurable) (integrable_const 1)
    · intro i
      filter_upwards with x
      unfold tag
      split <;> simp
    filter_upwards [z] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with i w
    simp only [tag,w]
  have v (A : Set Tape) (u : MeasurableSet A) : (∫ x, tag A x ∂fairHaar) = fairHaar.real A :=
    integral_indicator_one u
  simp_rw [fun i => v (C i) (prefixDetermined_open (h i)).measurableSet,v B b] at p
  exact p

theorem variance (side : Bool) (u : 0 < Fintype.card (Letter n)) :
    Variance (@action n side) := by
  intro B b
  obtain ⟨C,h,e,t⟩ := approximants b
  let T := @action n side
  have m (i : ℕ) : MeasurableSet (C i) := (prefixDetermined_open (h i).choose_spec).measurableSet
  have y (i : ℕ) : Measurable (fraction T (C i)) :=
    ((measurable_of_countable (fun l : ℕ => (l:ℝ))).comp
      (count_meas (fun s => (action_preserving side s).measurable) (m i))).div_const _
  let F (i : ℕ) (x : Tape) := (fraction T (C i) x - fairHaar.real (C i))^2
  have l : Tendsto (fun i => ∫ x, F i x ∂fairHaar) atTop
      (𝓝 (∫ x, (fraction T B x - fairHaar.real B)^2 ∂fairHaar)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun i => (((y i).sub measurable_const).pow_const 2).aestronglyMeasurable) (integrable_const 1)
    · intro i
      filter_upwards with x
      have r : fraction T (C i) x ≤ 1 := by
        apply (div_le_iff₀ (by exact_mod_cast u : (0:ℝ) < Fintype.card (Letter n))).mpr
        rw [one_mul]
        exact_mod_cast (Finset.card_le_univ _ : count (fun s => T s x ∈ C i) ≤ Fintype.card (Letter n))
      have a : 0 ≤ fraction T (C i) x := by unfold fraction; positivity
      have j := measureReal_nonneg (μ:=fairHaar) (s:=C i)
      have k := measureReal_mono (μ:=fairHaar) (Set.subset_univ (C i))
      rw [probReal_univ] at k
      change ‖(fraction T (C i) x - fairHaar.real (C i))^2‖ ≤ (1:ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg (show 0 ≤ 1 - (fraction T (C i) x - fairHaar.real (C i)) by linarith)
        (show 0 ≤ 1 + (fraction T (C i) x - fairHaar.real (C i)) by linarith)]
    have all : ∀ᵐ x ∂fairHaar, ∀ s : Letter n, ∀ᶠ i in atTop, T s x ∈ B ↔ T s x ∈ C i := by
      apply ae_all_iff.mpr
      intro s
      have v := (action_preserving side s).quasiMeasurePreserving.ae e
      filter_upwards [v] with x hx
      exact hx
    filter_upwards [all] with x a
    have j : Tendsto (fun i => fraction T (C i) x) atTop (𝓝 (fraction T B x)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_all.mpr a] with i hi
      have d : (fun s => T s x ∈ B) = (fun s => T s x ∈ C i) :=
        funext fun _ => propext (hi _)
      rw [fraction,fraction,d]
    exact (j.sub t).pow 2
  exact le_of_tendsto_of_tendsto l (t.const_mul _) (Eventually.of_forall fun i =>
    finite_variance side u (h i).choose_spec)

end
end RR.Fourier
