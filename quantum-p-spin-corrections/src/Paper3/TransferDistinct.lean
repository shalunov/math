module

public import Paper3.Grouping
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Distinct
open Interp Thermo
variable {n p : ℕ} {L Γ : ℝ}

theorem word_bound (hL : 0 ≤ L) (i : Word n p) (w : Paths n) :
    |field n p L i w| ≤ L * radial n p := by
  unfold field feature
  apply (abs_sum_le_sum_abs _ _).trans_eq
  simp_rw [abs_mul,coeff_abs,abs_of_nonneg (occupation_nonneg _ _ _)]
  rw [← sum_mul,occupation_total hL]

theorem collision_bound (hn : 0 < n) (p : ℕ) (hL : 0 ≤ L) (w : Paths n) :
    half (collision n p L) w ≤ L^2*p*((p:ℝ)-1)/8 := by
  have h (i : Bad n p) : collision n p L i w * collision n p L i w ≤ (L * radial n p)^2 := by
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (word_bound hL _ w) 2
  unfold half gramK
  apply (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun i _ => h i) (by norm_num : (0:ℝ)≤2)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,bad_card,Nat.cast_sub (Nat.descFactorial_le_pow n p),
    Nat.cast_pow,mul_pow,radial,Real.sq_sqrt (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (birthday n p) (sq_nonneg L)
  field_simp
  linarith

theorem pressure_mean (n p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Paper3.pressure n p L Γ = mean (law (bare L Γ) n) (field n p L) / n := by
  have hh (g : Couplings n p) :
      Paper3.Z L Γ g = Interp.Z (law (bare L Γ) n) (raw (field n p L) g) := by
    rw [feynman_kac g hL hΓ]
    simp_rw [action_linear]; rfl
  unfold Paper3.pressure
  simp_rw [hh]; rfl

theorem set_trace (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (h : Groups n p → ℝ) :
    Paper3.Z L Γ (liftSet h) = Interp.Z (law (bare L Γ) n) (raw (reduced n p L) h) := by
  rw [feynman_kac _ hL hΓ]
  simp_rw [distinct_action]; rfl

theorem set_integrable (n p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Integrable (fun h => Real.log (Paper3.Z L Γ (liftSet h))) (Conc.product (Groups n p)) := by
  have := bare_fin hL hΓ
  simp_rw [set_trace hL hΓ]
  exact raw_int _ (law_pos _ (bare_pos hL hΓ) n) (reduced_B _ _ hL)

theorem finite_difference (hn : 0 < n) (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    0 ≤ Paper3.pressure n p L Γ - pressure n p L Γ ∧
    Paper3.pressure n p L Γ - pressure n p L Γ ≤ L^2*p*((p:ℝ)-1)/(8*n) := by
  have := bare_fin hL hΓ
  have hm := law_pos _ (bare_pos hL hΓ) n
  have ha := reduced_B n p hL
  have hh : ∀ i, B (collision n p L i) := fun i => field_B _ _ hL i.val
  have he := gram_eq _ hm (field_B n p hL) (H:=Sum.elim (reduced n p L) (collision n p L))
    (Sum.rec ha hh) (gram_split n p L)
  have hd := decouple _ hm ha hh (collision_bound hn p hL)
  have hset : pressure n p L Γ = mean (law (bare L Γ) n) (reduced n p L) / n := by
    unfold pressure
    simp_rw [set_trace hL hΓ]; rfl
  rw [hset,pressure_mean n p hL hΓ,he,← sub_div,← div_div]
  exact ⟨div_nonneg (sub_nonneg.mpr hd.1) (by positivity),
    div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hd.2) (by positivity)⟩

theorem difference_zero (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Tendsto (fun n => Paper3.pressure n p L Γ - pressure n p L Γ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => L^2*p*((p:ℝ)-1)/8/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simp_rw [div_div] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_gt_atTop 0).mono fun _ hn => (finite_difference hn p hL hΓ).1)
    ((eventually_gt_atTop 0).mono fun _ hn => (finite_difference hn p hL hΓ).2)

theorem common_even_limit (hp : 2 ≤ p) (he : Even p) (hL : 0 < L) (hΓ : 0 ≤ Γ) :
    ∃ x, Tendsto (fun n => Paper3.pressure n p L Γ) atTop (𝓝 x) ∧
      Tendsto (fun n => pressure n p L Γ) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := volumeLimit_even hL hΓ hp he
  exact ⟨x,hx,by simpa using hx.sub (difference_zero p hL.le hΓ)⟩
end Paper3.Distinct
