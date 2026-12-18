module

public import Paper3.Blocks
public import Paper3.Leading
@[expose] public section

noncomputable section
open Matrix Filter Topology MeasureTheory ProbabilityTheory Finset
namespace Paper3.FrozenUpper

/-- Exact floor choice in FiniteOrder 684–686; no evenness condition on M. -/
theorem shorter_circle {β a : ℝ} (ha : 0 < a) (hβ : 2*a < β) :
    ∃ M : ℕ, M = ⌊β/(2*a)⌋₊ + 1 ∧ 2 ≤ M ∧
      2*a < 2*(β/(M:ℝ)) ∧ 2*(β/(M:ℝ)) < 4*a ∧
      (M:ℝ)*(2*(β/(M:ℝ))) = 2*β := by
  let x := β/(2*a)
  let M := ⌊x⌋₊ + 1
  have hx : 1 < x := (lt_div_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith)
  have hm : 2 ≤ M := by
    have he : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
    dsimp [M]; omega
  have hmpos : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hxl : x < (M:ℝ) := by simpa [M] using Nat.lt_floor_add_one x
  have hxu : (M:ℝ) < 2*x := by
    have hh := Nat.floor_le (show 0 ≤ x by linarith)
    push_cast [M]
    linarith
  change β/(2*a) < (M:ℝ) at hxl
  change (M:ℝ) < 2*(β/(2*a)) at hxu
  have hL : 2*a < 2*(β/(M:ℝ)) := by
    have hh := (lt_div_iff₀ hmpos).mpr (show a*(M:ℝ) < β by
      have hc := (lt_div_iff₀ (by positivity : 0 < 2*a)).mp (show (M:ℝ)/2 < β/(2*a) by linarith)
      nlinarith)
    linarith
  have hU : 2*(β/(M:ℝ)) < 4*a := by
    have hh := (div_lt_iff₀ hmpos).mpr (show β < (2*a)*(M:ℝ) by
      simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < 2*a)).mp hxl)
    linarith
  exact ⟨M,rfl,hm,hL,hU,by field_simp⟩

/-- The factor 2 is paid once; a single uniform initial spin is used for the entire cold loop. -/
theorem trace_join {n M : ℕ} {B : Matrix (Spin n) (Spin n) ℝ}
    (hB : B.IsHermitian) (hM : 2 ≤ M) {F W : ℝ} (hW : 0 ≤ W)
    (hF : (2:ℝ)^n * F ≤ 2 * (B^M).trace)
    (hshort : (B^2).trace ≤ (2:ℝ)^n * W) :
    F ≤ 2 * (2:ℝ)^((n:ℝ)*((M:ℝ)/2-1)) * W^((M:ℝ)/2) := by
  have hbase : 0 < (2:ℝ)^n := by positivity
  have htrace : 0 ≤ (B^2).trace := by
    rw [Paper3.trPow hB]
    exact sum_nonneg fun i _ => sq_nonneg _
  have hc : (B^2).trace / (2:ℝ)^n ≤ W := (div_le_iff₀ hbase).mpr (by simpa [mul_comm] using hshort)
  have hr := Real.rpow_le_rpow (div_nonneg htrace hbase.le) hc (show 0 ≤ (M:ℝ)/2 by positivity)
  calc
    F ≤ 2 * (B^M).trace / (2:ℝ)^n := (le_div_iff₀ hbase).mpr (by simpa [mul_comm] using hF)
    _ ≤ 2 * (2:ℝ)^((n:ℝ)*((M:ℝ)/2-1)) * ((B^2).trace / (2:ℝ)^n)^((M:ℝ)/2) :=
      Paper3.block_entropy hB hM
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

theorem log_join {n M : ℕ} {F W : ℝ} (hF : 0 < F) (hW : 0 < W)
    (h : F ≤ 2 * (2:ℝ)^((n:ℝ)*((M:ℝ)/2-1))*W^((M:ℝ)/2)) :
    Real.log F ≤ Real.log 2 + (n:ℝ)*((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*Real.log W := by
  have hl := Real.log_le_log hF h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow (by norm_num),Real.log_rpow hW] at hl
  exact hl

theorem averaged_log_join {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F W : Ω → ℝ} {n M : ℕ} (hn : 0 < n)
    (hF : Integrable (fun x => Real.log (F x)) μ) (hW : Integrable (fun x => Real.log (W x)) μ)
    (h : ∀ᵐ x ∂μ, 0 < F x ∧ 0 < W x ∧
      F x ≤ 2*(2:ℝ)^((n:ℝ)*((M:ℝ)/2-1))*(W x)^((M:ℝ)/2)) :
    (∫ x, Real.log (F x) ∂μ)/n ≤
      Real.log 2/n + ((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*((∫ x, Real.log (W x) ∂μ)/n) := by
  let c := Real.log 2 + (n:ℝ)*((M:ℝ)/2-1)*Real.log 2
  let b := (M:ℝ)/2
  have hh := integral_mono_ae hF ((integrable_const c).add (hW.const_mul b))
    (h.mono fun x hx => log_join hx.1 hx.2.1 hx.2.2)
  change (∫ x, Real.log (F x) ∂μ) ≤ ∫ x, c + b * Real.log (W x) ∂μ at hh
  rw [integral_add (integrable_const c) (hW.const_mul b),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  apply hh.trans_eq
  dsimp [b,c]
  field_simp
  <;> ring

theorem volume_join (M : ℕ) {C W : ℕ → ℝ} (hC : IsBoundedUnder (· ≥ ·) atTop C)
    (hW : IsBoundedUnder (· ≤ ·) atTop W)
    (h : ∀ᶠ n in atTop, C n ≤ Real.log 2/(n:ℝ) + ((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*W n) :
    limsup C atTop ≤ ((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*limsup W atTop := by
  have hd : Tendsto (fun n : ℕ => Real.log 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε/(1+(M:ℝ)/2)
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hdeq : d*(1+(M:ℝ)/2) = ε := by
    dsimp [d]
    exact div_mul_cancel₀ _ (by positivity)
  apply limsup_le_of_le hC.isCoboundedUnder_le
  filter_upwards [h,hd.eventually_lt_const hd0,
    eventually_lt_of_limsup_lt (show limsup W atTop < limsup W atTop + d by linarith) hW] with n hn hr hw
  have hl := mul_le_mul_of_nonneg_left hw.le (show 0 ≤ (M:ℝ)/2 by positivity)
  linarith

/-- Transfer a proved restricted shorter-circle one-sided coefficient; no phase condition is used at L. -/
theorem transfer_upper_coefficient {M : ℕ} {β Γ L : ℝ} (hM : 2 ≤ M)
    (hL : (M:ℝ)*L = 2*β) {Φ W : ℕ → ℝ}
    (hjoin : ∀ᶠ p : ℕ in atTop, Φ p ≤ ((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*W p)
    (hshort : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(W p-(L*a-Real.log 2)) ≤ frozen1 L Γ + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(Φ p-(β*a-Real.log 2)) ≤ frozen1 β Γ + ε := by
  intro ε hε
  have hm : 0 < (M:ℝ)/2 := half_pos (by exact_mod_cast (show 0 < M by omega))
  let d := ε/((M:ℝ)/2)
  have hd : 0 < d := div_pos hε hm
  have he : ((M:ℝ)/2)*d = ε := by dsimp [d]; exact mul_div_cancel₀ _ hm.ne'
  have hb : ((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*(L*a-Real.log 2) = β*a-Real.log 2 := by
    nlinarith only [hL,congrArg (fun x : ℝ => x*a) hL]
  have hc : (M:ℝ)/2 * frozen1 L Γ = frozen1 β Γ := by
    unfold frozen1
    rw [show β = (M:ℝ)*L/2 by linarith]
    ring
  filter_upwards [hjoin,hshort d hd] with p hp hk
  have hh : Φ p-(β*a-Real.log 2) ≤ ((M:ℝ)/2)*(W p-(L*a-Real.log 2)) := by linarith
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p)).trans
  rw [mul_left_comm,← he,← hc,← mul_add]
  exact mul_le_mul_of_nonneg_left hk hm.le

#print axioms shorter_circle
#print axioms trace_join
#print axioms averaged_log_join
#print axioms volume_join
#print axioms transfer_upper_coefficient

end Paper3.FrozenUpper
