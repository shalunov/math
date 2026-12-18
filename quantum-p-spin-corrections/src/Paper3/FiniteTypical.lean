module

public import Paper3.AlmostCut
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ u e : ℝ} {k : ℕ} {D : ℝ}

theorem centered (hn : 0 < n) (p : ℕ) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    High.centered (fun g : Couplings n p => Real.log (Z β Γ g)) β := by
  have := Thermo.bare_fin hβ hΓ
  have he : (fun g : Couplings n p => Real.log (Z β Γ g)) =
      logTrace (Interp.law (bare β Γ) n) β := by
    funext g; rw [feynman_kac _ hβ hΓ]; rfl
  rw [he]
  exact restricted_mgf _ (Interp.law_pos _ (Thermo.bare_pos hβ hΓ) n) hn p hβ

theorem sample_tail (hn : 0 < n) (p : ℕ) (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hu : 0 < u)
    (he : e^2 = 1) :
    (disorder n p).real {g | u ≤ e*(sample β Γ g - pressure n p β Γ)} ≤
      Real.exp (-(n*(u^2/(2*β^2)))) := by
  let s := u/β^2
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨hi,hh⟩ := centered hn p hβ.le hΓ (s*e)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s*(n*u)))
  refine le_trans (le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hi (Real.exp (s*(n*u)))).trans hh)) ?_
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine measureReal_mono ?_
    intro g hg
    change u ≤ e*(sample β Γ g - pressure n p β Γ) at hg
    rw [sample,pressure,← sub_div,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<n)] at hg
    exact Real.exp_le_exp.mpr (by dsimp; linarith [mul_le_mul_of_nonneg_left hg hs.le])
  rw [← Real.exp_add,Real.exp_le_exp,mul_pow,he]
  unfold s
  apply le_of_eq
  field_simp
  ring

theorem Valid.failure (h : Valid t k D p) :
    ∀ᶠ n : ℕ in atTop, (disorder n p).real
      {g | ¬narrow (high g t) (k*spacing D n p)} < 1/3 := by
  obtain ⟨b,hb,hb'⟩ := exists_between h.negative
  filter_upwards [eventually_gt_atTop 0,h.width,spacing_lower h.scale h.order,
    h.rate.eventually_lt_const hb,(High.decay (neg_pos.mpr hb')).eventually_lt_const
    (by norm_num : (0:ℝ)<1/3)] with n hn hw hl he hd
  rw [mul_neg,neg_neg] at hd
  apply lt_of_le_of_lt _ hd
  refine le_trans (finite_tail (MeasurePreserving.id (disorder n p)) h.threshold.le hn hl.1 hw.le hl.2) ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg _))

theorem outside {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S T W : Set Ω} (hS : μ.real S < 1/3) (hT : μ.real T < 1/3) (hW : μ.real W < 1/3) :
    ∃ x, x ∉ S ∧ x ∉ T ∧ x ∉ W := by
  by_contra h
  have he : S ∪ T ∪ W = Set.univ := by
    ext x; simp; by_contra! hx; exact h ⟨x,hx.1.1,hx.1.2,hx.2⟩
  have hh := measureReal_union_le (μ:=μ) (S ∪ T) W
  rw [he,probReal_univ] at hh
  linarith [measureReal_union_le (μ:=μ) S T]

theorem Valid.typical (h : Valid t k D p) (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∃ g : Couplings n p, narrow (high g t) (k*spacing D n p) ∧
      sample β 0 g ≤ rem β+u ∧ pressure n p β Γ ≤ sample β Γ g+u := by
  filter_upwards [h.failure,eventually_gt_atTop 0,(High.decay (by positivity : 0 < u^2/(2*β^2))).eventually_lt_const
    (by norm_num : (0:ℝ)<1/3)] with n hf hn he
  obtain ⟨g,h₁,h₂,h₃⟩ := outside hf
    ((sample_tail hn p hβ (le_refl 0) hu (e:=1) (by norm_num)).trans_lt he)
    ((sample_tail hn p hβ hΓ hu (e:=-1) (by norm_num)).trans_lt he)
  simp only [Set.mem_ofPred_eq,not_not,not_le] at h₁ h₂ h₃
  exact ⟨g,h₁,by linarith [pressure_static_upper hn p hβ],by linarith⟩
end Paper3.Cut
