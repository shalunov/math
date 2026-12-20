module
public import SKNativeR102CheckedGrid

@[expose] public section
namespace SKCold.R102Threshold

theorem r102_threshold_cells (M : ℝ) (hM : M∈Set.Icc (5.55165:ℝ) 5.60390) :
    0<kLower M ∧ 0<LUpper M ∧ c M<a M ∧ (D0 M<I0 M ∨ D2 M<I2 M) := by
  have hl : ((5.55165:ℚ):ℝ)≤M := by simpa only [Rat.cast_ofScientific] using hM.1
  have hu : M≤((5.60390:ℚ):ℝ) := by simpa only [Rat.cast_ofScientific] using hM.2
  exact boxRun_sound r102InteriorCuts r102_exact_cell_check hl hu

/-- The same explicit exact outer interval follows from the two
nonnegative physical deficits and nonnegative M. -/
theorem r102_deficits_outer_range {M : ℝ} (hM : 0≤M)
    (hD0 : 0≤D0 M) (hD2 : 0≤D2 M) : M∈Set.Icc (5.55165:ℝ) 5.60390 := by
  have hr : 0≤r M := Real.sqrt_nonneg _
  have hr2 : (r M)^2=M := Real.sq_sqrt hM
  have hp : 0<Real.pi := Real.pi_pos
  have hpL := Real.pi_gt_d20.le
  have hpU := Real.pi_lt_d20.le
  have hD₀ : 3*Real.pi/4≤r M := by unfold D0 at hD0; linarith
  have hb : (5.55165:ℝ)<9*Real.pi^2/16 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14159265358979323846) hpL 2
    calc
      _ < 9*(3.14159265358979323846:ℝ)^2/16 := by norm_num
      _ ≤ _ := by linarith
  have hMlo : 9*Real.pi^2/16≤M := by
    calc
      _ = (3*Real.pi/4)^2 := by ring
      _ ≤ (r M)^2 := pow_le_pow_left₀ (by positivity) hD₀ 2
      _ = _ := hr2
  have hD₂ : (r M)^3≤15*Real.pi*G/8 := by unfold D2 at hD2; linarith
  have hMhi : M^3≤(15*Real.pi*G/8)^2 := by
    have hh := pow_le_pow_left₀ (pow_nonneg hr 3) hD₂ 2
    rwa [←pow_mul,show (3:ℕ)*2=2*3 from rfl,pow_mul,hr2] at hh
  have hB : (15*Real.pi*G/8)^2<(5.60390:ℝ)^3 := by
    have hOut : 15*Real.pi*G/8≤15*(3.14159265358979323847:ℝ)*G/8 := by
      unfold G g
      nlinarith
    calc
      _ ≤ (15*(3.14159265358979323847:ℝ)*G/8)^2 :=
        pow_le_pow_left₀ (by unfold G g; positivity) hOut 2
      _ < _ := by norm_num [G,g]
  refine ⟨(hb.le.trans hMlo),?_⟩
  by_contra! hb
  exact (not_lt_of_ge (hMhi.trans hB.le))
    (pow_lt_pow_left₀ hb (by norm_num : (0:ℝ)≤5.60390) (by norm_num : (3:ℕ)≠0))

end SKCold.R102Threshold
end
#print axioms SKCold.R102Threshold.r102_threshold_cells
#print axioms SKCold.R102Threshold.r102_deficits_outer_range
