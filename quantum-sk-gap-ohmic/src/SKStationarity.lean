module
public import SKHalfDisk

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex

variable {Γ β h d : ℝ} (hg : 0 ≤ Γ) (hd : 0 < d) (hh : 0 ≤ h) (he : h+d < β)
include hg hd hh he

theorem strip_stationarity :
    Tendsto (fun n => Dn n Γ β h d I) atTop (𝓝 0) := by
  have hp := add_pos_of_nonneg_of_pos hh hd
  have hb := hp.trans he
  obtain ⟨R,hr,he'⟩ := exists_between (show 1 < β/(h+d) by
    rw [lt_div_iff₀ hp,one_mul];exact he)
  have e := (lt_div_iff₀ hp).mp he'
  have g : closure (upper R) ⊆ slab β h d := by
    intro z hz
    have q := upper_closed R hz
    exact ⟨q.1,(mul_le_mul_of_nonneg_right ((im_le_norm z).trans q.2) hp.le).trans e.le⟩
  have t : upper R ⊆ tube β h d := by
    intro z hz
    exact ⟨hz.1,(mul_le_mul_of_nonneg_right ((im_le_norm z).trans hz.2.le) hp.le).trans_lt e⟩
  exact continue_at_i (f := fun n => Dn n Γ β h d) hr (tilt_pos (rate_pos Γ hb))
    (fun _ hn => ⟨(tube_holo hn Γ hh hd.le).mono t,(tube_cont hn Γ hh hd.le).mono g⟩)
    (fun _ hn _ hz => tube_bound hn Γ hh hd.le (g hz))
    (fun m => diameter_tilt hg hb hh hd.le he.le R m)

theorem microscopic_stationarity :
    Tendsto (fun n => MSn n Γ β h d) atTop (𝓝 0) := by
  have q := (strip_stationarity hg hd hh he).const_mul (-4:ℂ)
  rw [mul_zero] at q
  have t := (continuous_re.tendsto 0).comp q
  rw [zero_re] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,←(annealed_defect hn Γ hh hd.le hg he.le).2,ofReal_re]

theorem r102_3_29 :
    Tendsto (fun n => ∫ J : Bonds n, (∫ p, |sampleY p h d - sampleY p 0 d|^2
      ∂gibbsLoops (potential J) Γ β) ∂bondLaw n) atTop (𝓝 0) := by
  simp only [sq_abs]
  exact microscopic_stationarity hg hd hh he

theorem disorder_stationarity :
    Tendsto (fun n => ∫ g : Sample n, displacement (potential (fun e => coupling e g)) Γ β h d
      ∂disorder n) atTop (𝓝 0) := by
  refine (microscopic_stationarity hg hd hh he).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have q := (annealed_defect hn Γ hh hd.le hg he.le).1.aestronglyMeasurable
  unfold MSn
  rw [← original_law] at q ⊢
  exact integral_map (measurable_pi_lambda _ coupling_meas).aemeasurable q

-- REPORTS
end SK
end
end
#check SK.strip_stationarity
#print axioms SK.strip_stationarity
#check SK.microscopic_stationarity
#print axioms SK.microscopic_stationarity
#check SK.r102_3_29
#print axioms SK.r102_3_29
#check SK.disorder_stationarity
#print axioms SK.disorder_stationarity
