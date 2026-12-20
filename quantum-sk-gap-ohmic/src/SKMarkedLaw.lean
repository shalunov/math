module
public import SKPositiveDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}
variable {n : ℕ}

def tiltedPathLaw (Γ β : ℝ) (K : Kern) (g : Sample n) :=
  ENNReal.ofReal (volumeZ Γ β 1 0 K g)⁻¹ •
    (freeLoops n Γ β).withDensity (fun p => ENNReal.ofReal (pathWeight β 1 0 K g p))

theorem tilted_real (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (g : Sample n)
    {A : Set (History n)} (ma : MeasurableSet A) :
    (tiltedPathLaw Γ β K g).real A =
      (∫ p in A, pathWeight β 1 0 K g p ∂freeLoops n Γ β) / volumeZ Γ β 1 0 K g := by
  rw [← integral_indicator_one ma,tiltedPathLaw,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      ((Measurable.of_uncurry_left (weight_joint n β 1 0 K) (x:=g)).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),ENNReal.toReal_ofReal
      (inv_nonneg.mpr (volume_pos hg hb ..).le),smul_eq_mul,div_eq_inv_mul,← integral_indicator ma]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases e : p ∈ A <;> simp [e,smul_eq_mul,pathWeight,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem tilted_prob (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (g : Sample n) :
    IsProbabilityMeasure (tiltedPathLaw Γ β K g) := by
  have e := tilted_real hg hb K g MeasurableSet.univ
  rw [setIntegral_univ,show (∫ p, pathWeight β 1 0 K g p ∂freeLoops n Γ β) =
    volumeZ Γ β 1 0 K g from rfl,div_self (volume_pos hg hb ..).ne'] at e
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp e

def tiltOutlier (Γ β δ : ℝ) (x : ℝ × Kern) (n : ℕ) :=
  {g : Sample n | δ ≤ |centeredMark Γ β x.1 x.2 g|}

theorem exception_small (hg : 0 ≤ Γ) (hb : 0 < β) {δ : ℝ} (hd : 0 < δ) (x : ℝ × Kern) :
    SmallEvent disorder (tiltOutlier Γ β δ x) := by
  have a : Tendsto (fun n : ℕ => β^2 / (n:ℝ) / δ^2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_nhds (x := β^2) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (δ^2)
  have z : Tendsto (fun n => (disorder n).real (tiltOutlier Γ β δ x n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have i : MemLp (centeredMark Γ β x.1 x.2) 2 (disorder n) :=
      (volume_ltwo hg hb n 1 _ _).sub (memLp_const _)
    have b := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun g => sq_nonneg _)
      ((memLp_two_iff_integrable_sq i.aestronglyMeasurable).mp i) (δ^2)
    rw [le_div_iff₀' (by positivity : 0 < δ^2)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) (b.trans (finite_variance hg hb hn _ _))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro g e
    exact (pow_le_pow_left₀ hd.le (show δ ≤ |centeredMark Γ β x.1 x.2 g| from e) 2).trans_eq (sq_abs _)
  have p := ENNReal.tendsto_ofReal z
  rw [ENNReal.ofReal_zero] at p
  exact p.congr fun _ => ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem away_gap (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D, (∀ Y, contactValue β F K Y = envelope β F K → ε ≤ dist D Y) →
      5*δ < envelope β F K - contactValue β F K D := by
  by_contra! r
  let u : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have a : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v q b using fun j => r (u j) (by unfold u;positivity)
  have l : Tendsto (fun j => contactValue β F K (v j)) atTop (𝓝 (envelope β F K)) := by
    have m : Tendsto (fun j => envelope β F K - 5*u j) atTop (𝓝 (envelope β F K)) := by
      simpa using (a.const_mul 5).const_sub (envelope β F K)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le m tendsto_const_nhds
      (fun j => by dsimp;linarith [b j]) (fun j => le_ciSup (contact_bdd hg hb h K) (v j))
  obtain ⟨D,φ,_,c,e⟩ := maximizing_subseq hg hb h l
  obtain ⟨j,hj⟩ := (c.eventually (Metric.ball_mem_nhds D he)).exists
  exact (q (φ j) D e).not_gt hj

-- REPORTS
end SK
end
end
#check SK.tilted_real
#print axioms SK.tilted_real
#check SK.tilted_prob
#print axioms SK.tilted_prob
#check SK.exception_small
#print axioms SK.exception_small
#check SK.away_gap
#print axioms SK.away_gap
