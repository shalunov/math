module
public import SKTTiltLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem log_quadratic (m : Measurable f) (p : d ∈ Set.Icc (0:ℝ) 1)
    (b : ∀ y, |f y| ≤ B) (v : B ≤ 1) (μ : Measure P) [IsProbabilityMeasure μ] :
    |logDraw μ d f - ∫ y, f y ∂μ| ≤ B^2 := by
  have a := tame_light μ (f:=f) ⟨m,B,b⟩
  have j := log_draw_pair a p
  have k : Integrable (fun y => Real.exp (f y)) μ := by simpa using a.2 1
  have i : Integrable (fun y => 1+f y) μ := (integrable_const _).add (light_int a)
  have r := integral_mono (g:=fun y => 1+f y+B^2) k (i.add (integrable_const _))
    (fun y => by
      have h := Real.abs_exp_sub_one_sub_id_le ((b y).trans v)
      have e := pow_le_pow_left₀ (abs_nonneg _) (b y) 2
      rw [sq_abs] at e
      dsimp only
      linarith [(le_abs_self _).trans h])
  rw [integral_add i (integrable_const _),integral_add (integrable_const _) (light_int a)] at r
  simp only [integral_const,probReal_univ,one_smul] at r
  rw [abs_of_nonneg (sub_nonneg.mpr j.1)]
  linarith [(Real.add_one_le_exp _).trans j.2]

theorem vary_child (a : lightLog μ f) {w : ℝ → ℝ} {U : ℝ → P → ℝ}
    (e : Tendsto w (𝓝[>] 0) (𝓝 d))
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, w t ∈ Set.Icc (0:ℝ) 1)
    (m : ∀ t ∈ Set.Ioc (0:ℝ) 1, Measurable (U t))
    (b : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y, |U t y| ≤ B*t)
    (p : ∀ y, Tendsto (fun t => U t y/t) (𝓝[>] 0) (𝓝 (g y))) :
    Tendsto (fun t => logDraw (logTilt μ (w t) f) (w t) (U t)/t)
      (𝓝[>] 0) (𝓝 (∫ y, g y ∂logTilt μ d f)) := by
  have j := moving_tilt (U:=fun t y => U t y/t) (B:=B) a e h (fun t ht => (m t ht).div_const t)
    (fun t ht y => by
      rw [abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1];exact b t ht y) p
  have r : Tendsto (fun t : ℝ => B*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul B
  have r' : Tendsto (fun t : ℝ => B^2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (B^2)
  have L := r'.add (tendsto_iff_dist_tendsto_zero.mp j)
  rw [add_zero] at L
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ L)
  filter_upwards [positive_small,r.eventually (gt_mem_nhds zero_lt_one)] with t ht v
  have := tilt_normal a (w t)
  apply (dist_triangle _ (∫ y, U t y / t ∂logTilt μ (w t) f) _).trans
  apply add_le_add_left
  rw [Real.dist_eq,integral_div,← sub_div,abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  exact (log_quadratic (m t ht) (h t ht) (b t ht) v.le _).trans_eq (by ring)

-- REPORTS
end SK
end
end
#check SK.log_quadratic
#print axioms SK.log_quadratic
#check SK.vary_child
#print axioms SK.vary_child
