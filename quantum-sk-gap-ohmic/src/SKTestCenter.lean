module
public import SKSampledScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

variable {μ : Measure (History n)} [IsProbabilityMeasure μ]

theorem test_center (e : Fin m) (w : Tame T) (u : ∀ x, |T x| ≤ 1)
    {f : History n → ℝ} (t : Tame f) (c : ℝ) :
    |(∫ x, T x * f (x e) ∂iidPaths μ m) - c * (∫ x, T x ∂iidPaths μ m)| ≤
      ∫ p, |f p-c| ∂μ := by
  have a : MeasurePreserving (fun x : Fin m → History n => x e) (iidPaths μ m) μ :=
    measurePreserving_eval _ _
  have j := (tame_int (μ:=μ) (tame_sub t (tame_const c))).abs
  have r := j.1
  rw [← a.map_eq] at r
  have d := integral_map a.measurable.aemeasurable r
  rw [a.map_eq] at d
  have b := tame_int (μ:=iidPaths μ m) (tame_mul w (pair_tame t (measurable_pi_apply e)))
  have l := (tame_int (μ:=iidPaths μ m) w).const_mul c
  rw [d,← integral_const_mul,← integral_sub b l]
  refine (abs_integral_le_integral_abs ..).trans (integral_mono (b.sub l).abs
    (a.integrable_comp_of_integrable j) ?_)
  intro x
  change |T x * f (x e) - c * T x| ≤ |f (x e)-c|
  rw [mul_comm c,← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (u x)

theorem score_abs_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (k : ℕ) (c : ℝ) :
    Integrable (fun z : Combined n => ∫ p, |actualSource β k z p-c| ∂livePaths Γ β γ X a z)
      (combinedLaw n) := by
  have y : Integrable (fun z : PowerDraw n => ((↑(k+1):ℝ)+2+tensorBill (z k))*Real.sqrt n + |c|)
      (powerLaw n) :=
    (((integrable_const _).add ((power_eval n k).integrable_comp_of_integrable
      (bill_int hn (k+1)))).mul_const _).add (integrable_const _)
  refine (y.comp_snd (disorder n)).mono' (live_observable hg hb hn γ ha X
    (f:=fun z p => |actualSource β k z p-c|) (((actual_meas β k n).sub measurable_const).abs)) ?_
  filter_upwards [live_ae hg hb hn γ ha X] with z r
  have := r.1
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine (integral_mono (tame_int (tame_sub (source_tame β (z.2 k)) (tame_const c))).abs
    (integrable_const (((↑(k+1):ℝ)+2+tensorBill (z.2 k))*Real.sqrt n + |c|)) ?_).trans_eq (by simp)
  exact fun p => (abs_sub ..).trans (add_le_add (source_cap (z.2 k) β (paid_corner hn _) p) le_rfl)

-- REPORTS
end SK
end
end
#check SK.test_center
#print axioms SK.test_center
#check SK.score_abs_int
#print axioms SK.score_abs_int
