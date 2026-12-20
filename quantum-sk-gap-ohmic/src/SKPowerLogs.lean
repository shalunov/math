module
public import SKFullPowers

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def jointLog (Γ β γ : ℝ) (X : Kern) (I : Fin n → Fin m) (a : ℕ → ℝ)
    (z : Sample m × PowerDraw n) := markedLog Γ β X (pickedSum I β γ a z.2) z.1

theorem joint_log_meas (hg : 0 ≤ Γ) (hb : 0 < β) (γ : ℝ) (X : Kern) (I : Fin n → Fin m) :
    Measurable (fun z : (ℕ → ℝ) × Sample m × PowerDraw n => jointLog Γ β γ X I z.1 z.2) := by
  have := free_prob hg hb m
  unfold jointLog markedLog
  apply Measurable.log
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  exact ((weight_joint m β 1 (-(β^2/4)) X).comp
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
      ((picked_joint I β γ).comp (((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)).exp

theorem joint_log_split (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) (I : Fin n → Fin m)
    (g : Sample m) {h : PowerDraw n} (r : Summable (fun k => randomBill k h)) :
    jointLog Γ β γ X I a (g,h) =
      Real.log (volumeZ Γ β 1 (-(β^2/4)) X g) +
      Real.log (expoZ (correctedLaw Γ β X g) (pickedSum I β γ a h)) := by
  have := corrected_prob hg hb X g
  have p := expo_pos (μ:=correctedLaw Γ β X g) (picked_tame I hn ha r β γ)
  rw [expoZ,correctedLaw,bath_integral hg hb] at p ⊢
  rw [Real.log_div (div_ne_zero_iff.mp p.ne').1 (volume_pos hg hb ..).ne',add_sub_cancel]
  rfl

theorem joint_log_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) (I : Fin n → Fin m) :
    Integrable (jointLog Γ β γ X I a) ((disorder m).prod (powerLaw n)) := by
  have j : Measurable (jointLog Γ β γ X I a) :=
    Measurable.of_uncurry_left (f:=jointLog Γ β γ X I) (joint_log_meas hg hb γ X I)
  have l := (log_volume_int hg hb m 1 (-(β^2/4)) X).abs.comp_fst (powerLaw n)
  have u := (price_average hn γ).1.comp_snd (disorder m)
  refine (l.add u).mono' j.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=disorder m)).ae
    (common_average hn).1] with z r
  have := corrected_prob hg hb X z.1
  change ‖jointLog Γ β γ X I a (z.1,z.2)‖ ≤ |Real.log (volumeZ Γ β 1 (-(β^2/4)) X z.1)| + seriesCap γ z.2
  rw [Real.norm_eq_abs,joint_log_split hg hb hn γ ha X I z.1 r]
  exact (abs_add_le ..).trans (add_le_add le_rfl
    (log_expo_bound (picked_tame I hn ha r β γ) (fun p => (picked_cap I hn a ha z.2 r β γ p).2)))

-- REPORTS
end SK
end
end
#check SK.joint_log_meas
#print axioms SK.joint_log_meas
#check SK.joint_log_split
#print axioms SK.joint_log_split
#check SK.joint_log_int
#print axioms SK.joint_log_int
