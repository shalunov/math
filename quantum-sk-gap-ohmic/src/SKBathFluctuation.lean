module
public import SKCenteredPass

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem ass_fluctuation (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) :
    let f := fun z : Combined n => assLog Γ β γ X a z.1 z.2
    Integrable f (combinedLaw n) ∧
      (∫ z, |f z - ∫ y, f y ∂combinedLaw n| ∂combinedLaw n) ≤ (β^2+5)*Real.sqrt n/2 := by
  intro f
  let g := fun l : ℕ => cutLog (n:=n) Γ β γ X a (Finset.range l)
  have i := (log_volume_int hg hb n (cavityAmp n) (-(cavityAmp n^2*β^2/4)) X).abs.comp_fst (powerLaw n)
  have j := (price_average hn γ).1.comp_snd (disorder n)
  have s (l : ℕ) := cut_variance hg hb hn h ha X (Finset.range l)
  have r := (Measure.quasiMeasurePreserving_snd (μ:=disorder n)).ae (common_average hn).1
  apply centered_pass (g:=g) (μ:=combinedLaw n) (i.add j)
    (fun l => (s l).1.integrable (by norm_num)) _ _ _ rfl
  · intro l
    filter_upwards [r] with z q
    have := cavity_prob hg hb X z.1
    exact (abs_add_le ..).trans (add_le_add le_rfl
      (log_expo_bound (part_tame_pick id β γ a _ z.2) (part_cap id hn ha q β γ _)))
  · filter_upwards [r] with z q
    have := cavity_prob hg hb X z.1
    change Tendsto _ _ (𝓝 (assLog Γ β γ X a z.1 z.2))
    rw [split_ass_log hg hb γ X z.1 (picked_tame id hn ha q β γ)]
    exact (picked_convergence (cavityBath Γ β X z.1) id hn ha q β γ).const_add (bathBase Γ β X z.1)
  intro l
  have t : (Real.sqrt (n:ℝ))^2 * (β^2+4) = n*(β^2+4) := by rw [Real.sq_sqrt (by positivity)]
  exact (l1_of_variance (s l).1 (by positivity : 0 < Real.sqrt (n:ℝ))
    ((s l).2.trans_eq t.symm)).trans_eq (by ring)

-- REPORTS
end SK
end
end
#check SK.ass_fluctuation
#print axioms SK.ass_fluctuation
