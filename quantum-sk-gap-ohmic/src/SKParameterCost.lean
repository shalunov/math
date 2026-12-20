module
public import SKRefreshParameter

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

def scoreCost (n k : ℕ) (Γ β γ : ℝ) (X : Kern) (d : ℝ) (a : ℕ → ℝ) :=
  if a k ∈ Set.Icc (1+d) (2-d) then
    min 1 |2 * meanBill n Γ β γ X a k d (a k) / (d * powerScale n k γ ^ 2)| else 1

theorem score_cost_meas (hg : 0 ≤ Γ) (hb : 0 < β) (n k : ℕ) (γ : ℝ) (X : Kern) (d : ℝ) :
    Measurable (scoreCost n k Γ β γ X d) := by
  have := free_prob hg hb n
  have m : Measurable (fun a : ℕ → ℝ => ∫ z : Combined n,
      assLog Γ β γ X a z.1 z.2 ∂combinedLaw n) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    apply Measurable.log
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact ((weight_joint n β (cavityAmp n) (-(cavityAmp n^2*β^2/4)) X).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
        ((picked_joint (id : Fin n → Fin n) β γ).comp (((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)).exp
  have j (f : (ℕ → ℝ) → ℝ) (u : Measurable f) :
      Measurable (fun a => variedMean n Γ β γ X a k (f a)) :=
    m.comp ((refresh_parameter k).measurable.comp (measurable_id.prodMk u))
  unfold scoreCost meanBill bendGap
  apply Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply k)) _ measurable_const
  have r := j (fun a => a k + d) (by fun_prop)
  have s := j (fun a => a k - d) (by fun_prop)
  have t := j (fun a => a k) (measurable_pi_apply _)
  fun_prop

theorem score_cost_int (hg : 0 ≤ Γ) (hb : 0 < β) (n k : ℕ) (γ : ℝ) (X : Kern) (d : ℝ) :
    Integrable (scoreCost n k Γ β γ X d) boxLaw ∧ 0 ≤ᵐ[boxLaw] scoreCost n k Γ β γ X d := by
  have e (b : ℕ → ℝ) : scoreCost n k Γ β γ X d b ∈ Set.Icc (0:ℝ) 1 := by
    unfold scoreCost
    split
    · exact ⟨by positivity,min_le_left ..⟩
    exact ⟨zero_le_one,le_rfl⟩
  exact ⟨(integrable_const (1:ℝ)).mono' (score_cost_meas hg hb n k γ X d).aestronglyMeasurable
    (Eventually.of_forall fun b => by rw [Real.norm_of_nonneg (e b).1];exact (e b).2),
    Eventually.of_forall fun b => (e b).1⟩

-- REPORTS
end SK
end
end
#check SK.score_cost_meas
#print axioms SK.score_cost_meas
#check SK.score_cost_int
#print axioms SK.score_cost_int
