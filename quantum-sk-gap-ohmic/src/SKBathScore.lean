module
public import SKBathObservable

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {T : (Fin m → History n) → ℝ}

theorem cavity_score_int (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    (k : ℕ) (e : Fin m) (w : Tame T) :
    Integrable (fun z => cavityScore β k e T (z k) (reweight μ (commonTilt β γ a z))) (powerLaw n) := by
  obtain ⟨C,c⟩ := w.2
  have y : Integrable (fun z : PowerDraw n => C * (((↑(k+1):ℝ)+2+tensorBill (z k))*Real.sqrt n))
      (powerLaw n) :=
    (((integrable_const _).add ((power_eval n k).integrable_comp_of_integrable
      (bill_int hn (k+1)))).mul_const _).const_mul _
  refine power_observable (μ:=μ) (T:=fun z x => T x * tensorSource β (z k) (x e))
    hn β γ ha ?_ y ?_
  · change Measurable (fun u : PowerDraw n × (Fin m → History n) =>
      T u.2 * tensorSource β (u.1 k) (u.2 e))
    apply (w.1.comp measurable_snd).mul
    unfold tensorSource tensorForm multiCoeff
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ (by fun_prop)
    exact Finset.measurable_fun_prod _ fun j _ =>
      ((mean_tame β (i j)).1.comp ((measurable_pi_apply e).comp measurable_snd)).div_const _
  filter_upwards with z
  refine ⟨tame_mul w (pair_tame (source_tame β (z k)) (measurable_pi_apply e)),?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (c x) (source_cap (z k) β (paid_corner hn _) _) (abs_nonneg _)
    ((abs_nonneg _).trans (c x))

theorem static_pow_tame (β : ℝ) (n p : ℕ) :
    Tame (fun z : Replicas n => staticCoord β z ^ p) :=
  ⟨(static_tame β n).1.pow_const p,1,fun z => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (static_abs β z)⟩

-- REPORTS
end SK
end
end
#check SK.cavity_score_int
#print axioms SK.cavity_score_int
#check SK.static_pow_tame
#print axioms SK.static_pow_tame
