module
public import SKConditionalParts

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {Q : Type} [MeasurableSpace Q]

theorem power_joint_score (n : ℕ) (β γ : ℝ) (a : ℕ → ℝ) :
    Measurable (Function.uncurry (commonTilt (n:=n) β γ a)) :=
  (picked_joint (id : Fin n → Fin n) β γ).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem expo_observable {P : Type} [MeasurableSpace P] (ν : Measure P) [IsProbabilityMeasure ν]
    {U V : Q → P → ℝ} (m : Measurable (Function.uncurry U)) (l : Measurable (Function.uncurry V)) :
    Measurable (fun q => expoE ν (U q) (V q)) := by
  apply Measurable.div
  · exact (m.exp.mul l).stronglyMeasurable.integral_prod_right.measurable
  exact m.exp.stronglyMeasurable.integral_prod_right.measurable

theorem many_joint {P : Type} [MeasurableSpace P] {U : Q → P → ℝ}
    (h : Measurable (Function.uncurry U)) (m : ℕ) :
    Measurable (Function.uncurry (fun z => many (k:=m) (U z))) := by
  change Measurable (fun z : Q × (Fin m → P) => ∑ i, U z.1 (z.2 i))
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact h.comp (f:=fun z : Q × (Fin m → P) => (z.1,z.2 i))
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem power_observable (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    {T : PowerDraw n → (Fin m → History n) → ℝ}
    (hm : Measurable (Function.uncurry T)) {C : PowerDraw n → ℝ}
    (j : Integrable C (powerLaw n))
    (d : ∀ᵐ z ∂powerLaw n, Tame (T z) ∧ ∀ x, |T z x| ≤ C z) :
    Integrable (fun z => ∫ x, T z x ∂iidPaths (reweight μ (commonTilt β γ a z)) m) (powerLaw n) := by
  let V := fun z : PowerDraw n => many (k:=m) (commonTilt β γ a z)
  have v : Measurable (Function.uncurry V) := many_joint (power_joint_score n β γ a) m
  have r : ∀ᵐ z ∂powerLaw n, Tame (commonTilt β γ a z) :=
    (common_average hn).1.mono fun z t => ⟨common_meas β γ a z,_,fun p => (common_price hn a ha z t β γ p).2⟩
  have b : Integrable (fun z => expoE (iidPaths μ m) (V z) (T z)) (powerLaw n) := by
    refine j.mono' (expo_observable (iidPaths μ m) v hm).aestronglyMeasurable ?_
    filter_upwards [r,d] with z u w
    rw [Real.norm_eq_abs]
    exact expo_bound (many_tame m u) w.1 w.2
  apply b.congr
  filter_upwards [r] with z h
  rw [iid_tilt h,reweight_int (many_tame m h)]
  rfl

-- REPORTS
end SK
end
end
#check SK.power_joint_score
#print axioms SK.power_joint_score
#check SK.expo_observable
#print axioms SK.expo_observable
#check SK.many_joint
#print axioms SK.many_joint
#check SK.power_observable
#print axioms SK.power_observable
