module
public import SKSelectedScores

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem live_tilt (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) :
    ∀ᵐ z ∂combinedLaw n, Tame (livePotential β γ X a z) ∧
    livePaths Γ β γ X a z = reweight (freeLoops n Γ β) (livePotential β γ X a z) := by
  have := free_prob hg hb n
  filter_upwards [live_ae hg hb hn γ ha X,(Measure.quasiMeasurePreserving_snd (μ:=disorder n)).ae
    (common_average hn).1] with z b r
  have := b.1
  have v := vary_tame hn β γ ha r 0 (a 0)
  rw [Function.update_eq_self] at v
  have t : Tame (livePotential β γ X a z) :=
    score_tame (tiltedBase_tame v β X) (scaled_tame β) _ _ _
  have := reweight_prob (freeLoops n Γ β) t
  refine ⟨t,?_⟩
  ext S ms
  rw [← ofReal_measureReal,← ofReal_measureReal (μ:=reweight _ _)]
  congr 1
  have w := b.2 (S.indicator (fun _ => (1:ℝ)))
  rw [expoE,← reweight_int t,integral_indicator ms,integral_indicator ms,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at w
  exact w

theorem sample_integrable (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    {T : Combined n → (Fin m → History n) → ℝ}
    (hm : Measurable (Function.uncurry T)) {C : Combined n → ℝ}
    (j : Integrable C (combinedLaw n))
    (d : ∀ z, Tame (T z) ∧ ∀ x, |T z x| ≤ C z) :
    Integrable (fun z => ∫ x, T z x ∂iidPaths (livePaths Γ β γ X a z) m) (combinedLaw n) := by
  have := free_prob hg hb n
  let V := fun z : Combined n => many (k:=m) (livePotential β γ X a z)
  have v : Measurable (Function.uncurry V) := many_joint (live_meas n β γ X a) m
  have b : Integrable (fun z => expoE (iidPaths (freeLoops n Γ β) m) (V z) (T z)) (combinedLaw n) := by
    refine j.mono' (expo_observable _ v hm).aestronglyMeasurable ?_
    filter_upwards [live_tilt hg hb hn ha γ X] with z u
    rw [Real.norm_eq_abs]
    exact expo_bound (many_tame m u.1) (d z).1 (d z).2
  apply b.congr
  filter_upwards [live_tilt hg hb hn ha γ X] with z h
  rw [h.2,iid_tilt h.1,reweight_int (many_tame m h.1)]
  rfl

-- REPORTS
end SK
end
end
#check SK.live_tilt
#print axioms SK.live_tilt
#check SK.sample_integrable
#print axioms SK.sample_integrable
