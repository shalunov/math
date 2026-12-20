module
public import SKScoreAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

def livePotential (β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (z : Combined n) :=
  gScore (tiltedBase β X (commonTilt β γ a z.2)) (scaledSite β) 1 (renorm 1) z.1

def livePaths (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (z : Combined n) :=
  commonBath Γ β γ X a z.1 z.2

theorem live_meas (n : ℕ) (β γ : ℝ) (X : Kern) (a : ℕ → ℝ) :
    Measurable (Function.uncurry (livePotential (n:=n) β γ X a)) := by
  let P := Combined n × History n
  have b := (score_joint (local_tilt_tame β X n) (scaled_tame β) 1 (renorm 1)).comp
    (f:=fun z : P => (z.1.1,z.2)) (by unfold P;fun_prop)
  have c := (power_joint_score n β γ a).comp (f:=fun z : P => (z.1.2,z.2)) (by unfold P;fun_prop)
  have j : Function.uncurry (livePotential (n:=n) β γ X a) =
      fun z : P => gScore (localMark β X) (scaledSite β) 1 (renorm 1) z.1.1 z.2 +
      commonTilt β γ a z.1.2 z.2 := by
    funext z
    simp only [Function.uncurry,livePotential,gScore,tiltedBase]
    ring
  rw [j]
  exact b.add c

theorem live_ae (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (γ : ℝ)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) :
    ∀ᵐ z ∂combinedLaw n, IsProbabilityMeasure (livePaths Γ β γ X a z) ∧
      ∀ g : History n → ℝ, (∫ p, g p ∂livePaths Γ β γ X a z) =
        expoE (freeLoops n Γ β) (livePotential β γ X a z) g := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=disorder n)).ae
    (common_average hn).1] with z r
  have := cavity_prob hg hb X z.1
  have := free_prob hg hb n
  have v := vary_tame hn β γ ha r 0 (a 0)
  rw [Function.update_eq_self] at v
  refine ⟨reweight_prob _ v,fun f => ?_⟩
  unfold livePaths commonBath livePotential
  rw [← live_integral hg hb hn X v z.1,reweight_int
    (score_tame (tiltedBase_tame v β X) (scaled_tame β) _ _ _)]
  rfl

theorem live_observable (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (γ : ℝ)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) {f : Combined n → History n → ℝ}
    (m : Measurable (Function.uncurry f)) :
    AEStronglyMeasurable (fun z => ∫ p, f z p ∂livePaths Γ β γ X a z) (combinedLaw n) := by
  have := free_prob hg hb n
  refine (expo_observable (freeLoops n Γ β) (live_meas n β γ X a) m).aestronglyMeasurable.congr ?_
  filter_upwards [live_ae hg hb hn γ ha X] with z j
  exact (j.2 _).symm

def actualSource (β : ℝ) (k : ℕ) (z : Combined n) := tensorSource β (z.2 k)

theorem actual_meas (β : ℝ) (k n : ℕ) :
    Measurable (Function.uncurry (actualSource (n:=n) β k)) := by
  unfold Function.uncurry actualSource tensorSource tensorForm multiCoeff
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ (by fun_prop)
  exact Finset.measurable_fun_prod _ fun j _ =>
    ((mean_tame β (i j)).1.comp measurable_snd).div_const _

-- REPORTS
end SK
end
end
#check SK.live_meas
#print axioms SK.live_meas
#check SK.live_ae
#print axioms SK.live_ae
#check SK.live_observable
#print axioms SK.live_observable
#check SK.actual_meas
#print axioms SK.actual_meas
