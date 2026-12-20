module
public import SKArraySpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}

open scoped ProbabilityTheory

theorem weight_meas {P Z : Type} [MeasurableSpace P] [MeasurableSpace Z]
    (μ : Measure P) [IsProbabilityMeasure μ] {F : Z → P → ℝ}
    (m : Measurable (Function.uncurry F)) :
    Measurable (fun z => reweight μ (F z)) := by
  refine Measure.measurable_of_measurable_coe _ ?_
  intro s t
  have i : Measurable (fun z => expoZ μ (F z)) :=
    m.exp.stronglyMeasurable.integral_prod_right.measurable
  simp only [reweight,Measure.smul_apply,smul_eq_mul,withDensity_apply _ t]
  exact i.inv.ennreal_ofReal.mul
    (Measurable.lintegral_prod_right' (ν:=μ.restrict s) m.exp.ennreal_ofReal)

def replicaDraw (hg : 0 ≤ Γ) (hb : 0 < β) (n m : ℕ)
    (γ : ℝ) (X : Kern) (a : ℕ → ℝ) : Kernel (Combined n) (Fin m → History n) :=
  letI := free_prob hg hb n
  ⟨fun z => reweight (iidPaths (freeLoops n Γ β) m) (many (livePotential β γ X a z)),
    weight_meas _ (many_joint (live_meas n β γ X a) m)⟩

theorem draw_iid (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (m : ℕ) :
    ∀ᵐ z ∂combinedLaw n, replicaDraw hg hb n m γ X a z = iidPaths (livePaths Γ β γ X a z) m := by
  have := free_prob hg hb n
  filter_upwards [live_tilt hg hb hn ha γ X] with z h
  rw [h.2,iid_tilt h.1]
  rfl

def replicaMixture (hg : 0 ≤ Γ) (hb : 0 < β) (n m : ℕ)
    (γ : ℝ) (X : Kern) (a : ℕ → ℝ) :=
  (combinedLaw n).bind (replicaDraw hg hb n m γ X a)

theorem mix_prob (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (m : ℕ) :
    IsProbabilityMeasure (replicaMixture hg hb n m γ X a) := by
  constructor
  rw [replicaMixture,Measure.bind_apply MeasurableSet.univ (Kernel.measurable _).aemeasurable]
  refine (lintegral_congr_ae (g:=fun _ => 1) ?_).trans (by simp)
  filter_upwards [draw_iid hg hb hn ha γ X m,live_ae hg hb hn γ ha X] with z q w
  have := w.1
  rw [q,measure_univ]

theorem mix_integral (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) {T : (Fin m → History n) → ℝ} (w : Tame T) :
    (∫ x, T x ∂replicaMixture hg hb n m γ X a) = testAvg Γ β γ X a T := by
  have := mix_prob hg hb hn ha γ X m
  have t := tame_int (μ:=replicaMixture hg hb n m γ X a) w
  unfold replicaMixture at t ⊢
  rw [Measure.comp_eq_comp_const_apply] at t ⊢
  rw [Kernel.integral_comp t,Kernel.const_apply]
  apply integral_congr_ae
  filter_upwards [draw_iid hg hb hn ha γ X m] with z q
  rw [q]
  rfl

-- REPORTS
end SK
end
end
#check SK.weight_meas
#print axioms SK.weight_meas
#check SK.draw_iid
#print axioms SK.draw_iid
#check SK.mix_prob
#print axioms SK.mix_prob
#check SK.mix_integral
#print axioms SK.mix_integral
