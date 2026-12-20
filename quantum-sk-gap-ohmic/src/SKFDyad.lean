module
public import SKFPhysicalObstruction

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


def siteDyad (Γ β : ℝ) (X : Kern) (q y : ℝ) (v : ℝ × ℝ) :=
  ∫ ξ, crossQ β ξ ξ v ∂conditionalSite Γ β X q y

theorem one_dyad (β : ℝ) :
    Tame (fun v : History 1 × ℝ × ℝ => crossQ β v.1 v.1 v.2) :=
  pair_tame (r:=fun v : History 1 × ℝ × ℝ => ((v.1,v.1),v.2)) (two_clock_tame β 1)
    (by fun_prop)

theorem spin_joint_meas (β : ℝ) (X : Kern) (q : ℝ) :
    Measurable (Function.uncurry (spinExp β X q)) := by
  have u : Measurable (fun z : ℝ × History 1 => timeMean β 0 z.2) :=
    (mean_tame β (0:Fin 1)).1.comp measurable_snd
  exact ((measurable_fst.mul u).add ((test_meas 1 β X).comp measurable_snd)).sub
    (measurable_const.mul (u.pow_const 2))


theorem dyad_bounded {T : Type} [MeasurableSpace T] {L : ℝ → P → ℝ}
    {A : P × T → ℝ} (m : Measurable (Function.uncurry L))
    (h : ∀ y, Tame (L y)) (a : Tame A) (μ : Measure P) [IsProbabilityMeasure μ] :
    Tame (fun z : ℝ × T => expoE μ (L z.1) (fun p => A (p,z.2))) := by
  obtain ⟨B,b⟩ := a.2
  refine ⟨?_,B,fun v => expo_bound (h _) (tame_col a _) (fun p => b _)⟩
  have m₁ : Measurable (fun z : (ℝ × T) × P => (z.1.1,z.2)) := by fun_prop
  have m₂ : Measurable (fun z : (ℝ × T) × P => (z.2,z.1.2)) := by fun_prop
  have j := (m.comp m₁).exp
  have k := j.mul (a.1.comp m₂)
  exact (k.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable.div
    (j.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem site_dyad_tame (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    Tame (Function.uncurry (siteDyad Γ β X q)) := by
  have := free_prob hg hb 1
  have e (y : ℝ) (v : ℝ×ℝ) : siteDyad Γ β X q y v =
      expoE (freeLoops 1 Γ β) (spinExp β X q y) (fun ξ => crossQ β ξ ξ v) :=
    reweight_int (spin_bounded ..) _
  change Tame (fun z : ℝ × ℝ × ℝ => siteDyad Γ β X q z.1 z.2)
  simp_rw [e]
  exact dyad_bounded (spin_joint_meas β X q) (spin_bounded β X q) (one_dyad β) _

theorem dyad_swap {A : P → ℝ × ℝ → ℝ} (h : Tame (Function.uncurry A)) (J : Kern) :
    (∫ p, ∫ v, J v * A p v ∂clock2 ∂μ) = ∫ v, J v * (∫ p, A p v ∂μ) ∂clock2 := by
  obtain ⟨m,b,u⟩ := h
  have g : Integrable (Function.uncurry fun p v => J v * A p v) (μ.prod clock2) := by
    apply ((((Lp.memLp J).integrable (by norm_num)).comp_snd μ).norm.mul_const b).mono'
    · exact (((Lp.stronglyMeasurable J).comp_measurable measurable_snd).mul
        m.stronglyMeasurable).aestronglyMeasurable
    filter_upwards with z
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (u z) (abs_nonneg _)
  rw [integral_integral_swap g]
  simp_rw [integral_const_mul]
-- REPORTS
end SK
end
end
#check SK.one_dyad
#print axioms SK.one_dyad
#check SK.spin_joint_meas
#print axioms SK.spin_joint_meas
#check SK.dyad_bounded
#print axioms SK.dyad_bounded
#check SK.site_dyad_tame
#print axioms SK.site_dyad_tame
#check SK.dyad_swap
#print axioms SK.dyad_swap
