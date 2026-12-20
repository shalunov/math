module
public import SKFPhysicalBath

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


theorem circle_row (c : Continuous F)
    (l : ∀ x ∈ Set.Icc (0:ℝ) 1, F (1-x) = F x) (u : ℝ) (h : u ∈ Set.Icc (0:ℝ) 1) :
    (∫ v, F |u-v| ∂clock) = ∫ x in (0:ℝ)..1, F x := by
  have p : Continuous (fun v => F |u-v|) := by fun_prop
  have a : (∫ v in (0:ℝ)..u, F |u-v|) = ∫ v in (0:ℝ)..u, F (u-v) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h.1] at hx
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
  have b : (∫ v in u..(1:ℝ), F |u-v|) = ∫ v in u..(1:ℝ), F (v-u) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h.2] at hx
    dsimp only
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have e : (∫ v in (0:ℝ)..u, F v) = ∫ v in (0:ℝ)..u, F (1-v) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h.1] at hx
    exact (l _ ⟨hx.1,hx.2.trans h.2⟩).symm
  rw [clock,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (p.intervalIntegrable 0 u)
      (p.intervalIntegrable u 1),a,b,intervalIntegral.integral_comp_sub_left F,
    intervalIntegral.integral_comp_sub_right F,sub_self,sub_zero,e,
    intervalIntegral.integral_comp_sub_left F,sub_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable ..) (c.intervalIntegrable ..)]

theorem circle_mass (hb : 0 < β) (c : Continuous F) (l : ∀ t ∈ Set.Icc 0 β, F (β-t) = F t) :
    (∫ t in (0:ℝ)..β, F t) = β*(∫ y : ℝ×ℝ, F |β*y.1-β*y.2| ∂clock2) := by
  let g := fun x => F (β*x)
  have j : Continuous g := by unfold g;fun_prop
  have i : Integrable (fun y : ℝ×ℝ => F |β*y.1-β*y.2|) clock2 := by
    have m : Continuous (fun y : ℝ×ℝ => F |β*y.1-β*y.2|) := by fun_prop
    unfold clock2 clock
    rw [Measure.prod_restrict]
    exact (m.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have a (u v) : F |β*u-β*v| = g |u-v| := by
    rw [← mul_sub,abs_mul,abs_of_pos hb]
  have b (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : g (1-x) = g x := by
    unfold g
    rw [mul_sub,mul_one]
    exact l _ ⟨mul_nonneg hb.le h.1,mul_le_of_le_one_right hb.le h.2⟩
  have h : ∀ᵐ u ∂clock, u ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ e => Ioc_subset_Icc_self e
  rw [integral_prod _ i]
  simp_rw [a]
  rw [integral_congr_ae (h.mono fun u e => circle_row j b u e),integral_const,probReal_univ,one_smul]
  simpa only [mul_zero,mul_one,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) F β).symm

theorem residual_mass (hg : 0 ≤ Γ) (hb : 0 < β) {w₀ : GridSpace β}
    (j : GridGood Γ hb w₀) (d : unitProfile Γ hb w₀ =ᵐ[clock2] D) (q : ℝ) :
    (∫ t in (0:ℝ)..β, profile Γ hb w₀ t - q) = β*(inner ℝ (probeMark hb 0) D - q) := by
  rw [circle_mass (F:=fun t => profile Γ hb w₀ t - q) hb ((profile_cont hg hb w₀).sub continuous_const)
    (fun _ h => congrArg (· - q) (profile_symm hg j h)),residual_mass_test hb d]
-- REPORTS
end SK
end
end
#check SK.circle_row
#print axioms SK.circle_row
#check SK.circle_mass
#print axioms SK.circle_mass
#check SK.residual_mass
#print axioms SK.residual_mass
