module
public import SKPowerSlope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {z : PowerDraw n}

theorem slope_fundamental (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n)
    (r : Summable (fun j => randomBill j z)) (k : ℕ) :
    let B := fun u => commonBath Γ β γ X (Function.update a k u) J z
    IntervalIntegrable (fun u => sourceBend β γ k z (B u)) volume 1 2 ∧
    (∫ u in (1:ℝ)..2, sourceBend β γ k z (B u)) =
      sourceSlope β γ k z (B 2) - sourceSlope β γ k z (B 1) := by
  intro B
  have d (t : ℝ) := (ass_derivatives hg hb hn ha γ X J r k t).2
  have v (t : ℝ) : 0 ≤ sourceBend β γ k z (B t) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have i : IntervalIntegrable (fun t => sourceBend β γ k z (B t)) volume 1 2 :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt)).continuousOn
      (fun t _ => d t) (fun t _ => v t)
  exact ⟨i,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) i⟩

theorem thermal_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n) (k : ℕ) :
    let B := fun u => commonBath Γ β γ X (Function.update a k u) J
    let C := fun z => ∫ u in (1:ℝ)..2, sourceBend β γ k z (B u z)
    Integrable C (powerLaw n) ∧ (∫ z, C z ∂powerLaw n) ∈ Set.Icc 0 (8 * powerScale n k γ ^ 2) := by
  intro B C
  have y (t : ℝ) (p : t ∈ Set.Icc (1:ℝ) 2) (j : ℕ) : Function.update a k t j ∈ Set.Icc (1:ℝ) 2 := by
    by_cases h : j = k
    · subst j;simpa
    simp [h,ha j]
  let D := fun t z => sourceSlope β γ k z (B t z)
  have i : Integrable (D 2) (powerLaw n) :=
    (full_slope_mean hg hb hn (y 2 (by constructor <;> norm_num)) γ X J k).1
  have j : Integrable (D 1) (powerLaw n) :=
    (full_slope_mean hg hb hn (y 1 (by constructor <;> norm_num)) γ X J k).1
  have c : C =ᵐ[powerLaw n] D 2 - D 1 :=
    (common_average hn).1.mono fun z r => (slope_fundamental hg hb hn ha γ X J r k).2
  refine ⟨(i.sub j).congr c.symm,integral_nonneg fun z =>
    intervalIntegral.integral_nonneg (by norm_num)
      (fun t _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)),?_⟩
  rw [integral_congr_ae c]
  simp only [Pi.sub_apply,integral_sub i j]
  unfold D B
  have h (t : ℝ) (p : t ∈ Set.Icc (1:ℝ) 2) := abs_le.mp (full_slope_bound hg hb hn (y t p) γ X J k)
  linarith [(h 2 (by constructor <;> norm_num)).2,(h 1 (by constructor <;> norm_num)).1]

-- REPORTS
end SK
end
end
#check SK.slope_fundamental
#print axioms SK.slope_fundamental
#check SK.thermal_cost
#print axioms SK.thermal_cost
