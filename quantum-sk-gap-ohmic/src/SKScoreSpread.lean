module
public import SKCombinedObservable

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
variable {μ : Measure Q} [IsProbabilityMeasure μ] {ν : Q → Measure P} {g : Q → P → ℝ}

def spread (μ : Measure Q) (ν : Q → Measure P) (g : Q → P → ℝ) :=
  let c := ∫ z, ∫ p, g z p ∂ν z ∂μ
  ∫ z, ∫ p, |g z p - c| ∂ν z ∂μ

theorem spread_bound (h : ∀ᵐ z ∂μ, IsProbabilityMeasure (ν z))
    (j : ∀ z, Tame (g z))
    (v : AEStronglyMeasurable (fun z => ∫ p, g z p ∂ν z) μ)
    (w : ∀ c : ℝ, AEStronglyMeasurable (fun z => ∫ p, |g z p-c| ∂ν z) μ)
    {C : Q → ℝ} {b : ℝ} (i : Integrable C μ)
    (r : ∀ᵐ z ∂μ, (∫ p, |g z p-b| ∂ν z) ≤ C z) :
    let U := fun z => ∫ p, g z p ∂ν z
    Integrable U μ ∧ Integrable (fun z => ∫ p, |g z p-∫ y,U y ∂μ| ∂ν z) μ ∧
      spread μ ν g ≤ 2 * ∫ z, C z ∂μ := by
  intro U
  have a : ∀ᵐ z ∂μ, |U z-b| ≤ C z := by
    filter_upwards [h,r] with z y t
    have l := (abs_integral_le_integral_abs (f:=fun p => g z p - b) (μ:=ν z)).trans t
    rw [integral_sub (tame_int (j z)) (integrable_const _),integral_const,probReal_univ,one_smul] at l
    exact l
  have m : Integrable (fun z => U z-b) μ := i.mono' (v.sub aestronglyMeasurable_const)
    (a.mono fun z t => by rw [Real.norm_eq_abs];exact t)
  have u : Integrable U μ := by simpa only [Pi.add_def,sub_add_cancel] using m.add (integrable_const b)
  let c := ∫ z, U z ∂μ
  have q : |c-b| ≤ ∫ z, C z ∂μ := by
    have e := (abs_integral_le_integral_abs (f:=fun z => U z-b)).trans (integral_mono_ae m.abs i a)
    rw [integral_sub u (integrable_const _),integral_const,probReal_univ,one_smul] at e
    exact e
  let V := fun z => ∫ p, |g z p-c| ∂ν z
  have l : ∀ᵐ z ∂μ, V z ≤ C z + |c-b| := by
    filter_upwards [h,r] with z y t
    have f := integral_mono (tame_int (μ:=ν z) (tame_sub (j z) (tame_const c))).abs
      ((tame_int (tame_sub (j z) (tame_const b))).abs.add (integrable_const |b-c|))
      (fun p => abs_sub_le (g z p) b c)
    erw [integral_add (tame_int (tame_sub (j z) (tame_const b))).abs (integrable_const _),
      integral_const,probReal_univ,one_smul,abs_sub_comm b] at f
    exact f.trans (add_le_add t le_rfl)
  have e : Integrable V μ := (i.add (integrable_const |c-b|)).mono' (w c) (by
    filter_upwards [l] with z t
    rw [Real.norm_of_nonneg (show 0 ≤ V z from integral_nonneg fun p => abs_nonneg _)]
    exact t)
  refine ⟨u,e,?_⟩
  have t := integral_mono_ae e (i.add (integrable_const |c-b|)) l
  erw [integral_add i (integrable_const _),integral_const,probReal_univ,one_smul] at t
  change (∫ z, V z ∂μ) ≤ _
  linarith

-- REPORTS
end SK
end
end
#check SK.spread_bound
#print axioms SK.spread_bound
