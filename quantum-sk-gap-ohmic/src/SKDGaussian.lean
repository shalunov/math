module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKDGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {ω : Measure GramPoint} [IsProbabilityMeasure ω] {Y : P → GramPoint → ℝ}
variable {b c : GramPoint}


def scaledNormal (β r : ℝ) := gaussianReal 0 ⟨β^2*r^2,by positivity⟩

def admissiblePoint (hb : 0 < β) (b : GramPoint) :=
  ‖b.1‖ ≤ 1 ∧ ‖b.2‖ ≤ 1 ∧ positiveClock (b.2 - gramRadius b • probeMark hb 0)

def fieldMarginals (hb : 0 < β) (ω : Measure GramPoint) (μ : Measure P) (Y : P → GramPoint → ℝ) :=
  Measurable (Function.uncurry Y) ∧
  (∀ᵐ b ∂ω, admissiblePoint hb b ∧
    μ.map (fun g => Y g b) = scaledNormal β ‖b.1‖) ∧
  ∀ᵐ b ∂ω, ∀ᵐ c ∂ω, μ.map (fun g => Y g b - Y g c) = scaledNormal β (dist b.1 c.1)

def rowW (Γ : ℝ) (hb : 0 < β) (Y : P → GramPoint → ℝ) (g : P) (b : GramPoint) :=
  cavityW Γ hb b.2 (gramRadius b) (Y g b)

def incCost (Y : P → GramPoint → ℝ) (g : P) (b c : GramPoint) :=
  min 1 |Y g b - Y g c|

omit [MeasurableSpace P] in
theorem cost_bound (Y : P → GramPoint → ℝ) (g : P) (b c : GramPoint) :
    incCost Y g b c ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩

theorem rowW_meas (hg : 0 ≤ Γ) (hb : 0 < β) (h : Measurable (Function.uncurry Y)) :
    Measurable (Function.uncurry (rowW Γ hb Y)) :=
  (fieldW_cont hg hb).measurable.comp ((measurable_snd.comp measurable_snd).prodMk
    ((((measurable_fst.comp measurable_snd).norm).pow_const 2).prodMk h))

omit [MeasurableSpace P] in
theorem rowW_pos (hg : 0 ≤ Γ) (hb : 0 < β) (Y : P → GramPoint → ℝ) (g : P) (b : GramPoint) :
    0 < rowW Γ hb Y g b := by
  have := free_prob hg hb 1
  exact expo_pos (spin_bounded ..)

omit [IsProbabilityMeasure μ] in
theorem normal_laplace_scaled {r t : ℝ} (k : Measurable f) (h : μ.map f = scaledNormal β r) (v : |r*t| ≤ 4) :
    Integrable (fun g => Real.exp (t * |f g|)) μ ∧
    (∫ g, Real.exp (t * |f g|) ∂μ) ≤ 2 * Real.exp (8 * β^2) := by
  have e (s : ℝ) : (∫ g, Real.exp (s * f g) ∂μ) = Real.exp (β^2 * (r*s)^2/2) := by
    have a := mgf_gaussianReal (μ:=0) (v:=⟨β^2*r^2,by positivity⟩) ⟨k.aemeasurable, h⟩ s
    rw [mgf] at a
    refine a.trans ?_
    congr 1
    change 0*s+β^2*r^2*s^2/2 = _
    ring
  have a (s : ℝ) : Integrable (fun g => Real.exp (s*f g)) μ := by
    by_contra u
    exact (Real.exp_pos _).ne' ((e s).symm.trans (integral_undef u))
  have j := (a t).add (a (-t))
  have b (g : P) : Real.exp (t*|f g|) ≤ Real.exp (t*f g) + Real.exp (-t*f g) := by
    cases le_total 0 (f g) with
    | inl u => rw [abs_of_nonneg u]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    | inr u => rw [abs_of_nonpos u,mul_neg,neg_mul];exact le_add_of_nonneg_left (Real.exp_pos _).le
  have i : Integrable (fun g => Real.exp (t*|f g|)) μ :=
    j.mono' (aemeasurable_const.mul k.aemeasurable.abs).exp.aestronglyMeasurable
      (.of_forall fun g => by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact b g)
  refine ⟨i,(integral_mono i j b).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (a t) (a (-t)),e,e,mul_neg,neg_sq,← two_mul]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have l : (r*t)^2 ≤ 16 := by nlinarith [sq_abs (r*t),abs_nonneg (r*t)]
  nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg β)]

-- REPORTS
end SK
end
end
#check SK.cost_bound
#print axioms SK.cost_bound
#check SK.rowW_meas
#print axioms SK.rowW_meas
#check SK.rowW_pos
#print axioms SK.rowW_pos
#check SK.normal_laplace_scaled
#print axioms SK.normal_laplace_scaled
