module
public import SKFullReplicaParts

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}

theorem line_diff (h : Tame b) (v : Tame f) (d : ℝ) (t : ℝ) :
    let U := fun (u : ℝ) (p : P) => b p + d * u * f p
    let A := fun u => ∫ p, f p ∂reweight μ (U u)
    HasDerivAt (fun u => Real.log (expoZ μ (U u))) (d * A t) t ∧
    HasDerivAt (fun u => d * A u)
      (d^2 * ∫ p, (f p - A t)^2 ∂reweight μ (U t)) t := by
  intro U A
  have a : LocalCap U := window_add (fixed_window h)
    (window_mul (scalar_window (show Continuous (fun u : ℝ => d*u) by fun_prop)) (fixed_window v))
  have r (u) (p : P) : HasDerivAt (fun x => U x p) (d * f p) u := by
    simpa only [mul_one] using ((((hasDerivAt_id' u).const_mul d).mul_const (f p)).const_add (b p))
  have c := fixed_window (tame_mul (tame_const d) v)
  have q := log_expo_diff (μ:=μ) a c r t
  have s := (avg_diff (μ:=μ) a c r t v).const_mul d
  have y (u) (g : P → ℝ) : expoE μ (U u) g = ∫ p, g p ∂reweight μ (U u) :=
    (reweight_int (local_tame a u) g).symm
  rw [expo_cmul,y] at q
  refine ⟨q,?_⟩
  simp only [mul_assoc d,expo_cmul] at s
  simp only [y] at s
  have := reweight_prob μ (local_tame a t)
  let ν := reweight μ (U t)
  have z : (∫ p, (f p-A t)^2 ∂ν) = (∫ p, f p*f p ∂ν) - A t * A t := by
    simp_rw [sub_sq]
    rw [integral_add (tame_int (tame_sub (tame_sq v) (tame_mul (tame_mul (tame_const 2) v) (tame_const (A t)))))
      (integrable_const _),integral_sub (tame_int (tame_sq v)) (((tame_int v).const_mul 2).mul_const _),
      integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul]
    simp only [sq]
    unfold A ν
    ring
  rw [z]
  exact s.congr_deriv (by unfold A ν;ring)

-- REPORTS
end SK
end
end
#check SK.line_diff
#print axioms SK.line_diff
