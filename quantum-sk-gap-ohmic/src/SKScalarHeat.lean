module
public import SKCoarseValue

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

def spinExp (β : ℝ) (X : Kern) (q u : ℝ) (p : History 1) :=
  u*timeMean β 0 p + inner ℝ X (Qblock β p) - β^2*q/2 * timeMean β 0 p^2

theorem spin_bounded (β : ℝ) (X : Kern) (q u : ℝ) : Tame (spinExp β X q u) := by
  have d : Tame (fun p : History 1 => inner ℝ X (Qblock β p)) := by
    have g := local_tilt_tame β X 1
    unfold localMark at g
    simpa using g
  exact tame_sub (tame_add (tame_mul (tame_const _) (mean_tame β 0)) d)
    (tame_mul (tame_const _) (tame_sq (mean_tame β 0)))

theorem terminal_zero (Γ β : ℝ) (X : Kern) : terminalLog Γ β X 0 0 = ringFree Γ β X := by
  unfold terminalLog ringFree localMark
  simp

theorem spin_heat (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (a b u r : ℝ)
    (v : r^2 = β^2*(b-a)) :
    massStep 1 r (terminalLog Γ β X b) u = terminalLog Γ β X a u := by
  have := free_prob hg hb 1
  let f := fun z : Unit → ℝ => spinExp β X b (u+r*z ())
  have d : Measurable (Function.uncurry f) := by
    have m : Measurable (fun z : (Unit → ℝ) × History 1 => timeMean β 0 z.2) :=
      (mean_tame β 0).1.comp measurable_snd
    have v : Measurable (fun z : (Unit → ℝ) × History 1 => inner ℝ X (Qblock β z.2)) :=
      (test_meas _ _ _).comp measurable_snd
    unfold Function.uncurry f spinExp
    fun_prop
  have e (p) : (∫ z, Real.exp (f z p) ∂white Unit) = Real.exp (spinExp β X a u p) := by
    have j (z : Unit → ℝ) : f z p =
        (∑ i : Unit, r*timeMean β 0 p*z i)+spinExp β X b u p := by
      simp [f,spinExp];ring
    simp_rw [j]
    rw [white_laplace (fun _ : Unit => r*timeMean β 0 p),Fintype.sum_unique,mul_pow,v]
    congr 1
    unfold spinExp
    ring
  have h := exp_swap (μ:=freeLoops 1 Γ β) d (spin_bounded β X a u) e
  have g (z : Unit → ℝ) : Real.exp (1 * terminalLog Γ β X b (u+r*z ())) =
      expoZ (freeLoops 1 Γ β) (f z) := by
    rw [one_mul]
    exact Real.exp_log (expo_pos (spin_bounded _ _ _ _))
  rw [massStep,if_neg one_ne_zero,div_one]
  simp_rw [g]
  exact congrArg Real.log h.2

-- REPORTS
end SK
end
end
#check SK.spin_bounded
#print axioms SK.spin_bounded
#check SK.terminal_zero
#print axioms SK.terminal_zero
#check SK.spin_heat
#print axioms SK.spin_heat
