module
public import SKDGaussian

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


theorem triple_exp_bound (x y z : ℝ) :
    Real.exp (x+y+z) ≤ Real.exp (3*x) + Real.exp (3*y) + Real.exp (3*z) := by
  have v : x+y+z ≤ 3*max x (max y z) := by
    linarith [le_max_left x (max y z), (le_max_left y z).trans (le_max_right x (max y z)),
      (le_max_right y z).trans (le_max_right x (max y z))]
  apply (Real.exp_le_exp.mpr v).trans
  rcases le_total x (max y z) with h|h
  · rw [max_eq_right h]
    rcases le_total y z with k|k
    · rw [max_eq_right k];exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left k]; exact (le_add_of_nonneg_left (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [max_eq_left h]
  exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

def pairCharge (Γ : ℝ) (hb : 0 < β) (Y : P → GramPoint → ℝ)
    (g : P) (b c : GramPoint) :=
  rowW Γ hb Y g b * (rowW Γ hb Y g c * incCost Y g b c)

omit [MeasurableSpace P] in
theorem charge_nonneg (hg : 0 ≤ Γ) (hb : 0 < β) (Y : P → GramPoint → ℝ)
    (g : P) (b c : GramPoint) : 0 ≤ pairCharge Γ hb Y g b c :=
  mul_nonneg (rowW_pos hg hb ..).le
    (mul_nonneg (rowW_pos hg hb ..).le (cost_bound ..).1)

omit [MeasurableSpace P] in
theorem charge_bound (hg : 0 ≤ Γ) (hb : 0 < β) (Y : P → GramPoint → ℝ)
    (g : P) (u : admissiblePoint hb b) (v : admissiblePoint hb c) {ε : ℝ} (e : 0 < ε) :
    pairCharge Γ hb Y g b c ≤ ε * Real.exp (β^2) *
      (Real.exp (3 * |Y g b|) + Real.exp (3 * |Y g c|) +
        Real.exp (3/ε * |Y g b-Y g c|)) := by
  let r := |Y g b-Y g c| / ε
  have k : incCost Y g b c ≤ ε * Real.exp r := by
    refine (min_le_right _ _).trans ?_
    rw [mul_comm,← div_le_iff₀ e]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have a := cavity_weight_max hg hb u.2.1 (show 0 ≤ gramRadius b from sq_nonneg _) (Y g b)
  have d := cavity_weight_max hg hb v.2.1 (show 0 ≤ gramRadius c from sq_nonneg _) (Y g c)
  apply (mul_le_mul a (mul_le_mul d k (cost_bound ..).1 (Real.exp_pos _).le)
    (mul_nonneg (rowW_pos hg hb Y g c).le (cost_bound ..).1) (Real.exp_pos _).le).trans
  have m : 3/ε * |Y g b-Y g c| = 3*r := by unfold r; ring
  rw [m]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (triple_exp_bound |Y g b| |Y g c| r) (by positivity))
  rw [show β^2 = β^2/2+β^2/2 by ring] -- expand only the common variance term below
  simp only [Real.exp_add]
  rw [show (β^2/2+β^2/2)/2 = β^2/2 by ring]
  ring

theorem charge_meas (hg : 0 ≤ Γ) (hb : 0 < β) (v : Measurable (Function.uncurry Y)) :
    Measurable (fun z : P × GramPoint × GramPoint => pairCharge Γ hb Y z.1 z.2.1 z.2.2) := by
  have b := rowW_meas hg hb v
  let L : P × GramPoint × GramPoint → P × GramPoint := fun z => (z.1,z.2.1)
  let R : P × GramPoint × GramPoint → P × GramPoint := fun z => (z.1,z.2.2)
  have l : Measurable L := by unfold L; fun_prop
  have r : Measurable R := by unfold R; fun_prop
  exact (b.comp l).mul ((b.comp r).mul (measurable_const.min ((v.comp l).sub (v.comp r)).abs))

-- REPORTS
end SK
end
end
#check SK.triple_exp_bound
#print axioms SK.triple_exp_bound
#check SK.charge_nonneg
#print axioms SK.charge_nonneg
#check SK.charge_bound
#print axioms SK.charge_bound
#check SK.charge_meas
#print axioms SK.charge_meas
