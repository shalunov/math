module
public import SKRGaussianSecant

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

variable {l : ℕ} {J : Sample n}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {θ : ℝ}
variable {A : ι → Fin l → ℝ} {B : κ → Fin l → ℝ} {U V : Fin l → ℝ}

def rawGram (A : ι → Fin l → ℝ) : CovPanel l := fun z => rowDot A z.1 z.2

theorem gram_bound (A : ι → Fin l → ℝ) (B : κ → Fin l → ℝ) (p q : Fin l) :
    |rowDot A p q - rowDot B p q| ≤ dist (rawGram A) (rawGram B) := by
  simpa only [Real.dist_eq,rawGram] using dist_le_pi_dist (rawGram A) (rawGram B) (p,q)

theorem price_forward [NeZero l] (A : ι → Fin l → ℝ) (B : κ → Fin l → ℝ)
    (U V : Fin l → ℝ) (t : 0 ≤ θ) :
    responsePrice A U θ - responsePrice B V θ ≤
      dist (rawGram A) (rawGram B) + θ * dist U V := by
  let D := dist (rawGram A) (rawGram B)
  let f := fun p => selfHalf A p + θ * U p
  let g := fun p => selfHalf B p + θ * V p
  have q := wick_budget (μ:=flat l) (finite_tame f) (fun i => finite_tame (A i))
    (fun i => finite_tame (B i)) (C:=D) dist_nonneg
    (fun i j => by
      change rowDot B i j ≤ rowDot A i j + dist (rawGram A) (rawGram B)
      linarith [(abs_le.mp (gram_bound A B i j)).1])
  have k := wick_lip (μ:=flat l) (finite_tame f) (finite_tame g) (fun i => finite_tame (B i))
    (C:=D/2 + θ * dist U V) (fun p => by
      dsimp only [f,g,selfHalf]
      rw [add_sub_add_comm,← sub_div,← mul_sub]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact div_le_div_of_nonneg_right (gram_bound A B p p) (by norm_num)
      · rw [abs_mul,abs_of_nonneg t]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist U V p) t)
  change wickValue (flat l) f A - wickValue (flat l) g B ≤ D + θ * dist U V
  linarith [(abs_le.mp k).2]

theorem normalized_comparison [NeZero l] (A : ι → Fin l → ℝ) (B : κ → Fin l → ℝ)
    (h : ∀ p, |U p| ≤ 1) (k : ∀ p, |V p| ≤ 1) (t : 0 ≤ θ) :
    θ * (responseAverage A U - responseAverage B V) ≤
      2*dist (rawGram A) (rawGram B) + θ * dist U V + θ^2/2 := by
  have p := price_forward B A V U (le_refl (0:ℝ))
  rw [dist_comm (rawGram B),zero_mul,add_zero] at p
  linarith [price_forward A B U V t,(response_secant A h θ).1,(response_secant B k θ).2]

theorem normalized_control [NeZero l] (A : ι → Fin l → ℝ) (B : κ → Fin l → ℝ)
    (h : ∀ p, |U p| ≤ 1) (k : ∀ p, |V p| ≤ 1) :
    responseAverage A U - responseAverage B V ≤
      dist U V + 2 * Real.sqrt (dist (rawGram A) (rawGram B)) := by
  by_contra! e
  let x := responseAverage A U - responseAverage B V - dist U V
  have r : 2 * Real.sqrt (dist (rawGram A) (rawGram B)) < x := by unfold x; linarith
  have z := pow_lt_pow_left₀ r (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,Real.sq_sqrt dist_nonneg] at z
  have s := normalized_comparison A B h k (show 0 ≤ x from le_trans (by positivity) r.le)
  unfold x at z s
  linarith

-- REPORTS
end SK
end
end
#check SK.gram_bound
#print axioms SK.gram_bound
#check SK.price_forward
#print axioms SK.price_forward
#check SK.normalized_comparison
#print axioms SK.normalized_comparison
#check SK.normalized_control
#print axioms SK.normalized_control
