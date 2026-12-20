module
public import SKRBatchLimit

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

theorem raw_secant {b : P → ℝ} (h : Tame b) (k : Tame f)
    (v : ∀ p, |f p| ≤ 1) (θ : ℝ) :
    let t := Real.log (expoZ μ (fun p => b p + θ*f p)) - Real.log (expoZ μ b)
    θ * expoE μ b f ≤ t ∧ t ≤ θ * expoE μ b f + θ^2/2 := by
  have := reweight_prob μ h
  have u := tame_mul (P:=P) (tame_const θ) k
  have j := exp_center_le (μ:=reweight μ b) (tame_int u) (tame_int (tame_exp u))
  have r := clone_test_hoeffding (μ:=reweight μ b) k.1.aemeasurable
    (Eventually.of_forall (fun p => abs_le.mp (v p))) θ
  have m : (∫ p, f p ∂reweight μ b) = expoE μ b f := reweight_int h _
  dsimp only
  rw [relative_expo h u,add_sub_cancel_left]
  rw [integral_const_mul,m] at j
  rw [m] at r
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log (expo_pos u)]
    exact j
  · rw [← Real.exp_le_exp, Real.exp_log (expo_pos u)]
    exact r

def responsePrice (A : ι → Fin l → ℝ) (U : Fin l → ℝ) (θ : ℝ) :=
  wickValue (flat l) (fun p => selfHalf A p + θ*U p) A

def responseAverage (A : ι → Fin l → ℝ) (U : Fin l → ℝ) :=
  ∫ g, gAvg (flat l) (selfHalf A) A 1 (renorm 1) U g ∂white ι

theorem response_secant [NeZero l] (A : ι → Fin l → ℝ) (b : ∀ p, |U p| ≤ 1) (θ : ℝ) :
    let t := responsePrice A U θ - responsePrice A U 0
    θ * responseAverage A U ≤ t ∧ t ≤ θ * responseAverage A U + θ^2/2 := by
  let W := fun p => selfHalf A p + θ*U p
  let ν := flat l
  have a (i) : Tame (A i) := finite_tame _
  have p := g_log_int (μ:=ν) (finite_tame W) a 1 (renorm 1)
  have q := g_log_int (μ:=ν) (finite_tame (selfHalf A)) a 1 (renorm 1)
  have j := (tame_int (μ:=white ι) (g_avg_tame (μ:=ν)
    (finite_tame (selfHalf A)) a 1 (renorm 1) (finite_tame U))).const_mul θ
  have e (g : ι → ℝ) :
      let t := gLog ν W A 1 (renorm 1) g - gLog ν (selfHalf A) A 1 (renorm 1) g
      let r := θ*gAvg ν (selfHalf A) A 1 (renorm 1) U g
      r ≤ t ∧ t ≤ r + θ^2/2 := by
    have m : gScore W A 1 (renorm 1) g =
        fun z => gScore (selfHalf A) A 1 (renorm 1) g z + θ*U z := by
      funext z
      rw [gScore,gScore]
      exact add_right_comm _ _ _
    dsimp only [gLog,gAvg]
    rw [m]
    exact raw_secant (finite_tame _) (finite_tame _) b θ
  have u := integral_mono j (p.sub q) (fun g => (e g).1)
  have v := integral_mono (p.sub q) (j.add (integrable_const (θ^2/2))) (fun g => (e g).2)
  simp only [Pi.add_apply,Pi.sub_apply,integral_add j (integrable_const _),integral_sub p q,
    integral_const_mul,integral_const,probReal_univ,one_smul] at u v
  simp only [responsePrice,zero_mul,add_zero]
  exact ⟨u,v⟩

-- REPORTS
end SK
end
end
#check SK.raw_secant
#print axioms SK.raw_secant
#check SK.response_secant
#print axioms SK.response_secant
