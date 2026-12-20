module
public import SKRGramControl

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

abbrev ResponsePanel (l : ℕ) := CovPanel l × (Fin l → ℝ)

def panelCost (x y : ResponsePanel l) :=
  dist x.2 y.2 + 2*Real.sqrt (dist x.1 y.1)

theorem cost_triangle (x y z : ResponsePanel l) :
    panelCost x z ≤ panelCost x y + panelCost y z := by
  have h : Real.sqrt (dist x.1 z.1) ≤ Real.sqrt (dist x.1 y.1) + Real.sqrt (dist y.1 z.1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt dist_nonneg,add_sq,Real.sq_sqrt dist_nonneg,Real.sq_sqrt dist_nonneg]
    have k := mul_nonneg (Real.sqrt_nonneg (dist x.1 y.1)) (Real.sqrt_nonneg (dist y.1 z.1))
    linarith [dist_triangle x.1 y.1 z.1]
  unfold panelCost
  linarith [dist_triangle x.2 y.2 z.2]

theorem response_bound [NeZero l] (A : ι → Fin l → ℝ) (b : ∀ p, |U p| ≤ 1) :
    |responseAverage A U| ≤ 1 := by
  rw [responseAverage,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq (by simp)
  filter_upwards with g
  rw [Real.norm_eq_abs]
  exact expo_bound (finite_tame _) (finite_tame _) b

def responseCone (x : ResponsePanel l) : Set ℝ :=
  {a | a=1 ∨ ∃ (n : ℕ) (A : Fin n → Fin l → ℝ) (U : Fin l → ℝ),
    (∀ p, |U p| ≤ 1) ∧ a=responseAverage A U + panelCost x (rawGram A,U)}

def gramReading (x : ResponsePanel l) := sInf (responseCone x)

theorem cone_low [NeZero l] (x : ResponsePanel l) : -1 ∈ lowerBounds (responseCone x) := by
  rintro a (rfl|⟨n,A,W,b,rfl⟩)
  · norm_num
  exact (abs_le.mp (response_bound A b)).1.trans
    (le_add_of_nonneg_right (by unfold panelCost; positivity))

theorem gram_reading_cap [NeZero l] (x : ResponsePanel l) : |gramReading x| ≤ 1 :=
  abs_le.mpr ⟨le_csInf ⟨1,Or.inl rfl⟩ (fun _ h => cone_low x h),
    csInf_le ⟨-1,cone_low x⟩ (Or.inl rfl)⟩

theorem gram_reading_exact [NeZero l] (A : Fin n → Fin l → ℝ) (b : ∀ p, |U p| ≤ 1) :
    gramReading (rawGram A,U) = responseAverage A U := by
  apply le_antisymm
  · apply csInf_le ⟨-1,cone_low _⟩
    right
    exact ⟨n,A,U,b,by simp [panelCost]⟩
  unfold gramReading
  refine le_csInf (s:=responseCone (rawGram A,U)) ⟨1,Or.inl rfl⟩ ?_
  rintro a (rfl|⟨m,B,W,e,rfl⟩)
  · exact (abs_le.mp (response_bound A b)).2
  exact sub_le_iff_le_add'.mp (normalized_control A B b e)

-- REPORTS
end SK
end
end
#check SK.cost_triangle
#print axioms SK.cost_triangle
#check SK.response_bound
#print axioms SK.response_bound
#check SK.cone_low
#print axioms SK.cone_low
#check SK.gram_reading_cap
#print axioms SK.gram_reading_cap
#check SK.gram_reading_exact
#print axioms SK.gram_reading_exact
