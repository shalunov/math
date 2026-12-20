module
public import SKPowerChange

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι κ : Type} [MeasurableSpace P] [Fintype ι] [Fintype κ]
variable {μ : Measure P} [IsProbabilityMeasure μ]
variable {b d : P → ℝ} {F : ι → P → ℝ} {G : κ → P → ℝ} {C : ℝ}

theorem log_expo_lip (u : Tame b) (v : Tame d) (h : ∀ p, |b p-d p| ≤ C) :
    |Real.log (expoZ μ b) - Real.log (expoZ μ d)| ≤ C := by
  have := reweight_prob μ v
  have e := relative_expo (μ:=μ) v (tame_sub u v)
  simp only [add_sub_cancel] at e
  rw [e,add_sub_cancel_left]
  exact log_expo_bound (tame_sub u v) h

theorem wick_budget (h : Tame b) (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i))
    (c : 0 ≤ C) (r : ∀ p q, ∑ i, G i p * G i q ≤ (∑ i, F i p * F i q) + C) :
    wickValue μ b F - C/2 ≤ wickValue μ b G := by
  let H := Sum.elim F (fun _ : Unit => fun _ : P => Real.sqrt C)
  have u (i) : Tame (H i) := by cases i;exact k _;exact tame_const _
  rw [← Real.sq_sqrt c,← last_charge h k]
  apply wick_compare h u l
  intro p q
  simpa [H,Fintype.sum_sum_type,Real.mul_self_sqrt c] using r p q

def selfHalf (F : ι → P → ℝ) (p : P) := (∑ i, F i p * F i p)/2

theorem half_tame (k : ∀ i, Tame (F i)) : Tame (selfHalf F) := by
  rw [show selfHalf F = fun p => (∑ i, F i p * F i p)*(2:ℝ)⁻¹ from by funext p;rw [selfHalf,div_eq_mul_inv]]
  exact tame_mul (tame_sum (F:=fun i p => F i p*F i p)
    fun i => tame_mul (k i) (k i)) (tame_const _)

theorem bare_wick (μ : Measure P) (F : ι → P → ℝ) :
    gValue μ (fun _ => 0) F 1 0 = wickValue μ (selfHalf F) F := by
  have e (g : ι → ℝ) : gScore (fun _ => 0) F 1 0 g = gScore (selfHalf F) F 1 (renorm 1) g := by
    funext p
    simp only [gScore,selfHalf,renorm,Pi.one_apply,Pi.zero_apply,one_mul,zero_mul,
      add_zero,zero_add,sum_add_distrib,← Finset.mul_sum]
    ring
  simp only [wickValue,gValue,gLog,e]

-- REPORTS
end SK
end
end
#check SK.log_expo_lip
#print axioms SK.log_expo_lip
#check SK.wick_budget
#print axioms SK.wick_budget
#check SK.half_tame
#print axioms SK.half_tame
#check SK.bare_wick
#print axioms SK.bare_wick
