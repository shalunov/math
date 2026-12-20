module
public import SKMTowerLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

def expoBudget (V : Fin m → ℝ) := ∫ i, Real.exp (4* |V i|) ∂flat m

variable [NeZero m]

theorem clip_exp (n : ℕ) (x : ℝ) :
    (Real.exp x - Real.exp (clipScore n x))^2 ≤
      Real.exp (-(n:ℝ))^2 * Real.exp (4* |x|) := by
  by_cases p : |x| ≤ (n:ℝ)
  · rw [clipScore,min_eq_right (abs_le.mp p).2,max_eq_right (abs_le.mp p).1,sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  have z : |Real.exp x - Real.exp (clipScore n x)| ≤ Real.exp (-(n:ℝ) + 2* |x|) := by
    have a := Real.exp_le_exp.mpr (show x ≤ -(n:ℝ)+2* |x| by linarith [le_abs_self x])
    have b := Real.exp_le_exp.mpr (show clipScore n x ≤ -(n:ℝ)+2* |x| by
      linarith [(le_abs_self _).trans (clip_le n x).1])
    exact abs_le.mpr ⟨by linarith [Real.exp_pos x],by linarith [Real.exp_pos (clipScore n x)]⟩
  refine (sq_le_sq.mpr (z.trans (le_abs_self _))).trans_eq ?_
  rw [Real.exp_add,mul_pow,← Real.exp_nat_mul (2* |x|) 2]
  push_cast
  ring_nf

theorem expo_inverse (U V : Fin m → ℝ) (h : ∀ i, |U i| ≤ |V i|) :
    (expoZ (flat m) U)⁻¹ ^ 2 ≤ expoBudget V := by
  have p := expo_pos (μ:=flat m) (finite_tame U)
  have h₀ : (∫ i, U i ∂flat m) ≤ Real.log (expoZ (flat m) U) :=
    (Real.le_log_iff_exp_le p).mpr (exp_center_le (tame_int (finite_tame U)) (tame_int (finite_tame _)))
  have g := exp_center_le (μ:=flat m) (tame_int (finite_tame (fun i => -2*U i)))
    (tame_int (finite_tame _))
  refine le_trans ?_ (g.trans (integral_mono (tame_int (finite_tame _)) (tame_int (finite_tame _))
    (fun i => Real.exp_le_exp.mpr (by linarith [neg_le_abs (U i),h i,abs_nonneg (V i)]))))
  rw [integral_const_mul,← Real.log_le_iff_le_exp (by positivity : 0 < (expoZ (flat m) U)⁻¹ ^ 2),
    Real.log_pow, Real.log_inv]
  push_cast
  linarith

theorem expo_clip (V : Fin m → ℝ) (n : ℕ) :
    |Real.log (expoZ (flat m) V) - Real.log (expoZ (flat m) (clipScore n ∘ V))| ≤
      Real.exp (-(n:ℝ))*expoBudget V := by
  let A := expoZ (flat m) V
  let B := expoZ (flat m) (clipScore n ∘ V)
  let t := Real.exp (-(n:ℝ))
  have g : (A-B)^2 ≤ t^2*expoBudget V := by
    unfold A B expoZ expoBudget
    rw [← integral_sub (tame_int (finite_tame _)) (tame_int (finite_tame _)),← integral_const_mul]
    exact (sq_integral_le (finite_tame _) (flat m)).trans
      (integral_mono (tame_int (finite_tame _)) (tame_int (finite_tame _)) (fun i => clip_exp n _))
  have p : 0 < A := expo_pos (finite_tame _)
  have b : 0 < B := expo_pos (finite_tame _)
  have t0 : 0 < t := Real.exp_pos _
  have j := directed_log p b (expo_inverse _ V (fun i => (clip_le n (V i)).1)) t0
  have w := directed_log b p (expo_inverse V V (fun _ => le_rfl)) t0
  change |Real.log A-Real.log B| ≤ t*expoBudget V
  rw [sub_sq_comm B A] at w
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by positivity)]
  apply max_le <;> linarith

-- REPORTS
end SK
end
end
#check SK.clip_exp
#print axioms SK.clip_exp
#check SK.expo_inverse
#print axioms SK.expo_inverse
#check SK.expo_clip
#print axioms SK.expo_clip
