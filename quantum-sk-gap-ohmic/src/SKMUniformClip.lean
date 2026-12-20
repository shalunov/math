module
public import SKMEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}
variable {H : P → ℝ} {J : ℝ → P → ℝ} {Y : ℕ → ℝ → P → ℝ} {b : ℝ}

variable [NeZero m]

omit [NeZero m] in
theorem mark_log_meas (h : Measurable (Function.uncurry F)) (c : Pattern m l) (r : ℕ → ℝ) :
    Measurable (fun z => Real.log (markMass c r F z)) := by
  unfold markMass
  simp_rw [flat_integral]
  exact ((Finset.measurable_fun_sum _ fun i _ =>
    (h.comp (observation_meas c r i)).exp).div_const _).log

theorem mark_log_clip (h : belowMark H F) (n : ℕ) (c : Pattern m l) (r : ℕ → ℝ)
    (z : Batch P m l) :
    |Real.log (markMass c r F z) - Real.log (markMass c r (clippedMark n F) z)| ≤
      Real.exp (-(n:ℝ))*billMean c r H z :=
  (expo_clip (fun i => Function.uncurry F (observation c r i z)) n).trans
    (mul_le_mul_of_nonneg_left (bill_point h c r z) (Real.exp_pos _).le)

theorem mark_log_int (a : majorMark μ H) (h : belowMark H F) (c : Pattern m l) (r : ℕ → ℝ) :
    Integrable (fun z => Real.log (markMass c r F z)) (batchLaw μ m l) := by
  refine (mean_bill a c r).1.mono' (mark_log_meas h.1 c r).aestronglyMeasurable ?_
  filter_upwards with z
  have w : clippedMark 0 F = fun _ _ => 0 := by ext;simp [clippedMark,clipScore]
  have e : markMass c r (clippedMark 0 F) z = 1 := by simp [w,markMass,Function.uncurry]
  simpa only [e,Real.log_one,sub_zero,Nat.cast_zero,neg_zero,Real.exp_zero,one_mul,Real.norm_eq_abs]
    using mark_log_clip h 0 c r z

theorem mark_clip_error (a : majorMark μ H) (h : belowMark H F) (n : ℕ)
    (c : Pattern m l) (r : ℕ → ℝ) :
    |batchLog c r μ F - batchLog c r μ (clippedMark n F)| ≤
      Real.exp (-(n:ℝ))*batchBill l r μ H := by
  have i := mark_log_int a h c r
  have j := mark_log_int a (clip_control h n) c r
  unfold batchLog
  rw [← integral_sub i j,← (mean_bill a c r).2,← integral_const_mul]
  exact (abs_integral_le_integral_abs ..).trans
    (integral_mono (i.sub j).abs ((mean_bill a c r).1.const_mul _) (mark_log_clip h n c r))

theorem grid_clip_error (a : majorMark μ H) (h : belowMark H F) (n : ℕ)
    (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ) :
    |markedGrid ρ k l r μ F m - markedGrid ρ k l r μ (clippedMark n F) m| ≤
      Real.exp (-(n:ℝ))*batchBill l r μ H := by
  have i (G : ℝ → P → ℝ) := tame_int (μ:=ρ.toMeasure)
    (shape_tame (keys_meas k) (fun c : Pattern m l => batchLog c r μ G))
  unfold markedGrid mixKeys
  rw [← integral_sub (i _) (i _)]
  exact mark_expect_bound (Eventually.of_forall fun _ => mark_clip_error a h n _ _)

theorem grid_move (a : majorMark μ H) (h : belowMark H F) (C : ℝ)
    (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ) :
    markedGrid ρ k l r μ (fun y p => F y p+C) m = markedGrid ρ k l r μ F m + C := by
  have e (c : Pattern m l) :
      batchLog c r μ (fun y p => F y p+C) = batchLog c r μ F + C := by
    have w (z : Batch P m l) : Real.log (markMass c r (fun y p => F y p+C) z) =
        Real.log (markMass c r F z)+C := by
      have b : 0 < markMass c r F z := expo_pos (finite_tame _)
      have g : markMass c r (fun y p => F y p+C) z = markMass c r F z * Real.exp C := by
        simp only [markMass,Function.uncurry,Real.exp_add,integral_mul_const]
      rw [g,Real.log_mul b.ne' (Real.exp_pos _).ne',Real.log_exp]
    unfold batchLog
    simp_rw [w]
    rw [integral_add (mark_log_int a h c r) (integrable_const _)]
    simp
  unfold markedGrid mixKeys
  simp_rw [e]
  rw [integral_add (tame_int (shape_tame (keys_meas _) (fun c : Pattern m l => batchLog c r μ F)))
    (integrable_const _)]
  simp

-- REPORTS
end SK
end
end
#check SK.mark_log_meas
#print axioms SK.mark_log_meas
#check SK.mark_log_clip
#print axioms SK.mark_log_clip
#check SK.mark_log_int
#print axioms SK.mark_log_int
#check SK.mark_clip_error
#print axioms SK.mark_clip_error
#check SK.grid_clip_error
#print axioms SK.grid_clip_error
#check SK.grid_move
#print axioms SK.grid_move
