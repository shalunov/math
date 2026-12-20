module
public import SKStaticDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def diagBill (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (D : Kern) (j : ℕ) (z : Combined n) :=
  ∫ p, |staticDiagonal β j p - clippedStatic β D ^ j| ∂livePaths Γ β γ X a z

theorem diag_bound (β : ℝ) (D : Kern) (j : ℕ) (p : History n) :
    |staticDiagonal β j p - clippedStatic β D ^ j| ≤ 2 :=
  (abs_sub ..).trans ((add_le_add (diag_cap β j p) (clipped_cap β D j)).trans_eq (by norm_num))

theorem diag_bill_cap (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (D : Kern) (j : ℕ) (z : Combined n)
    [IsProbabilityMeasure (livePaths Γ β γ X a z)] :
    diagBill Γ β γ X a D j z ≤ 2 := by
  exact (integral_mono (tame_int (tame_sub (diag_tame β n j) (tame_const _))).abs
    (integrable_const (2:ℝ)) (diag_bound β D j)).trans_eq (by simp)

theorem diag_bill_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (D : Kern) (j : ℕ) :
    Integrable (diagBill Γ β γ X a D j) (combinedLaw n) := by
  have v := tame_sub (diag_tame β n j) (tame_const (clippedStatic β D ^ j))
  refine (integrable_const (2:ℝ)).mono' (live_observable hg hb hn γ ha X
    (f:=fun _ p => |staticDiagonal β j p - clippedStatic β D ^ j|) (v.1.abs.comp measurable_snd)) ?_
  filter_upwards [live_ae hg hb hn γ ha X] with z b
  have := b.1
  rw [Real.norm_of_nonneg (show 0 ≤ diagBill Γ β γ X a D j z from integral_nonneg fun _ => abs_nonneg _)]
  exact diag_bill_cap .. 

theorem diag_outside {D : Kern} {z : Combined n} {ε r : ℝ} (hb : 0 < β) (he : 0 < ε)
    [IsProbabilityMeasure (livePaths Γ β γ X a z)]
    (h : Suppressed β ε r D (livePaths Γ β γ X a z)) (j : ℕ) :
    diagBill Γ β γ X a D j z ≤ j * ε + Real.exp (-(n*r))*2 := by
  refine (mean_exception (S:=farBath β ε D n)
    (tame_int (tame_sub (diag_tame β n j) (tame_const _))).abs
    (show 0 ≤ (j:ℝ)*ε by positivity) (Eventually.of_forall (diag_bound β D j)) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.1 (by norm_num)))
  intro p hp
  have y : ‖D-Qblock β p‖^2 ≤ ε^2 := le_of_not_gt hp
  exact (diag_continuity hb D j p).trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

-- REPORTS
end SK
end
end
#check SK.diag_bound
#print axioms SK.diag_bound
#check SK.diag_bill_cap
#print axioms SK.diag_bill_cap
#check SK.diag_bill_int
#print axioms SK.diag_bill_int
#check SK.diag_outside
#print axioms SK.diag_outside
