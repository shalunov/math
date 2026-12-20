module
public import SKDiagonalSuppression

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def diagTest (β : ℝ) (j : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ)
    (x : Fin m → History n) := T x * staticDiagonal β j (x e)

theorem diag_test_tame (β : ℝ) (j : ℕ) (e : Fin m) (w : Tame T) : Tame (diagTest β j e T) :=
  tame_mul w (pair_tame (diag_tame β n j) (measurable_pi_apply e))

theorem test_diag_error (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    (D : Kern) (j : ℕ) (e : Fin m) (w : Tame T) (u : ∀ x, |T x| ≤ 1) :
    |testAvg Γ β γ X a (diagTest β j e T) - clippedStatic β D ^ j * testAvg Γ β γ X a T| ≤
      ∫ z, diagBill Γ β γ X a D j z ∂combinedLaw n := by
  have i := sample_test_int hg hb hn ha γ X (diag_test_tame β j e w)
  have t := (sample_test_int hg hb hn ha γ X w).const_mul (clippedStatic β D ^ j)
  rw [testAvg,testAvg,← integral_const_mul,← integral_sub i t]
  refine (abs_integral_le_integral_abs ..).trans (integral_mono_ae (i.sub t).abs
    (diag_bill_int hg hb hn ha γ X D j) ?_)
  filter_upwards [live_ae hg hb hn γ ha X] with z r
  have := r.1
  exact test_center (μ:=livePaths Γ β γ X a z) e w u (diag_tame β n j) _

theorem test_avg_cap (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (u : ∀ x, |T x| ≤ 1) :
    |testAvg Γ β γ X a T| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq (by simp)
  filter_upwards [live_ae hg hb hn γ ha X] with z r
  have := r.1
  exact (norm_integral_le_of_norm_le_const (C:=1)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact u x)).trans_eq (by simp)

theorem test_avg_one (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) :
    testAvg (n:=n) (m:=1) Γ β γ X a (fun _ => 1) = 1 := by
  refine (integral_congr_ae (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
  filter_upwards [live_ae hg hb hn γ ha X] with z r
  have := r.1
  simp [sampleTest]

-- REPORTS
end SK
end
end
#check SK.diag_test_tame
#print axioms SK.diag_test_tame
#check SK.test_diag_error
#print axioms SK.test_diag_error
#check SK.test_avg_cap
#print axioms SK.test_avg_cap
#check SK.test_avg_one
#print axioms SK.test_avg_one
