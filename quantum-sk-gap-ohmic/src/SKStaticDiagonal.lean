module
public import SKCenteredPairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def clippedStatic (β : ℝ) (D : Kern) := max (-1) (min 1 (oscProbe β D 0))

def staticDiagonal (β : ℝ) (j : ℕ) (p : History n) := staticCoord β (p,p) ^ j

theorem diag_tame (β : ℝ) (n j : ℕ) : Tame (staticDiagonal (n:=n) β j) :=
  pair_tame (r:=fun p : History n => (p,p)) (static_pow_tame β n j) (measurable_id.prodMk measurable_id)

theorem diag_cap (β : ℝ) (j : ℕ) (p : History n) : |staticDiagonal β j p| ≤ 1 := by
  rw [staticDiagonal,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (static_abs ..)

theorem clipped_cap (β : ℝ) (D : Kern) (j : ℕ) : |clippedStatic β D ^ j| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩)

theorem diag_continuity (hb : 0 < β) (D : Kern) (j : ℕ) (p : History n) :
    |staticDiagonal β j p - clippedStatic β D ^ j| ≤ j * ‖D-Qblock β p‖ := by
  have u : oscProbe β (Qblock β p) 0 = staticCoord β (p,p) := by
    rw [← probe_pair hb,real_inner_comm,finite_probe hb]
    simp only [oscProbe,oscillator,abs_zero,thermal_zero,one_mul,staticCoord]
  have l := probe_change hb D (Qblock β p) 0
  rw [u,dist_eq_norm] at l
  have a := abs_le.mp (static_abs β (p,p))
  have c : |staticCoord β (p,p)-clippedStatic β D| ≤ ‖D-Qblock β p‖ := by
    have y := abs_le.mp l
    unfold clippedStatic
    rw [abs_le,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  unfold staticDiagonal
  induction j with
  | zero => simp
  | succ k h =>
    let x := staticCoord β (p,p)
    let y := clippedStatic β D
    rw [show x^(k+1)-y^(k+1) = (x^k-y^k)*x + y^k*(x-y) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,Nat.cast_succ]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (static_abs ..)).trans h)
      ((mul_le_of_le_one_left (abs_nonneg _) (clipped_cap β D k)).trans c)).trans_eq (by ring)

-- REPORTS
end SK
end
end
#check SK.diag_tame
#print axioms SK.diag_tame
#check SK.diag_cap
#print axioms SK.diag_cap
#check SK.clipped_cap
#print axioms SK.clipped_cap
#check SK.diag_continuity
#print axioms SK.diag_continuity
