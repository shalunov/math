module
public import SKMBranchLimit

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

theorem heat_step_bound (a : controlledLog b f) (t : ℝ) (p : 0 ≤ d) :
    controlledLog (branchBudget (gaussianReal 0 1) (fun z => b+|t| * |z|) d)
      (massStep d t f) := by
  rw [← gaussian_branch a.1]
  exact log_control (private_major ..) (heat_control a _) p

theorem heat_step_shift (a : controlledLog b f) (d t C : ℝ) :
    massStep d t (fun y => f y+C) = fun y => massStep d t f y + C := by
  rw [← gaussian_branch a.1,← gaussian_branch (f:=fun y => f y+C) (a.1.add measurable_const)]
  funext y
  exact mark_shift (private_major ..) (heat_control a t) d C y

theorem tower_shift {w : ℕ → ℝ} (p : ∀ j, 0 ≤ w j) (a : controlledLog b f)
    (r : ℕ → ℝ) (l : ℕ) (C : ℝ) :
    heatTower w r l (fun y => f y+C) = fun y => heatTower w r l f y + C := by
  induction l generalizing b f with
  | zero => rfl
  | succ l ih =>
    change heatTower w r l (massStep (w l) (r l) _) = _
    rw [heat_step_shift a,ih (heat_step_bound a _ (p l))]
    rfl

theorem tower_limit {w : ℕ → ℝ} (p : ∀ j, 0 ≤ w j) (r : ℕ → ℝ) (l : ℕ)
    {g : ℕ → ℝ → ℝ} (a : controlledLog b f) (h : ∀ n, controlledLog b (g n))
    (v : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (f y))) (y : ℝ) :
    Tendsto (fun n => heatTower w r l (g n) y) atTop (𝓝 (heatTower w r l f y)) := by
  induction l generalizing b f g with
  | zero => exact v y
  | succ l ih =>
    refine ih (heat_step_bound a (r l) (p l))
      (g:=fun n => massStep (w l) (r l) (g n)) (fun n => heat_step_bound (h n) _ (p l)) ?_
    intro u
    have z := branch_limit (private_major ..) (heat_control a (r l))
      (Y:=fun n => gaussianMark (g n) (r l)) (fun n => heat_control (h n) _)
      (fun x z => v (x+r l*z)) (w l) u
    simp only [gaussian_branch a.1,gaussian_branch (h _).1] at z
    exact z

def clipScore (n : ℕ) (v : ℝ) := max (-(n:ℝ)) (min (n:ℝ) v)
def clippedMark (n : ℕ) (F : ℝ → P → ℝ) := fun y p => clipScore n (F y p)

theorem clip_le (n : ℕ) (x : ℝ) : |clipScore n x| ≤ |x| ∧ |clipScore n x| ≤ n := by
  have p := abs_nonneg x
  have g := le_abs_self x
  have h := neg_le_abs x
  have t : (0:ℝ) ≤ n := by positivity
  simp only [clipScore,abs_le,le_max_iff,le_min_iff]
  constructor <;> constructor <;> grind

theorem clip_limit (x : ℝ) : Tendsto (fun n => clipScore n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  rw [clipScore,min_eq_right (abs_le.mp hn).2,max_eq_right (abs_le.mp hn).1]

theorem clip_control (h : belowMark H F) (n : ℕ) : belowMark H (clippedMark n F) := by
  refine ⟨?_,fun y p => (clip_le n _).1.trans (h.2 y p)⟩
  exact measurable_const.max (measurable_const.min h.1)

theorem clipped_heat (a : majorMark μ H) (h : belowMark H F)
    {w : ℕ → ℝ} (p : ∀ j, 0 ≤ w j) (r : ℕ → ℝ) (l : ℕ) :
    Tendsto (fun n => heatTower w r l (logBranch μ 1 (clippedMark n F)) 0)
      atTop (𝓝 (heatTower w r l (logBranch μ 1 F) 0)) :=
  tower_limit p r l (log_control a h zero_le_one)
    (fun n => log_control a (clip_control h n) zero_le_one)
    (branch_limit a h (clip_control h) (fun _ _ => clip_limit _) 1) 0

-- REPORTS
end SK
end
end
#check SK.heat_step_bound
#print axioms SK.heat_step_bound
#check SK.heat_step_shift
#print axioms SK.heat_step_shift
#check SK.tower_shift
#print axioms SK.tower_shift
#check SK.tower_limit
#print axioms SK.tower_limit
#check SK.clip_le
#print axioms SK.clip_le
#check SK.clip_limit
#print axioms SK.clip_limit
#check SK.clip_control
#print axioms SK.clip_control
#check SK.clipped_heat
#print axioms SK.clipped_heat
