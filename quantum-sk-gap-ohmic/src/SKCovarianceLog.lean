module
public import SKLogSampling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

abbrev CovPanel (m : ℕ) := Fin m × Fin m → ℝ

def PanelValue (K : CovPanel m) (r : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Fin m → ℝ),
    (∀ i j, K (i,j) = rowDot H i j) ∧ r = wickValue (flat m) (fun _ => 0) H

def WickExtension (m : ℕ) (W : CovPanel m → ℝ) :=
  LipschitzWith (1/2) W ∧ ∀ K r, PanelValue K r → W K = r

theorem panel_value_budget [NeZero m] {K L : CovPanel m} {x y : ℝ}
    (a : PanelValue K x) (b : PanelValue L y) : x - dist K L/2 ≤ y := by
  obtain ⟨ι,_,A,e,rfl⟩ := a
  obtain ⟨κ,_,B,f,rfl⟩ := b
  refine wick_budget (tame_const _) (fun _ => finite_tame _) (fun _ => finite_tame _) dist_nonneg ?_
  intro i j
  change rowDot B i j ≤ rowDot A i j + dist K L
  rw [← e,← f]
  have q := dist_le_pi_dist K L (i,j)
  rw [Real.dist_eq] at q
  linarith [(abs_le.mp q).1]

theorem panel_value_lip [NeZero m] {K L : CovPanel m} {x y : ℝ}
    (a : PanelValue K x) (b : PanelValue L y) : dist x y ≤ (1/2:ℝ) * dist K L := by
  have j := panel_value_budget b a
  rw [dist_comm] at j
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [panel_value_budget a b]

theorem wick_extension (m : ℕ) [NeZero m] : ∃ W, WickExtension m W := by
  let S := {K : CovPanel m | ∃ r, PanelValue K r}
  let f := fun K : CovPanel m => if h : K ∈ S then Classical.choose h else 0
  have q (K : CovPanel m) (h : K ∈ S) : PanelValue K (f K) := by
    rw [show f K = _ from dif_pos h]
    exact Classical.choose_spec h
  have l : LipschitzOnWith (1/2) f S := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro K a L b
    simpa using panel_value_lip (q K a) (q L b)
  obtain ⟨W,u,t⟩ := l.extend_real
  refine ⟨W,u,fun K r h => ?_⟩
  have b : K ∈ S := ⟨r,h⟩
  rw [← t b]
  exact dist_le_zero.mp (by simpa using panel_value_lip (q K b) h)

omit [MeasurableSpace P] in
theorem empirical_eval {W : CovPanel m → ℝ} (u : WickExtension m W)
    (F : ι → P → ℝ) (x : Fin m → P) :
    W (fun e => rowDot F (x e.1) (x e.2)) = empiricalWick F x :=
  u.2 _ _ ⟨ι,_,empiricalF F x,fun _ _ => rfl,rfl⟩

-- REPORTS
end SK
end
end
#check SK.panel_value_budget
#print axioms SK.panel_value_budget
#check SK.panel_value_lip
#print axioms SK.panel_value_lip
#check SK.wick_extension
#print axioms SK.wick_extension
#check SK.empirical_eval
#print axioms SK.empirical_eval
