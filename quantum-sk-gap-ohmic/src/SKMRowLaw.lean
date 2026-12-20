module
public import SKMRowNoise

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
variable {U V : P → ℝ} {W : ℕ → ℝ} {z : ↥Band}

theorem row_tree_law [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k l : ℕ) (h0 : W 0 = 0) (hw : Monotone W)
    (hr : ∀ j, r j = Real.sqrt (W (j+1)-W j)) (μ : Measure P) [IsProbabilityMeasure μ]
    (u : Measurable U) (h : ∀ p, |U p| ≤ 1) (v : Tame V) (hv : ∀ p, 0 ≤ V p) :
    (∫ p : Fin m → P, wickValue (flat m) (fun _ => 0) (treeLoad x k l W (U ∘ p) (V ∘ p))
        ∂iidPaths μ m) =
      batchLog (keys k l m x) r (privateLaw μ) (rowMark (W l) U V) := by
  obtain ⟨A,a,j⟩ := row_guard μ u h v (W l)
  let c := keys k l m x
  have b := sample_arrange μ m l
  have e := sampled_integral b (mark_log_meas j.1 c r)
  have g := b.integrable_comp_of_integrable (mark_log_int a j c r)
  refine Eq.trans ?_ e
  refine Eq.trans ?_ (integral_prod_symm _ g).symm
  apply integral_congr_ae
  filter_upwards with p
  apply integral_congr_ae
  filter_upwards with y
  exact congrArg Real.log (row_tree_point hg hb s hx k l h0 hw hr U V hv p y)

def spinRate (β : ℝ) (k : ℕ) (_ : ℕ) := β/Real.sqrt ((k:ℝ)+1)
def costRate (β : ℝ) (k j : ℕ) := Real.sqrt (β^2/2*squareStep k j)

theorem spin_step_rate (hb : 0 < β) (k j : ℕ) :
    spinRate β k j = Real.sqrt (β^2*level k (j+1) - β^2*level k j) := by
  have h : β^2*level k (j+1) - β^2*level k j = β^2/((k:ℝ)+1) := by
    unfold level;push_cast;ring
  rw [h,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hb.le]
  rfl

theorem cost_step_rate (β : ℝ) (k j : ℕ) :
    costRate β k j = Real.sqrt (β^2/2*(level k (j+1))^2 - β^2/2*(level k j)^2) := by
  rw [costRate,squareStep,mul_sub]

def spinPrivate (hb : 0 < β) (D : Kern) (q : ℝ) (p : History 1) :=
  β^2*inner ℝ (D - q • probeMark hb 0) (Qblock β p)

theorem spin_private_tame (hb : 0 < β) (D : Kern) (q : ℝ) : Tame (spinPrivate hb D q) := by
  have d := local_tilt_tame β (D - q • probeMark hb 0) 1
  unfold localMark at d
  simp only [Nat.cast_one,one_mul] at d
  exact tame_mul (tame_const _) d

-- REPORTS
end SK
end
end
#check SK.row_tree_law
#print axioms SK.row_tree_law
#check SK.spin_step_rate
#print axioms SK.spin_step_rate
#check SK.cost_step_rate
#print axioms SK.cost_step_rate
#check SK.spin_private_tame
#print axioms SK.spin_private_tame
