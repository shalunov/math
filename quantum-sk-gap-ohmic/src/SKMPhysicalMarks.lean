module
public import SKMRowLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

def spinLeaf (hb : 0 < β) (D : Kern) (q : ℝ) :=
  rowMark (β^2*q) (timeMean β 0 : History 1 → ℝ) (spinPrivate hb D q)

def costPrivate (β : ℝ) (D : Kern) (q : ℝ) := β^2/2*(‖D‖^2-q^2)

def costLeaf (β : ℝ) (D : Kern) (q : ℝ) :=
  rowMark (β^2/2*q^2) (fun _ : History 1 => 1) (fun _ => costPrivate β D q)

theorem cost_private_ok (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    0 ≤ costPrivate β D (rounded k z).val := by
  have f : 0 ≤ (rounded k z).val := by change 0 ≤ level _ _;unfold level;positivity
  have h := (mesh_error k (a.2.1 z a.1).1).1.trans (top_le_norm a)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ f h 2))

set_option maxHeartbeats 600000 in
theorem spin_batch [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    spinTreeLog Γ hb D X z k m x = batchLog (keys k (meshIndex k z) m x) (spinRate β k)
      (privateLaw (ringLaw Γ β X)) (spinLeaf hb D (rounded k z).val) := by
  have := ring_prob hg hb X
  have e := row_tree_law (m:=m) (U:=timeMean β (0:Fin 1)) (V:=spinPrivate hb D (rounded k z).val) (r:=spinRate β k) hg hb s hx k (meshIndex k z) (W:=fun j => β^2*level k j)
    (by simp [level]) (fun _ _ e => mul_le_mul_of_nonneg_left (level_mono k e) (sq_nonneg _))
    (spin_step_rate hb k) (ringLaw Γ β X)
    (mean_tame β 0).1 (mean_abs β 0) (spin_private_tame hb D _)
    (remainder_variance hb (rounded_top_clock a k))
  exact e

theorem cost_batch [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    costTreeLog β D z k m x = batchLog (keys k (meshIndex k z) m x) (costRate β k)
      (privateLaw (ringLaw Γ β X)) (costLeaf β D (rounded k z).val) := by
  have := ring_prob hg hb X
  have b : Monotone (fun j => β^2/2 * level k j ^ 2) :=
    fun i j h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold level;positivity)
      (level_mono k h) _) (by positivity)
  have e := row_tree_law (m:=m) hg hb s hx k (meshIndex k z)
    (by simp [level]) b (cost_step_rate β k) (ringLaw Γ β X)
    (measurable_const (a:=(1:ℝ))) (fun _ => by simp) (tame_const _) (fun _ => cost_private_ok a k)
  refine Eq.trans ?_ e
  change costTreeLog β D z k m x = ∫ _ : Fin m → History 1, costTreeLog β D z k m x
    ∂iidPaths (ringLaw Γ β X) m
  simp

theorem marked_tree_eq [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    treeGrid Γ hb D X z ρ k m =
    ringFree Γ β X +
      (markedGrid ρ k (meshIndex k z) (spinRate β k)
        (privateLaw (ringLaw Γ β X)) (spinLeaf hb D (rounded k z).val) m -
       markedGrid ρ k (meshIndex k z) (costRate β k)
        (privateLaw (ringLaw Γ β X)) (costLeaf β D (rounded k z).val) m) := by
  have g (r : ℕ → ℝ) (F) := tame_int (μ:=ρ.toMeasure) (shape_tame (keys_meas k)
    (fun c : Pattern m (meshIndex k z) => batchLog c r (privateLaw (ringLaw Γ β X)) F))
  rw [treeGrid,markedGrid,markedGrid,mixKeys,mixKeys,← integral_sub (g _ _) (g _ _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  rw [spin_batch hg hb s hx a,cost_batch hg hb s hx a]

-- REPORTS
end SK
end
end
#check SK.cost_private_ok
#print axioms SK.cost_private_ok
#check SK.spin_batch
#print axioms SK.spin_batch
#check SK.cost_batch
#print axioms SK.cost_batch
#check SK.marked_tree_eq
#print axioms SK.marked_tree_eq
