module
public import SKMeshCovariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

def gate (k : ℕ) (t : ℝ) := if t ≤ 0 then -1 else level k ⌈t*((k:ℝ)+1)⌉₊
def recut (k : ℕ) (T : GridCut) : GridCut := fun i j => gate k (T i j)

theorem gate_mono (k : ℕ) : Monotone (gate k) := by
  intro a b h
  unfold gate
  split_ifs with l w
  · exact le_rfl
  · exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by unfold level;positivity)
  · linarith
  exact level_mono k (Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ)+1)))

theorem gate_test (k : ℕ) (t : ℝ) (z : ↥Band) :
    t ≤ (rounded k z).val ↔ gate k t ≤ z.val := by
  rw [gate]
  split_ifs with l
  · exact iff_of_true (l.trans (by change 0 ≤ level _ _;unfold level;positivity)) z.property.1
  have p : (0:ℝ) < k+1 := by positivity
  change t ≤ level k (meshIndex k z) ↔ _
  rw [level,le_div_iff₀ p,← Nat.ceil_le,level,div_le_iff₀ p]
  by_cases h : 0 ≤ z.val*((k:ℝ)+1)
  · exact Nat.le_floor_iff h
  have g : meshIndex k z = 0 := Nat.floor_of_nonpos (lt_of_not_ge h).le
  rw [g,Nat.ceil_le,Nat.cast_zero]
  exact iff_of_false (not_le.mpr (mul_pos (lt_of_not_ge l) p))
    (not_le.mpr ((lt_of_not_ge h).trans_le (Nat.cast_nonneg _)))

theorem recut_star (k : ℕ) (T : GridCut) (e : ℕ) (f : ℕ → ℝ) :
    recut k (starCut T e f) = starCut (recut k T) e (fun j => gate k (f j)) := by
  funext i j
  unfold recut starCut
  split_ifs <;> first | exact (gate_mono k).map_max | rfl

theorem recut_step (k : ℕ) (T : GridCut) (e i : ℕ) (t : ℝ) :
    recut k (steppedCut T e i t) = steppedCut (recut k T) e i (gate k t) := by
  rw [steppedCut,steppedCut,recut_star]
  congr 1
  funext j
  split_ifs
  · rfl
  norm_num [gate]

theorem gate_tail (k : ℕ) (α : Measure ↥Band) (t : ℝ) :
    (α.map (rounded k)).real {z | t ≤ z.val} = α.real {z | gate k t ≤ z.val} := by
  rw [measureReal_def,Measure.map_apply (mesh_meas k)
    (measurableSet_le measurable_const measurable_subtype_coe)]
  exact congrArg (fun S => (α S).toReal) (Set.ext fun z => gate_test k t z)

-- REPORTS
end SK
end
end
#check SK.gate_mono
#print axioms SK.gate_mono
#check SK.gate_test
#print axioms SK.gate_test
#check SK.recut_star
#print axioms SK.recut_star
#check SK.recut_step
#print axioms SK.recut_step
#check SK.gate_tail
#print axioms SK.gate_tail
