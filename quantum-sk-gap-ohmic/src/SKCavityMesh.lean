module
public import SKTerminalHeat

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

def level (k j : ℕ) : ℝ := j/((k:ℝ)+1)
def meshIndex (k : ℕ) (z : ↥Band) := ⌊z.val*((k:ℝ)+1)⌋₊

theorem mesh_index_cap (k : ℕ) (z : ↥Band) : meshIndex k z ≤ k+1 := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) z.property.2

theorem level_top (k : ℕ) : level k (k+1) = 1 := by
  simp [level,div_self (show (k:ℝ)+1 ≠ 0 by positivity)]

theorem level_mono (k : ℕ) : Monotone (level k) :=
  fun _ _ b => div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)

def rounded (k : ℕ) (z : ↥Band) : ↥Band :=
  ⟨level k (meshIndex k z), (by unfold level; linarith [show 0 ≤ (meshIndex k z:ℝ)/((k:ℝ)+1) by positivity]),
    (level_mono k (mesh_index_cap k z)).trans_eq (level_top k)⟩

theorem mesh_meas (k : ℕ) : Measurable (rounded k) := by
  apply Monotone.measurable
  intro a b l
  exact level_mono k (Nat.floor_mono (mul_le_mul_of_nonneg_right
    (show a.val ≤ b.val from l) (by positivity : 0 ≤ (k:ℝ)+1)))

theorem mesh_error (k : ℕ) (a : 0 ≤ z.val) :
    (rounded k z).val ≤ z.val ∧ |z.val - (rounded k z).val| ≤ 1/((k:ℝ)+1) := by
  have p : (0:ℝ) < k+1 := by positivity
  have l : (rounded k z).val ≤ z.val := (div_le_iff₀ p).mpr
    (Nat.floor_le (mul_nonneg a p.le))
  refine ⟨l,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr l),sub_le_iff_le_add]
  change z.val ≤ 1/((k:ℝ)+1) + (meshIndex k z:ℝ)/((k:ℝ)+1)
  rw [← add_div]
  exact (le_div_iff₀ p).mpr (by rw [add_comm (1:ℝ)]; exact (Nat.lt_floor_add_one (z.val*((k:ℝ)+1))).le)

theorem mesh_slice (k j : ℕ) (z : ↥Band) :
    j < meshIndex k z ↔ level k (j+1) ≤ z.val := by
  rw [level,div_le_iff₀ (by positivity)]
  by_cases h : 0 ≤ z.val*((k:ℝ)+1)
  · exact Nat.le_floor_iff h
  have g := Nat.floor_of_nonpos (lt_of_not_ge h).le
  simp only [meshIndex,g,Nat.not_lt_zero,false_iff]
  exact not_le.mpr (lt_of_not_ge h |>.trans (by positivity))

def coarse (k : ℕ) (u : Edges m) : Edges m := fun e => rounded k (u e)

theorem coarse_meas (k m : ℕ) : Measurable (coarse (m:=m) k) :=
  measurable_pi_lambda _ fun e => (mesh_meas k).comp (measurable_pi_apply e)

theorem affine_all {w : ℝ} (h : 0 ≤ w) (r u b : ℝ) :
    massStep w r (fun x => x+b) u = u+b+w*r^2/2 := by
  rcases h.eq_or_lt with h|h
  · subst w
    have t : Integrable (fun z => u+r*z ()) (white Unit) :=
      (integrable_const _).add ((white_int ()).const_mul _)
    rw [massStep,if_pos rfl,integral_add t (integrable_const _),
      integral_add (integrable_const _) ((white_int ()).const_mul _),
      integral_const_mul,white_mean]
    simp
  exact affine_heat h r u b

-- REPORTS
end SK
end
end
#check SK.mesh_index_cap
#print axioms SK.mesh_index_cap
#check SK.level_top
#print axioms SK.level_top
#check SK.level_mono
#print axioms SK.level_mono
#check SK.mesh_meas
#print axioms SK.mesh_meas
#check SK.mesh_error
#print axioms SK.mesh_error
#check SK.mesh_slice
#print axioms SK.mesh_slice
#check SK.coarse_meas
#print axioms SK.coarse_meas
#check SK.affine_all
#print axioms SK.affine_all
