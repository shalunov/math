module
public import SKScalarHeat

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

def squareStep (k j : ℕ) := level k (j+1)^2 - level k j^2
def slabMass (α : Measure ↥Band) (k j : ℕ) := α.real {z | z.val < level k (j+1)}
def booked (k j : ℕ) : ↥Band → ℝ :=
  {z : ↥Band | z.val < level k (j+1)}ᶜ.indicator (fun _ => squareStep k j)

theorem slab_nonneg (k j : ℕ) : 0 ≤ squareStep k j :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by unfold level;positivity)
    (level_mono k (Nat.le_succ j)) 2)

theorem slab_square (k : ℕ) (z : ↥Band) (l : ℕ) :
    ∑ j ∈ Finset.range l, booked k j z = level k (min l (meshIndex k z))^2 := by
  induction l with
  | zero => simp [level]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,booked]
    by_cases h : j < meshIndex k z
    · have v := (mesh_slice k j z).mp h
      rw [min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),
        Set.indicator_of_mem (show z ∈ {z : ↥Band | z.val < level k (j+1)}ᶜ from not_lt.mpr v),squareStep]
      ring
    have v := lt_of_not_ge (mt (mesh_slice k j z).mpr h)
    rw [min_eq_right (le_of_not_gt h),min_eq_right ((le_of_not_gt h).trans (Nat.le_succ j)),
      Set.indicator_of_notMem (show z ∉ {z : ↥Band | z.val < level k (j+1)}ᶜ from fun a => a v),
      add_zero]

theorem rounded_square [IsProbabilityMeasure α] (k : ℕ) :
    (∫ z, (rounded k z).val ^ 2 ∂α) =
      ∑ j ∈ Finset.range (k+1), (1-slabMass α k j)*squareStep k j := by
  have a (z : ↥Band) : (rounded k z).val^2 = ∑ j ∈ Finset.range (k+1), booked k j z := by
    rw [slab_square,min_eq_right (mesh_index_cap k z)];rfl
  have v (j) : MeasurableSet {z : ↥Band | z.val < level k (j+1)} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  simp_rw [a]
  rw [integral_finsetSum (f:=booked k) (μ:=α) _ (fun i _ => (integrable_const (squareStep k i)).indicator (v i).compl)]
  apply Finset.sum_congr rfl
  intro j _
  rw [booked,integral_indicator_const _ (v j).compl,probReal_compl_eq_one_sub (v j),smul_eq_mul]
  rfl

theorem denominator_penalty [IsProbabilityMeasure α] (k : ℕ) (β : ℝ) :
    -β^2/4 + (∑ j ∈ Finset.range (k+1), slabMass α k j * (β^2/2*squareStep k j) / 2) =
    -β^2/4 * (∫ z, z.val^2 ∂α.map (rounded k)) := by
  have f : (∑ j ∈ Finset.range (k+1), squareStep k j) = 1 := by
    rw [show squareStep k = fun j => level k (j+1)^2-level k j^2 from rfl,
      Finset.sum_range_sub (fun j => level k j^2),level_top]
    simp [level]
  rw [integral_map (mesh_meas k).aemeasurable
    (show Continuous (fun z : ↥Band => z.val^2) by fun_prop).aestronglyMeasurable,rounded_square]
  simp_rw [sub_mul,one_mul]
  rw [Finset.sum_sub_distrib,f]
  have j : (∑ i ∈ Finset.range (k+1), slabMass α k i * (β^2/2*squareStep k i)/2) =
      β^2/4 * ∑ i ∈ Finset.range (k+1), slabMass α k i * squareStep k i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [j]
  ring

-- REPORTS
end SK
end
end
#check SK.slab_nonneg
#print axioms SK.slab_nonneg
#check SK.slab_square
#print axioms SK.slab_square
#check SK.rounded_square
#print axioms SK.rounded_square
#check SK.denominator_penalty
#print axioms SK.denominator_penalty
