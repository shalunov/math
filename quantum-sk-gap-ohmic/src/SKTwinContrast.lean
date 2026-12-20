module
public import SKTwinGroups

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

def across (x : ReplicaTape) (U V : Finset ℕ) := ∑ i ∈ U, ∑ j ∈ V, pairRead x i j

theorem across_history (β : ℝ) (p : ℕ → History n) (U V : Finset ℕ) :
    across (fullTape β p) U V =
    (∑ a, (∑ i ∈ U, timeMean β a (p i)) * (∑ j ∈ V, timeMean β a (p j))) / n := by
  unfold across pairRead fullTape
  simp only [static_formula,← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_comm (s:=V) (t:=Finset.univ)]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul,Finset.mul_sum]

theorem twin_contrast (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (U V : Finset ℕ) (z : ℝ) :
    0 ≤ across x U U + across x V V - 2 * across x U V +
      2*z*(across x {0} U - across x {0} V) + z^2*pairRead x 0 0 := by
  refine support_test s hx (F:=fun y => across y U U + across y V V - 2 * across y U V +
    2*z*(across y {0} U - across y {0} V) + z^2*pairRead y 0 0) (by unfold across;fun_prop) ?_
  intro n _ p
  have h : pairRead (fullTape β p) 0 0 = (∑ a, timeMean β a (p 0)*timeMean β a (p 0)) / n :=
    static_formula β (p 0,p 0)
  simp only [across_history,h,Finset.sum_singleton,← add_div,← sub_div,← mul_div_assoc]
  apply div_nonneg _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro a _
  simp only [← Finset.mul_sum]
  convert sq_nonneg ((∑ i ∈ U, timeMean β a (p i)) - (∑ i ∈ V, timeMean β a (p i)) +
    z * timeMean β a (p 0)) using 1
  ring

theorem across_cap (h : capped x m q) (r : ∀ i ∈ U, i < m) (l : -1 ≤ q) :
    across x U U ≤ U.card * (U.card*q + 2) := by
  have v (i : ℕ) (a : i ∈ U) : (∑ j ∈ U, pairRead x i j) ≤ U.card*q + 2 := by
    calc
      _ ≤ ∑ j ∈ U, (q + if j = i then 2 else 0) := by
        apply Finset.sum_le_sum
        intro j b
        by_cases t : j = i
        · subst j
          rw [if_pos rfl]
          exact (show pairRead x i i ≤ 1 from (x (i,i)).property.2).trans (by linarith)
        rw [if_neg t,add_zero]
        exact h i (r i a) j (r j b) (Ne.symm t)
      _ = _ := by simp [Finset.sum_add_distrib,a]
  exact (Finset.sum_le_sum v).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

-- REPORTS
end SK
end
end
#check SK.across_history
#print axioms SK.across_history
#check SK.twin_contrast
#print axioms SK.twin_contrast
#check SK.across_cap
#print axioms SK.across_cap
