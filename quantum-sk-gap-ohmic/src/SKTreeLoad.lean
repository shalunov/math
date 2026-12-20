module
public import SKClusterLabel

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

abbrev ClusterNoise (m l : ℕ) := (Fin l × Finset (Fin m)) ⊕ Fin m
def treeLoad (x : ReplicaTape) (k l : ℕ) (B : ℕ → ℝ) (M V : Fin m → ℝ) :
    ClusterNoise m l → Fin m → ℝ :=
  Sum.elim (fun e i => if cluster x k e.1 i = e.2 then Real.sqrt (B (e.1.val+1) - B e.1) * M i else 0)
    (fun e i => if i = e then Real.sqrt (V i) else 0)

theorem mark_product {S : Type} [Fintype S] [DecidableEq S] (a b : S) (u v : ℝ) :
    (∑ e : S, (if a=e then u else 0) * (if b=e then v else 0)) =
    if a=b then u*v else 0 := by
  simp [ite_mul,mul_ite]

theorem cluster_sum (B : ℕ → ℝ) (b : B 0 = 0) {s : ℕ} (h : s ≤ l) (u v : ℝ) :
    (∑ j : Fin l, if j.val < s then (B (j.val+1)-B j.val)*u*v else 0) = B s*u*v := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < s then (B (j+1)-B j)*u*v else 0),← Finset.sum_filter]
  have f : (Finset.range l).filter (· < s) = Finset.range s := by
    ext j;simp only [Finset.mem_filter,Finset.mem_range];omega
  rw [f,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_range_sub,b,sub_zero]

theorem tree_cov (hg : 0 ≤ Γ) (hb : 0 < β)
    (t : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (B : ℕ → ℝ) (b : B 0 = 0) (c : Monotone B) (M V : Fin m → ℝ) (h : ∀ i, 0 ≤ V i)
    (i j : Fin m) (a : shared x k l i j ≤ l) :
    rowDot (treeLoad x k l B M V) i j =
      B (shared x k l i j) * M i * M j + if i = j then V i else 0 := by
  simp only [rowDot,treeLoad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,mark_product]
  congr 1
  · rw [← cluster_sum B b a]
    refine Finset.sum_congr rfl fun u _ => ?_
    have w : cluster x k u i = cluster x k u j ↔ u.val < shared x k l i j := by
      rw [cluster_eq hg hb t hx,shared]
      split_ifs with v
      · exact iff_of_true (Or.inl v) u.isLt
      exact or_iff_right v
    rw [if_congr w rfl rfl]
    split_ifs
    · rw [show ∀ x a b : ℝ, x*a*(x*b) = x^2*a*b from fun x a b => by ring,
        Real.sq_sqrt (sub_nonneg.mpr (c (Nat.le_succ _)))]
    rfl
  split_ifs with v
  · subst j;rw [← sq, Real.sq_sqrt (h i)]
  rfl

-- REPORTS
end SK
end
end
#check SK.mark_product
#print axioms SK.mark_product
#check SK.cluster_sum
#print axioms SK.cluster_sum
#check SK.tree_cov
#print axioms SK.tree_cov
