module
public import SKColdPositivePartComparison

@[expose] public section
noncomputable section
open Set Finset
open scoped BigOperators Classical
namespace SKCold.Winding

variable {V : Type} [Fintype V]

def matrixRowProduct (J F G : V → V → ℝ) (a b : V) : ℝ :=
  ∑ i : V, ∑ j : V, F a i * J i j * G j b

/-- Entry-wise positive matrix Riccati comparison on a finite free interval.
For a physical nonnegative Toeplitz supersolution restricted to the finite
graph, omitted outside entries only help the supersolution inequality.
The comparison needs no uniform bound in the graph size: the resulting
Toeplitz envelope is uniform. -/
theorem positiveMatrix_comparison {a b L : ℝ} (hL : 0≤L)
    (J : V → V → ℝ) (hJ : ∀ i j,0≤J i j)
    (G B G' B' : ℝ → V → V → ℝ)
    (hnG : ∀ t∈Icc a b, ∀ i j,0≤G t i j ∧ G t i j≤L)
    (hnB : ∀ t∈Icc a b, ∀ i j,0≤B t i j ∧ B t i j≤L)
    (hcG : ∀ i j,ContinuousOn (fun t => G t i j) (Icc a b))
    (hcB : ∀ i j,ContinuousOn (fun t => B t i j) (Icc a b))
    (hDG : ∀ t∈Ico a b, ∀ i j, HasDerivAt (fun x => G x i j) (G' t i j) t)
    (hDB : ∀ t∈Ico a b, ∀ i j, HasDerivAt (fun x => B x i j) (B' t i j) t)
    (hG : ∀ t∈Ico a b, ∀ i j, G' t i j≤matrixRowProduct J (G t) (G t) i j)
    (hB : ∀ t∈Ico a b, ∀ i j, matrixRowProduct J (B t) (B t) i j≤B' t i j)
    (h0 : ∀ i j,G a i j≤B a i j) :
    ∀ t∈Icc a b, ∀ i j,G t i j≤B t i j := by
  let D : V×V → ℝ → ℝ := fun ij t => G t ij.1 ij.2-B t ij.1 ij.2
  let D' : V×V → ℝ → ℝ := fun ij t => G' t ij.1 ij.2-B' t ij.1 ij.2
  let C := (L+L)*(∑ i : V,∑ j : V,J i j)
  have hC : 0≤C :=
    mul_nonneg (add_nonneg hL hL) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hJ i j)
  have hD (t : ℝ) (i j : V) : G t i j-B t i j≤totalPositivePart D t := by
    have h1 : D (i,j) t≤max (D (i,j) t) 0 := le_max_left _ _
    exact h1.trans (Finset.single_le_sum
      (f := fun p : V×V => max (D p t) 0) (fun p _ => le_max_right _ _) (Finset.mem_univ (i,j)))
  have hs (t : ℝ) : 0≤totalPositivePart D t :=
    Finset.sum_nonneg fun p _ => le_max_right _ _
  have hSlope (t : ℝ) (ht : t∈Ico a b) (i j : V) :
      matrixRowProduct J (G t) (G t) i j - matrixRowProduct J (B t) (B t) i j ≤
        C*totalPositivePart D t := by
    let P := totalPositivePart D t
    have ht' : t∈Icc a b := ⟨ht.1,ht.2.le⟩
    unfold matrixRowProduct
    rw [←Finset.sum_sub_distrib]
    simp only [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u : V,∑ v : V, ((L+L)*J u v)*P := by
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro v _
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hD t i u) (hJ u v)) (hnG t ht' v j).1
        have h2 := mul_le_mul_of_nonneg_left (hnG t ht' v j).2
          (mul_nonneg (hs t) (hJ u v))
        have h3 := mul_le_mul_of_nonneg_left (hD t v j)
          (mul_nonneg (hnB t ht' i u).1 (hJ u v))
        have h4 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hnB t ht' i u).2 (hJ u v)) (hs t)
        calc
          _ = (G t i u-B t i u)*J u v*G t v j +
            B t i u*J u v*(G t v j-B t v j) := by ring
          _ ≤ P*J u v*L+L*J u v*P := add_le_add (h1.trans h2) (h3.trans h4)
          _ = _ := by ring
      _ = _ := by
        unfold C
        simp only [Finset.mul_sum,Finset.sum_mul,P]
  have hM := positivePart_comparison hC D D'
    (fun ij => (hcG ij.1 ij.2).sub (hcB ij.1 ij.2))
    (fun t ht ij => (hDG t ht ij.1 ij.2).sub (hDB t ht ij.1 ij.2))
    (fun ij => sub_nonpos.mpr (h0 ij.1 ij.2))
    (fun t ht ij => (sub_le_sub (hG t ht ij.1 ij.2) (hB t ht ij.1 ij.2)).trans (hSlope t ht ij.1 ij.2))
  exact fun t ht i j => sub_nonpos.mp (hM t ht (i,j))

end SKCold.Winding
end
#print axioms SKCold.Winding.positiveMatrix_comparison
