module
public import SKColdWindingRenewalRiccati
public import SKColdPositiveMatrixComparison

@[expose] public section
noncomputable section
open Filter Topology Set Finset
open scoped ENNReal Classical
namespace SKCold.Winding

theorem mass_seriesRenewal {F P : ℤ → ℝ≥0∞} (τ : ℝ≥0∞) :
    mass (seriesRenewal F P τ)=∑' n : ℕ,τ^n*(mass F*(mass P)^n) := by
  unfold mass seriesRenewal
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_mul_left]
  exact congrArg (fun q => τ^n*q) (mass_convolutionSteps F P n)

theorem mass_seriesRenewal_ne_top {F P : ℤ → ℝ≥0∞} {τ : ℝ≥0∞}
    (hτ : τ≤1) (hF : mass F≠∞) (hP : mass P<1) :
    mass (seriesRenewal F P τ)≠∞ := by
  rw [mass_seriesRenewal]
  have h : (∑' n : ℕ,τ^n*(mass F*(mass P)^n)) ≤
      ∑' n : ℕ,mass F*(mass P)^n :=
    ENNReal.tsum_le_tsum (fun n => (mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := n) zero_le hτ) (zero_le : 0≤mass F*(mass P)^n)).trans_eq (one_mul _))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric] at h
  exact ne_top_of_le_ne_top (seriesRenewal_bound_ne_top hF hP) h

/-- A finite physical interval sees no more than the full lifted convolution
in the positive quadratic renewal equation. This stage is independent of the
spin action and supplies the correct direction when restricting the
infinite-line supersolution to the true finite-volume vertices. -/
theorem renewal_matrix_restriction {V : Type} [Fintype V] (v : V ↪ ℤ)
    (F K G : ℤ → ℝ≥0∞) (a b : V) :
    (∑ i : V,∑ j : V, F (v i-v a)*K (v j-v i)*G (v b-v j)) ≤
      latticeConv (latticeConv F K) G (v b-v a) := by
  let w : V ↪ ℤ :=
    ⟨fun i => v i-v a,fun i j h => v.injective (by change v i-v a=v j-v a at h; omega)⟩
  have hEq (i j : V) :
      F (v i-v a)*K (v j-v i)*G (v b-v j) =
      F (w i)*K (w j-w i)*G (v b-v a-w j) := by
    change _ = F (v i-v a)*K ((v j-v a)-(v i-v a))*G ((v b-v a)-(v j-v a))
    rw [show (v j-v a)-(v i-v a)=v j-v i by omega,
      show (v b-v a)-(v j-v a)=v b-v j by omega]
  simp only [hEq]
  have hTu (x : ℤ) : (∑' j : V,F x*K (w j-x)*G (v b-v a-w j)) ≤
      ∑' z : ℤ,F x*K (z-x)*G (v b-v a-z) :=
    ENNReal.tsum_comp_le_tsum_of_injective w.injective (fun z => F x*K (z-x)*G (v b-v a-z))
  calc
    _ = ∑' i : V,∑' j : V,F (w i)*K (w j-w i)*G (v b-v a-w j) := by
      simp only [tsum_fintype]
    _ ≤ ∑' i : V,∑' z : ℤ,F (w i)*K (z-w i)*G (v b-v a-z) :=
      ENNReal.tsum_le_tsum (fun i => hTu (w i))
    _ ≤ ∑' x : ℤ,∑' z : ℤ,F x*K (z-x)*G (v b-v a-z) :=
      ENNReal.tsum_comp_le_tsum_of_injective w.injective
        (fun x => ∑' z : ℤ,F x*K (z-x)*G (v b-v a-z))
    _ = _ := by
      unfold latticeConv
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_right]

theorem real_renewal_matrix_restriction {V : Type} [Fintype V] (v : V ↪ ℤ)
    (F K G : ℤ → ℝ≥0∞) (hF : mass F≠∞) (hK : mass K≠∞) (hG : mass G≠∞)
    (a b : V) :
    matrixRowProduct (fun i j => (K (v j-v i)).toReal)
        (fun i j => (F (v j-v i)).toReal) (fun i j => (G (v j-v i)).toReal) a b ≤
      (latticeConv (latticeConv F K) G (v b-v a)).toReal := by
  have hFull : mass (latticeConv (latticeConv F K) G)≠∞ := by
    rw [mass_latticeConv,mass_latticeConv]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hF hK) hG
  have hFin := ne_top_of_le_ne_top hFull
    (ENNReal.le_tsum (v b-v a) : latticeConv (latticeConv F K) G (v b-v a) ≤ _)
  have hSub := renewal_matrix_restriction v F K G a b
  have hNN := ne_top_of_le_ne_top hFin hSub
  have hEntry (L : ℤ → ℝ≥0∞) (hL : mass L≠∞) (z : ℤ) : L z≠∞ :=
    ne_top_of_le_ne_top hL (ENNReal.le_tsum z : L z≤_)
  let U := fun (i j : V) => F (v i-v a)*K (v j-v i)*G (v b-v j)
  have hU (i j : V) : U i j≠∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (hEntry F hF _) (hEntry K hK _)) (hEntry G hG _)
  have hRow (i : V) : (∑ j : V,U i j)≠∞ :=
    ENNReal.sum_ne_top.mpr fun j _ => hU i j
  have hR :
      (∑ i : V,∑ j : V,U i j).toReal=matrixRowProduct (fun i j => (K (v j-v i)).toReal)
        (fun i j => (F (v j-v i)).toReal) (fun i j => (G (v j-v i)).toReal) a b := by
    rw [ENNReal.toReal_sum (fun i _ => hRow i)]
    unfold matrixRowProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.toReal_sum (fun j _ => hU i j)]
    exact Finset.sum_congr rfl (fun j _ => by simp only [U,ENNReal.toReal_mul])
  have h' : (∑ i : V,∑ j : V,U i j).toReal≤
      (latticeConv (latticeConv F K) G (v b-v a)).toReal :=
    (ENNReal.toReal_le_toReal hNN hFin).mpr hSub
  rwa [hR] at h'

end SKCold.Winding
end
#print axioms SKCold.Winding.mass_seriesRenewal_ne_top
#print axioms SKCold.Winding.renewal_matrix_restriction
#print axioms SKCold.Winding.real_renewal_matrix_restriction
