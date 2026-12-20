module
public import SKColdPositiveMatrixComparison
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
open Set Finset
open scoped BigOperators Classical Topology
namespace SKCold.Winding

/-- Finite positive matrix trajectories with entrywise Lebowitz derivative
comparison have a uniform scalar row-mass barrier. The interaction is an
arbitrary actual nonnegative matrix; no translation invariance, centering,
point sampling, or spectral assumption enters this bound. -/
theorem positive_matrix_row_riccati {V : Type} [Fintype V]
    {c χ L : ℝ} (hχ : 0≤χ) (hχc : χ<c) (hL : 0≤L)
    (J : V→V→ℝ) (hJ : ∀ i j,0≤J i j) (hJr : ∀ i,(∑ j : V,J i j)≤χ)
    (G G' : ℝ→V→V→ℝ)
    (hN : ∀ t∈Icc (0:ℝ) 1,∀ i j,0≤G t i j)
    (hM : ∀ t∈Icc (0:ℝ) 1,∀ i,(∑ j : V,G t i j)≤L)
    (hC : ∀ i j,ContinuousOn (fun t=>G t i j) (Icc (0:ℝ) 1))
    (hD : ∀ t∈Ico (0:ℝ) 1,∀ i j,HasDerivAt (fun x=>G x i j) (G' t i j) t)
    (hR : ∀ t∈Ico (0:ℝ) 1,∀ i j,G' t i j≤matrixRowProduct J (G t) (G t) i j)
    (h0 : ∀ i,(∑ j : V,G 0 i j)≤c⁻¹) :
    ∀ t∈Icc (0:ℝ) 1,∀ i,(∑ j : V,G t i j)≤(c-χ*t)⁻¹ := by
  let U (x : ℝ) (i : V) := ∑ j : V,G x i j
  let U' (x : ℝ) (i : V) := ∑ j : V,G' x i j
  let w (x : ℝ) := (c-χ*x)⁻¹
  let D (i : V) (x : ℝ) := U x i-w x
  let D' (i : V) (x : ℝ) := U' x i-χ*(w x)^2
  let C := χ*(L+(c-χ)⁻¹)
  have hc : 0<c-χ := sub_pos.mpr hχc
  have hCx : 0≤C := mul_nonneg hχ (add_nonneg hL (inv_nonneg.mpr hc.le))
  have hx (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : c-χ≤c-χ*t := by
    have h := mul_le_mul_of_nonneg_left ht.2 hχ
    linarith
  have hwC : ContinuousOn w (Icc (0:ℝ) 1) := by
    apply ContinuousOn.inv₀ (show ContinuousOn (fun x : ℝ=>c-χ*x) _ from by fun_prop)
    exact fun t ht=>(hc.trans_le (hx t ht)).ne'
  have hwD (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : HasDerivAt w (χ*(w t)^2) t := by
    have hf : HasDerivAt (fun x : ℝ=>c-χ*x) (-χ) t := by
      simpa only [mul_one,neg_mul,sub_eq_add_neg] using ((hasDerivAt_id' t).const_mul (-χ)).const_add c
    refine (hf.inv (hc.trans_le (hx t ⟨ht.1,ht.2.le⟩)).ne').congr_deriv ?_
    unfold w
    field_simp
  have hDE (t : ℝ) (i : V) : D i t≤totalPositivePart D t := by
    exact (le_max_left _ _).trans (Finset.single_le_sum
      (f := fun k : V=>max (D k t) 0) (fun j _=>le_max_right _ _) (Finset.mem_univ i))
  have hSP (t : ℝ) : 0≤totalPositivePart D t := Finset.sum_nonneg fun _ _=>le_max_right _ _
  have hRC (t : ℝ) (ht : t∈Ico (0:ℝ) 1) (a : V) :
      U' t a≤∑ i : V,∑ j : V,G t a i*J i j*U t j := by
    unfold U' U
    calc
      _ ≤ ∑ b : V,matrixRowProduct J (G t) (G t) a b := Finset.sum_le_sum (fun b _=>hR t ht a b)
      _ = _ := by
        unfold matrixRowProduct
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  have hGJ (t : ℝ) (ht : t∈Ico (0:ℝ) 1) (a : V) :
      (∑ i : V,∑ j : V,G t a i*J i j)≤χ*U t a := by
    calc
      _ ≤ ∑ i : V,G t a i*χ := by
        apply Finset.sum_le_sum
        intro i _
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hJr i) (hN t ⟨ht.1,ht.2.le⟩ a i)
      _ = _ := by rw [←Finset.sum_mul,mul_comm]
  have hSlope (t : ℝ) (ht : t∈Ico (0:ℝ) 1) (a : V) : D' a t≤C*totalPositivePart D t := by
    let S := totalPositivePart D t
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hw0 : 0≤w t := inv_nonneg.mpr (hc.trans_le (hx t ht')).le
    have hw1 : w t≤(c-χ)⁻¹ := inv_anti₀ hc (hx t ht')
    have hU : U t a≤L := hM t ht' a
    have hi (i j : V) : G t a i*J i j*U t j≤G t a i*J i j*(w t+S) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hN t ht' a i) (hJ i j))
      exact sub_le_iff_le_add'.mp (hDE t j)
    have hA := (hRC t ht a).trans (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hi i j)
    simp only [←Finset.sum_mul] at hA
    have hA' := hA.trans (mul_le_mul_of_nonneg_right (hGJ t ht a) (add_nonneg hw0 (hSP t)))
    have hB := mul_le_mul_of_nonneg_right (hDE t a) (mul_nonneg hχ hw0)
    have hD' := mul_le_mul_of_nonneg_right hU (mul_nonneg hχ (hSP t))
    have hE := mul_le_mul_of_nonneg_right hw1 (mul_nonneg hχ (hSP t))
    unfold D' C
    change U' t a-χ*(w t)^2≤χ*(L+(c-χ)⁻¹)*S
    change U' t a≤χ*U t a*(w t+S) at hA'
    change (U t a-w t)*(χ*w t)≤S*(χ*w t) at hB
    linarith only [hA',hB,hD',hE]
  have hcmp := positivePart_comparison hCx D D'
    (fun i=>(continuousOn_finsetSum _ (fun j _=>hC i j)).sub hwC)
    (fun t ht i=>(HasDerivAt.fun_sum (u:=(Finset.univ : Finset V)) (fun j _=>hD t ht i j)).sub (hwD t ht))
    (fun i=>sub_nonpos.mpr (by simpa only [U,w,mul_zero,sub_zero] using h0 i)) hSlope
  exact fun t ht i=>sub_nonpos.mp (hcmp t ht i)

end SKCold.Winding
end
#print axioms SKCold.Winding.positive_matrix_row_riccati
