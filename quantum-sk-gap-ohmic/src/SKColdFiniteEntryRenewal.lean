module
public import SKColdPositiveMatrixComparison
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section
noncomputable section
open Set Filter Finset
open scoped BigOperators Classical Topology NNReal Matrix.Norms.Operator
namespace SKCold.Winding

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
private theorem matrix_pow_nonneg {P : Matrix V V ℝ} (hP : ∀ i j,0≤P i j) (n : ℕ) :
    ∀ i j,0≤(P^n) i j := by
  induction n with
  | zero => intro i j; by_cases h : i=j <;> simp [h]
  | succ n ih =>
      intro i j
      rw [pow_succ,Matrix.mul_apply]
      exact Finset.sum_nonneg (fun k _=>mul_nonneg (ih i k) (hP k j))

omit [Nonempty V] in
theorem matrix_abs_entry_le_opNorm (A : Matrix V V ℝ) (i j : V) : |A i j|≤‖A‖ := by
  have h : ‖A i j‖₊ ≤ (Finset.univ.sup fun k : V => ∑ l : V,‖A k l‖₊) :=
    (Finset.single_le_sum (f:=fun l : V=>‖A i l‖₊) (fun _ _=>zero_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun k : V=>∑ l : V,‖A k l‖₊) (Finset.mem_univ i))
  simpa only [Real.norm_eq_abs,Matrix.linfty_opNorm_def,coe_nnnorm] using
    (show (‖A i j‖₊:ℝ)≤((Finset.univ.sup fun k : V=>∑ l : V,‖A k l‖₊):ℝ≥0) from h)

omit [Nonempty V] in
theorem matrix_nonneg_row_le_opNorm (A : Matrix V V ℝ) (hA : ∀ i j,0≤A i j) (i : V) :
    (∑ j : V,A i j)≤‖A‖ := by
  have h := Finset.le_sup (f:=fun k : V=>∑ l : V,‖A k l‖₊) (Finset.mem_univ i)
  have h' : ((∑ l : V,‖A i l‖₊ : ℝ≥0):ℝ)≤((Finset.univ.sup fun k : V=>∑ l : V,‖A k l‖₊ : ℝ≥0):ℝ) := h
  simpa only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (hA i _),Matrix.linfty_opNorm_def] using h'

omit [Nonempty V] in
theorem matrix_opNorm_le_rows (A : Matrix V V ℝ) (hA : ∀ i j,0≤A i j)
    {M : ℝ} (hM : 0≤M) (hK : ∀ i,(∑ j : V,A i j)≤M) : ‖A‖≤M := by
  rw [Matrix.linfty_opNorm_def]
  let B : ℝ≥0 := ⟨M,hM⟩
  have hh : (Finset.univ.sup fun k : V=>∑ l : V,‖A k l‖₊)≤B := by
    apply Finset.sup_le
    intro i _
    change ((∑ l : V,‖A i l‖₊ : ℝ≥0):ℝ)≤M
    simp only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (hA i _)]
    exact hK i
  exact hh

private def matrixCoord (i j : V) : Matrix V V ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun A=>A i j,fun _ _=>rfl⟩,fun _ _=>rfl⟩ 1
    (fun A=>by
      change ‖A i j‖≤1*‖A‖
      simpa only [one_mul,Real.norm_eq_abs] using matrix_abs_entry_le_opNorm A i j)

/-- Genuine positive finite Neumann trajectory. Its total norm is
controlled by the same physical row mass as the scalar envelope, but
its first positive convolution is retained entry by entry. -/
def finiteEntryRenewal (F J : Matrix V V ℝ) (s : ℝ) : Matrix V V ℝ :=
  F * Ring.inverse (1-s • (J*F))

omit [Nonempty V] in
theorem finiteEntryRenewal_coord_hasSum (F J : Matrix V V ℝ) (s : ℝ)
    (h : ‖s • (J*F)‖<1) (i j : V) :
    HasSum (fun n : ℕ=>(F*(s • (J*F))^n) i j) (finiteEntryRenewal F J s i j) := by
  let _ : Nonempty V := ⟨i⟩
  have hh := (hasSum_geom_series_inverse (s • (J*F)) h).mul_left F
  exact (matrixCoord i j).hasSum hh

omit [Nonempty V] in
theorem finiteEntryRenewal_nonneg (F J : Matrix V V ℝ) (hF : ∀ i j,0≤F i j)
    (hJ : ∀ i j,0≤J i j) {s : ℝ} (hs : 0≤s) (h : ‖s • (J*F)‖<1) (i j : V) :
    0≤finiteEntryRenewal F J s i j := by
  have hP (a b : V) : 0≤(s • (J*F)) a b := by
    change 0≤s*(J*F) a b
    rw [Matrix.mul_apply]
    exact mul_nonneg hs (Finset.sum_nonneg (fun k _=>mul_nonneg (hJ a k) (hF k b)))
  rw [←(finiteEntryRenewal_coord_hasSum F J s h i j).tsum_eq]
  exact tsum_nonneg fun n=>by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ =>mul_nonneg (hF i k) (matrix_pow_nonneg hP n k j))

omit [Nonempty V] in
theorem finiteEntryRenewal_first (F J : Matrix V V ℝ) (hF : ∀ i j,0≤F i j)
    (hJ : ∀ i j,0≤J i j) (h : ‖J*F‖<1) (i j : V) :
    F i j+(F*J*F) i j≤finiteEntryRenewal F J 1 i j := by
  have hP (a b : V) : 0≤(J*F) a b := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (hJ a k) (hF k b))
  have hh := finiteEntryRenewal_coord_hasSum F J 1 (by simpa only [one_smul] using h) i j
  simp only [one_smul] at hh
  have hu (n : ℕ) : 0≤(F*(J*F)^n) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (hF i k) (matrix_pow_nonneg hP n k j))
  have hp := hh.summable.sum_le_tsum (Finset.range 2) (fun n _=>hu n)
  rw [hh.tsum_eq] at hp
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    pow_one,←mul_assoc] using hp

theorem finiteEntryRenewal_norm_le (F J : Matrix V V ℝ) {s : ℝ}
    (h : ‖s • (J*F)‖<1) : ‖finiteEntryRenewal F J s‖≤‖F‖*(1-‖s • (J*F)‖)⁻¹ := by
  unfold finiteEntryRenewal
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg F))
  rw [←geom_series_eq_inverse _ h]
  simpa only [norm_one,sub_self,zero_add] using tsum_geometric_le_of_norm_lt_one _ h

omit [Nonempty V] in
/-- Exact Riccati derivative of the genuine finite positive Neumann
trajectory, using the actual inverse (not a postulated ODE solution). -/
theorem finiteEntryRenewal_riccati (F J : Matrix V V ℝ) {s : ℝ}
    (h : ‖s • (J*F)‖<1) (i j : V) :
    HasDerivAt (fun x=>finiteEntryRenewal F J x i j)
      ((finiteEntryRenewal F J s*J*finiteEntryRenewal F J s) i j) s := by
  let P := J*F
  let U := Units.oneSub (s • P) h
  have hX := (((hasDerivAt_id' s).smul_const P).neg.const_add (1 : Matrix V V ℝ))
  have hm := (hasFDerivAt_ringInverse (𝕜:=ℝ) U).comp_hasDerivAt s hX
  have hG := hm.const_mul F
  have hh := (matrixCoord i j).hasFDerivAt.comp_hasDerivAt s hG
  have hh' : HasDerivAt (fun t=>(F * Ring.inverse (1 + -(t • P))) i j) _ s := hh
  have hf : (fun t=>(F * Ring.inverse (1 + -(t • P))) i j)=
      (fun t=>finiteEntryRenewal F J t i j) := by
    funext t
    simp only [finiteEntryRenewal,P,sub_eq_add_neg]
  rw [hf] at hh'
  apply hh'.congr_deriv
  simp only [finiteEntryRenewal,neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    ←Ring.inverse_unit U,U,Units.val_oneSub,P,mul_neg,neg_mul,neg_neg,mul_assoc,
    sub_eq_add_neg,one_smul]; rfl

end SKCold.Winding
end
#print axioms SKCold.Winding.finiteEntryRenewal_first
#print axioms SKCold.Winding.finiteEntryRenewal_norm_le
#print axioms SKCold.Winding.finiteEntryRenewal_riccati
