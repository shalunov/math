module
public import SKColdOriginalHighFieldCap
public import SKColdFiniteEntryRenewal
import all SKColdOpenArrayRow

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped BigOperators Classical Topology Matrix.Norms.Operator
namespace SKCold.Current
open Winding

/-- The actual h-scaled free telegraph two-point matrix on the open
window, before adding a single retarded coupling. -/
def physicalOpenFreeMatrix {n : ℕ} (Γ h : ℝ) (x : Fin (n+1)→ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j=>h*rho Γ |x j-x i|

def physicalOpenRetardedRowMatrix {n : ℕ} (h : ℝ) (B : Fin (n+1)→Fin (n+1)→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j=>(B i j+B j i)/h

private theorem ordinary_OpenArrayInterp_zero {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h) {n : ℕ}
    {x : Fin (n+1)→ℝ} (hx : regular h x) (B : Fin (n+1)→Fin (n+1)→ℝ) (a b : Fin (n+1)) :
    openArrayPairInterp (meshFreeBond (rho Γ h)) B 0 a b=rho Γ |x b-x a| := by
  have hA : openArrayPairInterp (meshFreeBond (rho Γ h)) B 0 a b=
      openPhysicalPair Γ h (fun _=>0) x 0 a b := by
    unfold openArrayPairInterp openPhysicalPair
    congr 2
    funext e
    cases e <;> simp [openPhysicalFamily,retardedInterp,openMatrixJ,openMeshJ]
  exact hA.trans (openPhysicalPair_zero prior hΓ hh (fun _=>0) hx a b)

private theorem matrixRowProduct_eq_mul_mul {V : Type} [Fintype V]
    (J G : Matrix V V ℝ) (a b : V) :
    matrixRowProduct J G G a b=(G*J*G) a b := by
  unfold matrixRowProduct
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_comm

/-- The literal normalized physical open array is dominated by the genuine
finite-dimensional positive Neumann majorant, which is not only a scalar
mass bound. Its row mass is sharp enough to exploit the local cap `G≤h`,
and its first positive convolution is retained exactly. -/
theorem original_open_array_entry_renewal_bound {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h χ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h) (hχ : 0≤χ)
    (hMargin : χ<(Γ⁻¹+h)⁻¹) {n : ℕ} {x : Fin (n+1)→ℝ} (hx : regular h x)
    (B : Fin (n+1)→Fin (n+1)→ℝ) (hB : ∀ i j,0≤B i j)
    (hRow : ∀ i,(∑ j : Fin (n+1),(B i j+B j i)/h)≤χ) :
    let F := physicalOpenFreeMatrix Γ h x
    let J := physicalOpenRetardedRowMatrix h B
    let H := finiteEntryRenewal F J 1
    (∀ a b, h*spinExpect
        (bondAction (meshSrc n) (meshDst n) (openMatrixJ (meshFreeBond (rho Γ h)) B))
        (endpointParity a b) ≤ min h (H a b)) ∧
    (∀ a, (∑ b : Fin (n+1),H a b)≤((Γ⁻¹+h)⁻¹-χ)⁻¹) ∧
    (∀ a b, F a b+(F*J*F) a b≤H a b) := by
  intro F J H
  let A := Γ⁻¹+h
  let L := h+A*(1-χ*A)⁻¹
  let g := meshFreeBond (rho Γ h)
  let B' (s : ℝ) := finiteEntryRenewal F J s
  let D (s : ℝ) := B' s*J*B' s
  let G (s : ℝ) (i j : Fin (n+1)) := h*openArrayPairInterp g B s i j
  let G' (s : ℝ) (i j : Fin (n+1)) := deriv (fun t=>G t i j) s
  have hA : 0<A := add_pos (inv_pos.mpr hΓ) hh
  have hr : χ*A<1 := by
    have h := mul_lt_mul_of_pos_right hMargin hA
    change χ*A<A⁻¹*A at h
    rwa [inv_mul_cancel₀ hA.ne'] at h
  have hLA : 0<A*(1-χ*A)⁻¹ := mul_pos hA (inv_pos.mpr (sub_pos.mpr hr))
  have hL : 0≤L := add_nonneg hh.le hLA.le
  have hF (i j : Fin (n+1)) : 0≤F i j := mul_nonneg hh.le (Real.exp_pos _).le
  have hJ (i j : Fin (n+1)) : 0≤J i j := div_nonneg (add_nonneg (hB i j) (hB j i)) hh.le
  have hg : 0≤g := meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
  have hFn : ‖F‖≤A := by
    apply matrix_opNorm_le_rows F hF hA.le
    intro i
    have h := physicalOpenFree_row_cap prior hΓ hh hx i
    simp_rw [ordinary_OpenArrayInterp_zero prior hΓ hh hx] at h
    exact h
  have hJn : ‖J‖≤χ := matrix_opNorm_le_rows J hJ hχ hRow
  have hNorm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖t • (J*F)‖≤χ*A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    calc
      _ ≤ 1*‖J*F‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ χ*A := by
        rw [one_mul]
        exact (norm_mul_le _ _).trans (mul_le_mul hJn hFn (norm_nonneg F) hχ)
  have hSn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖B' t‖≤A*(1-χ*A)⁻¹ := by
    have h := hNorm t ht
    refine (finiteEntryRenewal_norm_le F J (h.trans_lt hr)).trans ?_
    exact mul_le_mul hFn (inv_anti₀ (sub_pos.mpr hr) (sub_le_sub_left h 1))
      (inv_nonneg.mpr (sub_nonneg.mpr (h.trans hr.le))) hA.le
  have hB0 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i j : Fin (n+1)) : 0≤B' t i j :=
    finiteEntryRenewal_nonneg F J hF hJ ht.1 ((hNorm t ht).trans_lt hr) i j
  have hBD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i j : Fin (n+1)) :
      HasDerivAt (fun s=>B' s i j) (D t i j) t :=
    finiteEntryRenewal_riccati F J ((hNorm t ht).trans_lt hr) i j
  have hcmp := positiveMatrix_comparison hL J hJ G B' G' D
    (fun t ht i j=>by
      obtain ⟨h0,h1⟩ := openArrayPairInterp_range hg ht.1 hB i j
      have hle : G t i j≤h := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hh.le
      exact ⟨mul_nonneg hh.le h0,hle.trans (le_add_of_nonneg_right hLA.le)⟩)
    (fun t ht i j=>⟨hB0 t ht i j,((le_abs_self _).trans
      ((matrix_abs_entry_le_opNorm (B' t) i j).trans (hSn t ht))).trans
        (le_add_of_nonneg_left hh.le)⟩)
    (fun i j t _=>
      (openArrayPairInterp_contDeriv g B h t i j).continuousAt.continuousWithinAt)
    (fun i j t ht=>
      (hBD t ht i j).continuousAt.continuousWithinAt)
    (fun t _ i j=>openArrayPairInterp_contDeriv g B h t i j)
    (fun t ht i j=>hBD t ⟨ht.1,ht.2.le⟩ i j)
    (fun t ht i j=>openArrayPairInterp_slope_le hg hh ht.1 hB i j)
    (fun t _ i j=>(matrixRowProduct_eq_mul_mul J (B' t) i j).le)
    (fun i j=>by
      dsimp [G,B',g,F,finiteEntryRenewal,physicalOpenFreeMatrix]
      rw [ordinary_OpenArrayInterp_zero prior hΓ hh hx,zero_smul,sub_zero,Ring.inverse_one,mul_one]
      exact le_rfl)
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have htNorm : ‖J*F‖<1 := by simpa only [one_smul] using (hNorm 1 h1).trans_lt hr
  refine ⟨?_,?_,finiteEntryRenewal_first F J hF hJ htNorm⟩
  · intro a b
    rw [←openArrayPairInterp_one]
    apply le_min
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (openArrayPairInterp_range hg zero_le_one hB a b).2 hh.le
    · exact hcmp 1 h1 a b
  · intro a
    have he : A*(1-χ*A)⁻¹=(A⁻¹-χ)⁻¹ := by
      have h0 : 0<1-χ*A := sub_pos.mpr hr
      have h1 : 0<A⁻¹-χ := sub_pos.mpr hMargin
      field_simp
    exact ((matrix_nonneg_row_le_opNorm H (hB0 1 h1) a).trans (hSn 1 h1)).trans_eq he

end SKCold.Current
end
#print axioms SKCold.Current.original_open_array_entry_renewal_bound
