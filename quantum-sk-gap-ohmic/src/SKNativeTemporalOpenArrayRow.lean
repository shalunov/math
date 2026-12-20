module
public import SKNativeTemporalMeshCoefficient
public import SKNativeTemporalCovarianceNormalized
import all SKColdOpenArrayRow

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators Topology
namespace SKCold.Current
open Winding

theorem actual_temporal_open_slope {n : ℕ} {Γ h s : ℝ} (hΓ : 0<Γ) (hh : 0<h)
    (hs : 0≤s) {B : Fin (n+1)→Fin (n+1)→ℝ} (hB : ∀ i j,0≤B i j) (a b : Fin (n+1)) :
    deriv (fun x=>h*openArrayPairInterp (meshFreeBond (rho Γ h)) B x a b) s ≤
      matrixRowProduct (fun i j=>(B i j*timeSegmentLoss Γ h i j+B j i*timeSegmentLoss Γ h j i)/h)
        (fun i j=>h*openArrayPairInterp (meshFreeBond (rho Γ h)) B s i j) (fun i j=>h*openArrayPairInterp (meshFreeBond (rho Γ h)) B s i j) a b := by
  let g := meshFreeBond (rho Γ h)
  let L : MeshEdge n→ℝ := openMatrixJ g (fun _ _=>0)
  let J := openMatrixJ 0 B
  let G := openArrayPairInterp (meshFreeBond (rho Γ h)) B s
  have hg : 0≤g := meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
  have hL (e : MeshEdge n) : 0≤L e := by cases e <;> simp [L,openMatrixJ,hg]
  have hJ (e : MeshEdge n) : 0≤J e := by cases e <;> simp [J,openMatrixJ,hB]
  let F := fun e : MeshEdge n=>timeSegmentLoss Γ h (meshSrc n e) (meshDst n e)
  have hH (e : MeshEdge n) : 0≤retardedInterp L J s e := add_nonneg (hL e) (mul_nonneg hs (hJ e))
  have hD := retarded_expect_hasDerivAt (meshSrc n) (meshDst n) L J (endpointParity a b) s
  have hOrd : deriv (fun x=>openArrayPairInterp g B x a b) s≤
      ∑ e : MeshEdge n,J e*F e*(G b (meshDst n e)*G (meshSrc n e) a+
        G a (meshDst n e)*G (meshSrc n e) b) := by
    change deriv (fun x=>spinExpect (bondAction (meshSrc n) (meshDst n) (retardedInterp L J x)) (endpointParity a b)) s≤_
    rw [hD.deriv]
    apply Finset.sum_le_sum
    intro e _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hJ e)
    let c := meshSrc n e
    let d := meshDst n e
    let q := Real.exp (-(4*Γ)*(h*|(c.val:ℝ)-(d.val:ℝ)|))
    have hq : q∈Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (by
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hh.le (abs_nonneg _)))⟩
    have hp := originalSpin_temporal_cov_bound (meshSrc n) (meshDst n) hH
      (temporalSegment c d) a b c d hq
      (temporalSegment_product hΓ hh B s c d).symm.le
      (fun cap hp=>temporalSegment_connects cap c d hp)
    exact hp
  have hDer : HasDerivAt (fun x=>openArrayPairInterp (meshFreeBond (rho Γ h)) B x a b)
      (deriv (fun x=>openArrayPairInterp (meshFreeBond (rho Γ h)) B x a b) s) s := by
    have h0 := retarded_expect_hasDerivAt (meshSrc n) (meshDst n) L J (endpointParity a b) s
    exact h0.congr_deriv h0.deriv.symm
  rw [(hDer.const_mul h).deriv]
  refine (mul_le_mul_of_nonneg_left hOrd hh.le).trans_eq ?_
  unfold MeshEdge
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [J,F,openMatrixJ,meshSrc,meshDst,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,zero_add]
  have hfirst (i j : Fin (n+1)) : B i j*timeSegmentLoss Γ h i j*(G b j*G i a)=B i j*timeSegmentLoss Γ h i j*(G a i*G j b) := by
    rw [show G b j=G j b from openArrayPairInterp_symm _ _ _ _ _,
      show G i a=G a i from openArrayPairInterp_symm _ _ _ _ _,mul_comm (G j b)]
  have hswap : (∑ i : Fin (n+1),∑ j : Fin (n+1),B i j*timeSegmentLoss Γ h i j*(G a j*G i b)) =
      ∑ i : Fin (n+1),∑ j : Fin (n+1),B j i*timeSegmentLoss Γ h j i*(G a i*G j b) := Finset.sum_comm
  simp only [mul_add,Finset.sum_add_distrib,hfirst,hswap]
  unfold matrixRowProduct
  simp only [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp
  ring

/-- Exact actual original finite-volume integrated correlation bound
for a retarded cell matrix with a checked row mass budget. -/
theorem actual_temporal_open_array_integrated_row_cap {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h χ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h) (hχ : 0≤χ)
    (hMargin : χ<(Γ⁻¹+h)⁻¹) {n : ℕ} {x : Fin (n+1)→ℝ} (hx : regular h x)
    (B : Fin (n+1)→Fin (n+1)→ℝ) (hB : ∀ i j,0≤B i j)
    (hRow : ∀ i,(∑ j : Fin (n+1),(B i j*timeSegmentLoss Γ h i j+B j i*timeSegmentLoss Γ h j i)/h)≤χ) (a : Fin (n+1)) :
    (∑ b : Fin (n+1),h*spinExpect
        (bondAction (meshSrc n) (meshDst n) (openMatrixJ (meshFreeBond (rho Γ h)) B))
        (endpointParity a b))≤((Γ⁻¹+h)⁻¹-χ)⁻¹ := by
  let g := meshFreeBond (rho Γ h)
  let G (x : ℝ) (i j : Fin (n+1)) := h*openArrayPairInterp g B x i j
  let G' (x : ℝ) (i j : Fin (n+1)) := deriv (fun s=>G s i j) x
  let J (i j : Fin (n+1)) := (B i j*timeSegmentLoss Γ h i j+B j i*timeSegmentLoss Γ h j i)/h
  have hg : 0≤g := meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
  have hJ (i j : Fin (n+1)) : 0≤J i j := div_nonneg (add_nonneg
      (mul_nonneg (hB i j) (timeSegmentLoss_nonneg hΓ.le hh.le i j))
      (mul_nonneg (hB j i) (timeSegmentLoss_nonneg hΓ.le hh.le j i))) hh.le
  have hN (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (i j : Fin (n+1)) : 0≤G s i j :=
    mul_nonneg hh.le (openArrayPairInterp_range hg hs.1 hB i j).1
  have hM (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (i : Fin (n+1)) :
      (∑ j : Fin (n+1),G s i j)≤(n+1:ℕ)*h := by
    calc
      _ ≤ ∑ _j : Fin (n+1),h := Finset.sum_le_sum fun j _=>by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (openArrayPairInterp_range hg hs.1 hB i j).2 hh.le
      _ = _ := by simp
  have hInit (i : Fin (n+1)) : (∑ j : Fin (n+1),G 0 i j)≤((Γ⁻¹+h)⁻¹)⁻¹ := by
    have hF (j : Fin (n+1)) : openArrayPairInterp g B 0 i j=
        openArrayPairInterp g (fun _ _=>0) 0 i j := by
      simp only [openArrayPairInterp,show ∀ L J : MeshEdge n→ℝ,retardedInterp L J 0=L by
        intro L J; funext e; simp [retardedInterp]]
    simp only [G,hF,inv_inv]
    exact physicalOpenFree_row_cap prior hΓ hh hx i
  have h := positive_matrix_row_riccati hχ hMargin (by positivity : 0≤(n+1:ℕ)*h)
    J hJ hRow G G' hN hM
    (fun i j=>((continuous_iff_continuousAt.mpr fun s=>
      (openArrayPairInterp_contDeriv g B h s i j).continuousAt)).continuousOn)
    (fun s _ i j=>openArrayPairInterp_contDeriv g B h s i j)
    (fun s hs i j=>actual_temporal_open_slope hΓ hh hs.1 hB i j) hInit
    1 ⟨zero_le_one,le_rfl⟩ a
  simpa only [G,g,mul_one,openArrayPairInterp_one] using h

end SKCold.Current
end
#print axioms SKCold.Current.actual_temporal_open_slope
#print axioms SKCold.Current.actual_temporal_open_array_integrated_row_cap
