module
public import SKColdFiniteRowRiccati
public import SKColdOpenMeshFreePair
public import SKColdPhysicalMeshMajorant
public import SKColdSameVertexCrop

@[expose] public section
noncomputable section
open MeasureTheory Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators Topology
namespace SKCold.Current
open Winding

/-- Arbitrary physically half-normalized ordered cell couplings. -/
def openArrayPairInterp {n : ℕ} (g : ℝ) (B : Fin (n+1)→Fin (n+1)→ℝ)
    (s : ℝ) (a b : Fin (n+1)) : ℝ :=
  spinExpect (bondAction (meshSrc n) (meshDst n)
    (retardedInterp (openMatrixJ g (fun _ _=>0)) (openMatrixJ 0 B) s)) (endpointParity a b)

theorem openArrayPairInterp_one {n : ℕ} (g : ℝ) (B : Fin (n+1)→Fin (n+1)→ℝ) (a b : Fin (n+1)) :
    openArrayPairInterp g B 1 a b=
      spinExpect (bondAction (meshSrc n) (meshDst n) (openMatrixJ g B)) (endpointParity a b) := by
  have h : retardedInterp (openMatrixJ g (fun _ _=>0)) (openMatrixJ 0 B) 1=openMatrixJ g B := by
    funext e
    cases e <;> simp [retardedInterp,openMatrixJ]
  rw [openArrayPairInterp,h]

private theorem openArrayPairInterp_contDeriv {n : ℕ} (g : ℝ)
    (B : Fin (n+1)→Fin (n+1)→ℝ) (h s : ℝ) (a b : Fin (n+1)) :
    HasDerivAt (fun x=>h*openArrayPairInterp g B x a b)
      (deriv (fun x=>h*openArrayPairInterp g B x a b) s) s := by
  have h0 := (retarded_expect_hasDerivAt (meshSrc n) (meshDst n) (openMatrixJ g (fun _ _=>0))
    (openMatrixJ 0 B) (endpointParity a b) s).const_mul h
  exact h0.congr_deriv h0.deriv.symm

private theorem openArrayPairInterp_symm {n : ℕ} (g : ℝ) (B : Fin (n+1)→Fin (n+1)→ℝ)
    (t : ℝ) (a b : Fin (n+1)) : openArrayPairInterp g B t a b=openArrayPairInterp g B t b a := by
  simp only [openArrayPairInterp,endpointParity,add_comm]

private theorem openArrayPairInterp_range {n : ℕ} {g s : ℝ} (hg : 0≤g) (hs : 0≤s)
    {B : Fin (n+1)→Fin (n+1)→ℝ} (hB : ∀ i j,0≤B i j) (a b : Fin (n+1)) :
    0≤openArrayPairInterp g B s a b ∧ openArrayPairInterp g B s a b≤1 := by
  let L := retardedInterp (openMatrixJ g (fun _ _=>0)) (openMatrixJ 0 B) s
  have hL (e : MeshEdge n) : 0≤L e := by
    cases e with
    | inl _ => simpa [L,retardedInterp,openMatrixJ] using hg
    | inr ij => simpa [L,retardedInterp,openMatrixJ] using mul_nonneg hs (hB ij.1 ij.2)
  let H := bondAction (meshSrc n) (meshDst n) L
  have hZ := spinPartition_empty_pos H
  refine ⟨div_nonneg (originalSpinPartition_nonneg (meshSrc n) (meshDst n) hL _) hZ.le,?_⟩
  change spinExpect H (endpointParity a b)≤1
  apply (div_le_one hZ).mpr
  unfold spinPartition
  apply Finset.sum_le_sum
  intro σ _
  have h0 : spinDot σ 0=0 := by simp [spinDot]
  rw [h0,spinChar_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (by unfold spinChar; split <;> norm_num)
    (Real.exp_pos _).le).trans_eq (mul_one _)

/-- Nonnegativity of the literal full zero-field open array covariance. -/
theorem original_open_array_pair_nonneg {n : ℕ} {g : ℝ} (hg : 0≤g)
    {B : Fin (n+1)→Fin (n+1)→ℝ} (hB : ∀ i j,0≤B i j) (a b : Fin (n+1)) :
    0≤spinExpect (bondAction (meshSrc n) (meshDst n) (openMatrixJ g B)) (endpointParity a b) := by
  rw [←openArrayPairInterp_one]
  exact (openArrayPairInterp_range hg zero_le_one hB a b).1

private theorem openArrayPairInterp_slope_le {n : ℕ} {g h s : ℝ} (hg : 0≤g) (hh : 0<h)
    (hs : 0≤s) {B : Fin (n+1)→Fin (n+1)→ℝ} (hB : ∀ i j,0≤B i j) (a b : Fin (n+1)) :
    deriv (fun x=>h*openArrayPairInterp g B x a b) s ≤
      matrixRowProduct (fun i j=>(B i j+B j i)/h)
        (fun i j=>h*openArrayPairInterp g B s i j) (fun i j=>h*openArrayPairInterp g B s i j) a b := by
  let L : MeshEdge n→ℝ := openMatrixJ g (fun _ _=>0)
  let J := openMatrixJ 0 B
  let G := openArrayPairInterp g B s
  have hL (e : MeshEdge n) : 0≤L e := by cases e <;> simp [L,openMatrixJ,hg]
  have hJ (e : MeshEdge n) : 0≤J e := by cases e <;> simp [J,openMatrixJ,hB]
  have hOrd := retarded_deriv_twoPoint_le (meshSrc n) (meshDst n) hL hJ hs a b
  have hDer : HasDerivAt (fun x=>openArrayPairInterp g B x a b)
      (deriv (fun x=>openArrayPairInterp g B x a b) s) s := by
    have h0 := retarded_expect_hasDerivAt (meshSrc n) (meshDst n) L J (endpointParity a b) s
    exact h0.congr_deriv h0.deriv.symm
  rw [(hDer.const_mul h).deriv]
  refine (mul_le_mul_of_nonneg_left hOrd hh.le).trans_eq ?_
  change h*(∑ e : MeshEdge n,J e*(G b (meshDst n e)*G (meshSrc n e) a+
      G a (meshDst n e)*G (meshSrc n e) b))=_
  unfold MeshEdge
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [J,openMatrixJ,meshSrc,meshDst,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,zero_add]
  have hfirst (i j : Fin (n+1)) : B i j*(G b j*G i a)=B i j*(G a i*G j b) := by
    rw [show G b j=G j b from openArrayPairInterp_symm _ _ _ _ _,
      show G i a=G a i from openArrayPairInterp_symm _ _ _ _ _,mul_comm (G j b)]
  have hswap : (∑ i : Fin (n+1),∑ j : Fin (n+1),B i j*(G a j*G i b)) =
      ∑ i : Fin (n+1),∑ j : Fin (n+1),B j i*(G a i*G j b) := Finset.sum_comm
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

/-- Exact initial ordinary open free Markov row, scaled by its physical
mesh h. No arbitrary finite-window spatial truncation adds to the bound. -/
theorem physicalOpenFree_row_cap {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h) {n : ℕ}
    {x : Fin (n+1)→ℝ} (hx : regular h x) (a : Fin (n+1)) :
    (∑ b : Fin (n+1),h*openArrayPairInterp (meshFreeBond (rho Γ h)) (fun _ _=>0) 0 a b)≤Γ⁻¹+h := by
  let F := physicalFree Γ h
  let f : Fin (n+1)→ℤ := fun b=>(b.val:ℤ)-(a.val:ℤ)
  have hfi : Function.Injective f := by intro b c he; apply Fin.ext; dsimp [f] at he; omega
  have hSample (b : Fin (n+1)) :
      openArrayPairInterp (meshFreeBond (rho Γ h)) (fun _ _=>0) 0 a b=rho Γ |x b-x a| := by
    have hA : openArrayPairInterp (meshFreeBond (rho Γ h)) (fun _ _=>0) 0 a b=
        openPhysicalPair Γ h (fun _=>0) x 0 a b := by
      unfold openArrayPairInterp openPhysicalPair
      congr 2
      funext e
      cases e <;> simp [openPhysicalFamily,retardedInterp,openMatrixJ,openMeshJ]
    exact hA.trans (openPhysicalPair_zero prior hΓ hh (fun _=>0) hx a b)
  simp_rw [hSample]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (inv_nonneg.mpr hΓ.le) hh.le)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (f:=fun b : Fin (n+1)=>h*rho Γ |x b-x a|)
    (fun b _=>mul_nonneg hh.le (Real.exp_pos _).le)]
  have hF (b : Fin (n+1)) : ENNReal.ofReal (h*rho Γ |x b-x a|)=F (f b) := by
    unfold F physicalFree symmetricSample freeProfile rho
    rw [←ENNReal.ofReal_mul hh.le,hx a b]
    simp only [f,Int.cast_sub,Int.cast_natCast]
  simp_rw [hF]
  have hsum : (∑ b : Fin (n+1),F (f b))≤mass F := by
    simpa only [Finset.sum_image hfi.injOn,Winding.mass] using
      (ENNReal.sum_le_tsum (Finset.univ.image f) (f:=F))
  exact hsum.trans (physicalFree_mass hΓ hh)

/-- Exact actual original finite-volume integrated correlation bound
for a retarded cell matrix with a checked row mass budget. -/
theorem original_open_array_integrated_row_cap {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h χ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h) (hχ : 0≤χ)
    (hMargin : χ<(Γ⁻¹+h)⁻¹) {n : ℕ} {x : Fin (n+1)→ℝ} (hx : regular h x)
    (B : Fin (n+1)→Fin (n+1)→ℝ) (hB : ∀ i j,0≤B i j)
    (hRow : ∀ i,(∑ j : Fin (n+1),(B i j+B j i)/h)≤χ) (a : Fin (n+1)) :
    (∑ b : Fin (n+1),h*spinExpect
        (bondAction (meshSrc n) (meshDst n) (openMatrixJ (meshFreeBond (rho Γ h)) B))
        (endpointParity a b))≤((Γ⁻¹+h)⁻¹-χ)⁻¹ := by
  let g := meshFreeBond (rho Γ h)
  let G (x : ℝ) (i j : Fin (n+1)) := h*openArrayPairInterp g B x i j
  let G' (x : ℝ) (i j : Fin (n+1)) := deriv (fun s=>G s i j) x
  let J (i j : Fin (n+1)) := (B i j+B j i)/h
  have hg : 0≤g := meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
  have hJ (i j : Fin (n+1)) : 0≤J i j := div_nonneg (add_nonneg (hB i j) (hB j i)) hh.le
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
    (fun s hs i j=>openArrayPairInterp_slope_le hg hh hs.1 hB i j) hInit
    1 ⟨zero_le_one,le_rfl⟩ a
  simpa only [G,g,mul_one,openArrayPairInterp_one] using h

end SKCold.Current
end
#print axioms SKCold.Current.physicalOpenFree_row_cap
#print axioms SKCold.Current.original_open_array_integrated_row_cap
#print axioms SKCold.Current.original_open_array_pair_nonneg
