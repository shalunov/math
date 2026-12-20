module
public import SKColdActualCoverUpperOnly
public import SKColdCroppedSupportTransport

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

private def wOrdered (h : ℝ) (K : ℝ→ℝ) (i j : ℤ) : ℝ :=
  h^2/2*K (h*((i-j:ℤ):ℝ))

private theorem centered_crop_eq_offset {n : ℕ} (a : Fin (n+1))
    (h T : ℝ) (K : ℝ→ℝ) (S : ℤ→Prop)
    (hS : ∀ i, S (centeredOffset a i)↔|centeredOpenSite h a i|≤T) :
    croppedOrderedArray h K a T=onOffsetArray a S (wOrdered h K) := by
  funext i j
  have hh : h*((centeredOffset a i-centeredOffset a j:ℤ):ℝ) =
      h*(i.val:ℝ)-h*(j.val:ℝ) := by
    unfold centeredOffset
    push_cast
    ring
  simp only [croppedOrderedArray,onOffsetArray,wOrdered,hh,hS]
  by_cases hi : |centeredOpenSite h a i|≤T <;> by_cases hj : |centeredOpenSite h a j|≤T <;>
    simp [hi,hj,not_lt_of_ge,lt_of_not_ge]

private theorem reference_weight_as_cropped_array (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ→ℝ)
    (y : PathP) :
    freeMeshAction g m T K y=boolArrayAction (croppedOrderedArray (g.step m) K (g.root m) T)
      (sampleP (site g m) y) := by
  rw [freeMeshRaw_eq]
  unfold freeMeshRaw actP boolArrayAction
  simp only [mul_zero,Finset.sum_const_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hx (i : SiteAt g m) : centeredOpenSite (g.step m) (g.root m) i=site g m i := rfl
  have hd : site g m i-site g m j =
      g.step m*(i.val:ℝ)-g.step m*(j.val:ℝ) := by unfold site; ring
  have hS (i : SiteAt g m) : sg (sampleP (site g m) y i)=spin (sampleP (site g m) y) i := rfl
  simp only [croppedOrderedArray,hx,hd,hS,maskP]
  by_cases hi : |site g m i|≤T <;> by_cases hj : |site g m j|≤T
  · simp only [if_pos hi,if_pos hj,not_lt_of_ge hi,not_lt_of_ge hj,or_self,if_false]
    ring
  · simp [hi,hj,not_lt_of_ge,lt_of_not_ge]
  · simp [hi,hj,not_lt_of_ge,lt_of_not_ge]
  · simp [hi,hj,lt_of_not_ge]

/-- A literal finite covering crop embeds in the exact fixed-window
reference with the same root and mark. Both are represented by their
one common original free path prior before positive-bond comparison.
No free-neighbor deletion nor arbitrary boundary comparison is needed. -/
theorem finite_line_crop_le_original_reference {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ℝ→ℝ} (hp : ∀ s,0≤K s)
    (g : Grid) (m : ℕ) (r D : ℕ) [NeZero r] (T : ℝ) (z : ℤ) (j : SiteAt g m)
    (hL : T≤g.step m*(g.root m).val)
    (hR : T≤g.step m*((g.edges m:ℝ)-(g.root m).val))
    (hmark : site g m j=g.step m*(z:ℝ)) :
    finiteCropLine (r:=r) Γ (g.step m) K D z T≤ENNReal.ofReal (freeMeshPairAt g m T Γ K j) := by
  by_cases hz : z∈lineSites r D
  · unfold finiteCropLine
    rw [dif_pos hz]
    let h := g.step m
    have hh : 0<h := g.pos m
    let B := lineRetardedCut h D K
    let a := (lineMeshVertexEquiv r D).symm (lineRoot r D)
    let b := (lineMeshVertexEquiv r D).symm ⟨z,hz⟩
    let p := r*D
    let S (u : ℤ) := |h*(u:ℝ)|≤T ∧ |u|≤(p:ℤ)
    have ha : a.val=p := by
      unfold a
      rw [lineMeshVertexEquiv_symm_val]
      simp only [lineRoot,coverRadius,p,zero_add]
      rw [←Int.natCast_mul,Int.toNat_natCast]
    have hi (i : LineMeshV r D) : |centeredOffset a i|≤(p:ℤ) := by
      unfold centeredOffset
      rw [ha,abs_le]
      have hh' := i.isLt
      change i.val<2*p+1 at hh'
      omega
    have hSA (u : ℤ) (hu : S u) :
        -(a.val:ℤ)≤u ∧ u≤(LineMeshN r D:ℤ)-a.val := by
      have hh' := abs_le.mp hu.2
      rw [ha]
      change -(p:ℤ)≤u ∧ u≤(2*p:ℕ)-p
      omega
    have hSB (u : ℤ) (hu : S u) :
        -((g.root m).val:ℤ)≤u ∧ u≤(g.edges m:ℤ)-(g.root m).val := by
      have h₀ : h*(-((g.root m).val:ℝ)) ≤ h*(u:ℝ) := by
        rw [mul_neg]
        have hh := (abs_le.mp hu.1).1
        linarith only [hL,hh]
      have h₁ : h*(u:ℝ)≤h*((g.edges m:ℝ)-(g.root m).val) := (abs_le.mp hu.1).2.trans hR
      exact ⟨by exact_mod_cast (mul_le_mul_iff_right₀ hh).mp h₀,
        by exact_mod_cast (mul_le_mul_iff_right₀ hh).mp h₁⟩
    have haCrop : croppedOrderedArray h B a T=onOffsetArray a S (wOrdered h B) :=
      centered_crop_eq_offset a h T B S fun i=>by simp [S,hi i,centeredOpenSite_offset]
    have hd : centeredOffset a b=z := by
      unfold centeredOffset a b
      rw [lineMesh_vertex_delta]
      change z-0=z
      simp
    have hEq (y : PathP) :
        boolArrayAction (croppedOrderedArray h B a T) (sampleP (centeredOpenSite h a) y) =
          boolArrayAction (onOffsetArray (g.root m) S (wOrdered h B)) (sampleP (site g m) y) := by
      rw [haCrop]
      exact offset_supported_crop_transport a (g.root m) S (wOrdered h B) hSA hSB h y
    have hObs : centeredOpenSite h a b=site g m j := by
      rw [centeredOpenSite_offset,hd,hmark]
    let JS := onOffsetArray (g.root m) S (wOrdered h B)
    let JR := croppedOrderedArray h K (g.root m) T
    have hLA : openExteriorPair Γ h B a b T =
        spinExpect (bondAction (meshSrc (g.edges m)) (meshDst (g.edges m))
          (openMatrixJ (meshFreeBond (rho Γ h)) JS)) (endpointParity (g.root m) j) := by
      rw [open_exterior_crop_via_original_prior prior hΓ hh,hObs]
      simp_rw [hEq]
      have h0 : site g m (g.root m)=0 := siteRoot g m
      rw [← h0]
      exact original_open_array_samples prior hΓ hh (sites g m) JS (g.root m) j
    have hRA : freeMeshPairAt g m T Γ K j =
        spinExpect (bondAction (meshSrc (g.edges m)) (meshDst (g.edges m))
          (openMatrixJ (meshFreeBond (rho Γ h)) JR)) (endpointParity (g.root m) j) := by
      rw [←freeMeshPairAt_exact prior]
      change ratioP μ (fun y=>Real.exp (freeMeshAction g m T K y)) _ = _
      simp_rw [reference_weight_as_cropped_array]
      rw [←siteRoot g m]
      exact original_open_array_samples prior hΓ hh (sites g m) JR (g.root m) j
    rw [hLA,hRA]
    have hB (s : ℝ) : 0≤B s ∧ B s≤K s := by
      unfold B lineRetardedCut
      split <;> simp [hp]
    have hM : JR=onOffsetArray (g.root m) (fun u=>|h*(u:ℝ)|≤T) (wOrdered h K) :=
      centered_crop_eq_offset _ _ _ _ _ (fun i=>by rw [centeredOpenSite_offset])
    have hJS (e : MeshEdge (g.edges m)) :
        0≤openMatrixJ (meshFreeBond (rho Γ h)) JS e := by
      cases e with
      | inl i => exact meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
      | inr ij =>
        simp only [openMatrixJ,Sum.elim_inr,JS,onOffsetArray]
        split
        · exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hB _).1
        · exact le_rfl
    have hLe (e : MeshEdge (g.edges m)) :
        openMatrixJ (meshFreeBond (rho Γ h)) JS e≤openMatrixJ (meshFreeBond (rho Γ h)) JR e := by
      rw [hM]
      cases e with
      | inl i => exact le_rfl
      | inr ij =>
        simp only [openMatrixJ,Sum.elim_inr,JS,onOffsetArray]
        split
        · next h' =>
          rw [if_pos ⟨h'.1.1,h'.2.1⟩]
          exact mul_le_mul_of_nonneg_left (hB _).2 (div_nonneg (sq_nonneg _) (by norm_num))
        · split
          · exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hp _)
          · exact le_rfl
    exact ENNReal.ofReal_le_ofReal (originalSpin_expect_boundary_delete _ _ hJS hLe _)
  · simp [finiteCropLine,hz]

end SKCold
end

#print axioms SKCold.finite_line_crop_le_original_reference
