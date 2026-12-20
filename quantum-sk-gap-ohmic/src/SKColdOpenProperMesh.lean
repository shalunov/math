module
public import SKColdRootRightPins
public import SKColdOpenCropMarkovLaw
public import SKColdPhysicalPinModulus

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical BigOperators
namespace SKCold

private def wholeFlip (n : ℕ) : Spins n ≃ Spins n where
  toFun a := fun i=> !(a i)
  invFun a := fun i=> !(a i)
  left_inv a := funext fun i=>by simp
  right_inv a := funext fun i=>by simp

private theorem spin_wholeFlip {n : ℕ} (a : Spins n) (i : Fin (n+1)) :
    spin (wholeFlip n a) i = -spin a i := by
  change spin (fun j=> !(a j)) i=_
  unfold spin
  cases e : a i <;> norm_num [e]

private theorem original_zero_bias_weight_flip {n : ℕ} (Γ h : ℝ) (K : ℝ→ℝ)
    (x : Fin (n+1)→ℝ) (a : Spins n) :
    Transfer.weight Γ h 0 K x (wholeFlip n a) = Transfer.weight Γ h 0 K x a := by
  unfold Transfer.weight
  simp only [mul_zero,zero_mul,zero_add,spin_wholeFlip]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    ring
  · congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The exact same unbiased finite Gibbs spin has vanishing mean by a
permutation of the original complete spin configurations. -/
theorem original_mesh_gibbs_mean_zero {n : ℕ} (Γ h : ℝ) (K : ℝ→ℝ)
    (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    ∑ a, gibbs Γ h 0 K x a*spin a i=0 := by
  let F : Spins n → ℝ := fun a=>gibbs Γ h 0 K x a*spin a i
  have h (a : Spins n) : F a = -F (wholeFlip n a) := by
    dsimp only [F]
    rw [spin_wholeFlip]
    unfold gibbs
    rw [original_zero_bias_weight_flip,mul_neg,neg_neg]
  have hh := Fintype.sum_equiv (wholeFlip n) F (fun b=> -F b) h
  rw [Finset.sum_neg_distrib] at hh
  change (∑ a,F a)=0
  linarith only [hh]

/-- The marked-diagram finite density is exactly the normalized current
pair at zero bias. There is no finite-window pin, centering or mesh factor
left over in this identity. -/
theorem original_open_density_as_physical_mesh (g : Grid) (m : ℕ)
    (Γ : ℝ) (K : ℝ→ℝ) (i j : SiteAt g m) :
    densityX (finiteSpin g Γ 0 K) m i j =
      originalMeshPair Γ (g.step m) K (fun q=>g.step m*(q.val:ℝ)) i j := by
  let h := g.step m
  let x := site g m
  let z : SiteAt g m → ℝ := fun q => h*(q.val:ℝ)
  have hE : Transfer.weight Γ h 0 K x = Transfer.weight Γ h 0 K z := by
    funext a
    have hxy (q r : SiteAt g m) : x q-x r=z q-z r := by
      unfold x z h site
      ring
    simp only [Transfer.weight,hxy]
  have hG : gibbs Γ h 0 K x = gibbs Γ h 0 K z := by funext a; simp only [gibbs,hE]
  have hc (a : Spins (g.edges m)) (k : SiteAt g m) :
      centered (gibbs Γ h 0 K x) a k = spin a k := by
    rw [centered,original_mesh_gibbs_mean_zero,sub_zero]
  change spinMatrix Γ h 0 K x i j / h = originalMeshPair Γ h K z i j
  rw [div_eq_iff (g.pos m).ne',mul_comm]
  simp only [spinMatrix,gram,Matrix.of_apply,originalMeshPair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_ 
  rw [hc,hc,hG]
  ring

private theorem freeMeshAction_at_croppedOrdered (g : Grid) (m : ℕ) (T : ℝ)
    (K : ℝ→ℝ) (y : PathP) :
    freeMeshAction g m T K y=
      boolArrayAction (croppedOrderedArray (g.step m) K (g.root m) T)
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

/-- Removing only the exterior retarded labels is the exact sampled
free-window reference. In particular the two untouched free exterior
tails do not impose endpoint conditions on the interior. -/
theorem original_openExterior_eq_freeMeshPairAt {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (g : Grid) (m : ℕ)
    (T : ℝ) (K : ℝ→ℝ) (j : SiteAt g m) :
    openExteriorPair Γ (g.step m) K (g.root m) j T = freeMeshPairAt g m T Γ K j := by
  rw [open_exterior_crop_via_original_prior prior hΓ (g.pos m),←freeMeshPairAt_exact prior]
  change ratioP μ _ (fun y=>signP y 0*signP y (site g m j)) =
    ratioP μ (freeMeshWeight g m T K) (fun y=>signP y 0*signP y (site g m j))
  exact congrArg (fun W => ratioP μ W (fun y=>signP y 0*signP y (site g m j)))
    (funext fun y=>congrArg Real.exp (freeMeshAction_at_croppedOrdered g m T K y).symm)

/-- Exact GKS lower comparison in the original open interval. -/
theorem cropped_open_le_full_open {Γ h : ℝ} (hΓ : 0<Γ) (hh : 0<h)
    {K : ℝ→ℝ} (hN : ∀ u,0≤K u) {n : ℕ} (a b : Fin (n+1)) (T : ℝ) :
    openExteriorPair Γ h K a b T ≤ originalMeshPair Γ h K (fun i=>h*(i.val:ℝ)) a b := by
  rw [originalMeshPair_eq hΓ hh]
  unfold openExteriorPair
  have hN' (e : MeshEdge n) := openMeshJ_nonneg hΓ hh hN (fun i=>h*(i.val:ℝ)) e
  apply originalSpin_expect_boundary_delete _ _ _ _ _
  · intro e
    cases e with
    | inl i => exact hN' (.inl i)
    | inr ij =>
      rcases ij with ⟨i,j⟩
      simp only [openExteriorDelete]
      split_ifs
      · exact le_rfl
      · exact hN' (.inr (i,j))
  · intro e
    cases e with
    | inl _ => exact le_rfl
    | inr ij =>
      rcases ij with ⟨i,j⟩
      simp only [openExteriorDelete]
      split_ifs
      · exact hN' (.inr (i,j))
      · exact le_rfl

end SKCold
end

#print axioms SKCold.original_mesh_gibbs_mean_zero
#print axioms SKCold.original_open_density_as_physical_mesh
#print axioms SKCold.original_openExterior_eq_freeMeshPairAt
#print axioms SKCold.cropped_open_le_full_open
