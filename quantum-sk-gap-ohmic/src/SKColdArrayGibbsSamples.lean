module
public import SKColdSameVertexCrop
public import SKColdActualCircleSamples
public import SKColdCurrentOpenMesh

@[expose] public section
noncomputable section
open MeasureTheory Passive Transfer Marked Set Finset
open scoped Classical BigOperators
namespace SKCold.Current

def boolArrayAction {r : ℕ} (J : Fin r → Fin r → ℝ) (p : Fin r → Bool) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r,J i j*(sg (p i)*sg (p j))

def boolPair {r : ℕ} (a b : Fin r) (p : Fin r → Bool) : ℝ := sg (p a)*sg (p b)

theorem original_array_weight_test_eq {n : ℕ} (H : (Fin (n+1) → Parity) → ℝ)
    {c : ℝ} (hc : c≠0) (W : (Fin (n+1) → Bool) → ℝ)
    (hW : ∀ p,W p=c*Real.exp (H (meshEncode n p))) (a b : Fin (n+1)) :
    (∑ p,W p*boolPair a b p)/(∑ p,W p) = spinExpect H (endpointParity a b) := by
  let N0 : ℝ := ∑ p : Spins n,W p*boolPair a b p
  let D0 : ℝ := ∑ p : Spins n,W p
  change N0/D0=_
  let : DecidableEq (Fin (n+1)) := Classical.decEq _
  have h0 (σ : Fin (n+1) → Parity) : spinDot σ 0=0 := by simp [spinDot]
  have hDen : (∑ p,W p)=c*spinPartition H 0 := by
    simp only [hW,spinPartition,h0,spinChar_zero,mul_one,Finset.mul_sum]
    exact Fintype.sum_equiv (meshEncode n)
      (fun p : Spins n => c*Real.exp (H (meshEncode n p))) (fun i => c*Real.exp (H i)) (fun _ => rfl)
  have hNum : (∑ p,W p*boolPair a b p)=c*spinPartition H (endpointParity a b) := by
    simp only [hW,spinPartition,endpointParity,spinDot_add_right,spinDot_site,spinChar_add,
      Finset.mul_sum,boolPair]
    apply Fintype.sum_equiv (meshEncode n)
    intro p
    change _ = c*(Real.exp (H (meshEncode n p)) *
      (spinChar (boolParity (p a))*spinChar (boolParity (p b))))
    rw [←sg_eq_spinChar,←sg_eq_spinChar,mul_assoc]
  have hN0 : N0 = ∑ p : Spins n,W p*boolPair a b p := by
    unfold N0
    exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  have hD0 : D0 = ∑ p : Spins n,W p := by
    unfold D0
    exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  rw [hN0,hD0,hNum,hDen,mul_div_mul_left _ _ hc]
  rfl

private theorem openMatrix_action_eq {n : ℕ} (Γ h : ℝ) (x : Fin (n+1) → ℝ)
    (J : Fin (n+1) → Fin (n+1) → ℝ) (p : Fin (n+1) → Bool) :
    bondAction (meshSrc n) (meshDst n) (openMatrixJ (meshFreeBond (rho Γ h)) J) (meshEncode n p)=
      bondAction (meshSrc n) (meshDst n) (openMeshJ Γ h (fun _ => 0) x) (meshEncode n p)+
        boolArrayAction J p := by
  unfold bondAction MeshEdge openMatrixJ openMeshJ boolArrayAction
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [meshSrc,meshDst,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [spinChar_add,show meshEncode n p i=boolParity (p i) from rfl,
    show meshEncode n p j=boolParity (p j) from rfl,←sg_eq_spinChar,←sg_eq_spinChar]

/-- Actual open Markov sample normalized Gibbs weight for an arbitrary
ordered retarded coefficient matrix (already half-normalized). -/
theorem original_open_array_samples {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h)
    {n : ℕ} {x : Fin (n+1) → ℝ} (hx : regular h x)
    (J : Fin (n+1) → Fin (n+1) → ℝ) (a b : Fin (n+1)) :
    ratioP μ (fun y => Real.exp (boolArrayAction J (sampleP x y)))
      (fun y => boolPair a b (sampleP x y)) =
      spinExpect (bondAction (meshSrc n) (meshDst n) (openMatrixJ (meshFreeBond (rho Γ h)) J))
        (endpointParity a b) := by
  let W := fun p : Spins n => freeP (rho Γ h) p*Real.exp (boolArrayAction J p)
  let c := (meshScale (rho Γ h))^n
  have hc : c≠0 := pow_ne_zero _ (meshScale_pos (rho_range hΓ hh).2).ne'
  have hW (p : Spins n) :
      W p=c*Real.exp (bondAction (meshSrc n) (meshDst n) (openMatrixJ (meshFreeBond (rho Γ h)) J)
        (meshEncode n p)) := by
    have hf := meshWeight_exact hΓ hh (fun _ => 0) x p
    rw [openForm] at hf
    simp only [actP,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,Real.exp_zero,mul_one] at hf
    rw [openMatrix_action_eq Γ h x J p,Real.exp_add]
    simp only [W,c]
    rw [hf,mul_assoc]
  unfold ratioP
  rw [priorTest prior hh hx (fun p => Real.exp (boolArrayAction J p)*boolPair a b p),
    priorTest prior hh hx (fun p => Real.exp (boolArrayAction J p)),
    mul_div_mul_left _ _ (by norm_num : (1:ℝ)/2≠0)]
  simp only [←mul_assoc]
  exact original_array_weight_test_eq _ hc W hW a b

private theorem ringMatrix_action_eq {n : ℕ} (Γ h : ℝ) (x : Fin (n+1) → ℝ)
    (J : Fin (n+1) → Fin (n+1) → ℝ) (p : Fin (n+1) → Bool) (hn : 0<n+1) :
    bondAction cyclicSrc (cyclicDst hn) (fullRingMatrixJ (meshFreeBond (rho Γ h)) J) (meshEncode n p)=
      bondAction cyclicSrc (cyclicDst hn) (cyclicJ Γ h (fun _ => 0) x) (meshEncode n p)+
        boolArrayAction J p := by
  unfold bondAction CyclicEdge fullRingMatrixJ cyclicJ boolArrayAction
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [cyclicSrc,cyclicDst,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [spinChar_add,show meshEncode n p i=boolParity (p i) from rfl,
    show meshEncode n p j=boolParity (p j) from rfl,←sg_eq_spinChar,←sg_eq_spinChar]

private theorem reduce_closed_sum {n : ℕ} (hn : 0<n) {Γ h : ℝ}
    (J f : Spins n → ℝ) :
    (∑ p : Spins n, closedMeshGibbsWeight Γ h J p*f p) =
      ∑ a : Fin n → Bool, closedMeshGibbsWeight Γ h J (closeSpinsEquiv hn a).val *
        f (closeSpinsEquiv hn a).val := by
  let V := fun p : Spins n => p 0=p (Fin.last n)
  let W := fun p : Spins n => closedMeshGibbsWeight Γ h J p*f p
  have hZ : (∑ p : {p : Spins n // ¬V p}, W p.val)=0 := by
    apply Finset.sum_eq_zero
    intro p _
    unfold W closedMeshGibbsWeight closingMask
    rw [if_neg p.property,zero_mul,mul_zero,zero_mul]
  change (∑ p,W p)=_
  rw [←Fintype.sum_subtype_add_sum_subtype V W,hZ,add_zero]
  let _ : Fintype (closedSpins n) := inferInstanceAs (Fintype {p : Spins n // V p})
  exact Fintype.sum_equiv (closeSpinsEquiv hn).symm
    (fun p : closedSpins n => W p.val) (fun a => W (closeSpinsEquiv hn a).val)
    (fun a => by simp)

/-- Exact conditioned circle sample normalizer for arbitrary ordered cell
coefficients, on the distinct r host vertices. The zero closing mask sector
is discarded before replacing the duplicate terminal spin by the first. -/
theorem original_closed_array_samples {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {n : ℕ} {x : Fin (n+2) → ℝ} (hx : regular h x)
    (hLeft : x 0= -β/2) (hRight : x (Fin.last (n+1))=β/2)
    (J : Fin (n+1) → Fin (n+1) → ℝ) (a b : Fin (n+1)) :
    ratioP (physicalLoopPrior μ β)
      (fun y => Real.exp (boolArrayAction J (fun i => sampleP x y i.castSucc)))
      (fun y => boolPair a b (fun i => sampleP x y i.castSucc)) =
      spinExpect (bondAction cyclicSrc (cyclicDst (by omega : 0<n+1))
        (fullRingMatrixJ (meshFreeBond (rho Γ h)) J)) (endpointParity a b) := by
  let hn : 0<n+1 := by omega
  let action := fun p : Spins (n+1) => boolArrayAction J (fun i => p i.castSucc)
  let mark := fun p : Spins (n+1) => boolPair a b (fun i => p i.castSucc)
  let W := fun p : Fin (n+1)→Bool =>
    closedMeshGibbsWeight Γ h action (closeSpinsEquiv hn p).val
  let c := (meshScale (rho Γ h))^(n+1)
  have hc : c≠0 := pow_ne_zero _ (meshScale_pos (rho_range hΓ hh).2).ne'
  have hW (p : Fin (n+1)→Bool) :
      W p=c*Real.exp (bondAction cyclicSrc (cyclicDst hn)
        (fullRingMatrixJ (meshFreeBond (rho Γ h)) J) (meshEncode n p)) := by
    have hb := cyclicWeight_exact hn hΓ hh (fun _ => 0) (fun i => x i.castSucc) p
    have hp (q : Fin (n+1)→Bool) :
        cyclicRetAction h (fun _ => 0) (fun i => x i.castSucc) q=0 := by
      simp [cyclicRetAction]
    simp only [hp,closedMeshGibbsWeight,Real.exp_zero,mul_one] at hb
    unfold W closedMeshGibbsWeight action
    rw [ringMatrix_action_eq Γ h (fun i => x i.castSucc) J p hn,Real.exp_add]
    simp only [c,closed_first]
    rw [←mul_assoc,hb,mul_assoc]
    rfl
  have hhyp := physicalLoopPrior_samples prior hΓ hβ hh hx hLeft hRight action mark
  rw [show ratioP (physicalLoopPrior μ β)
    (fun y => Real.exp (boolArrayAction J (fun i => sampleP x y i.castSucc)))
    (fun y => boolPair a b (fun i => sampleP x y i.castSucc)) = _ from hhyp]
  have hN := reduce_closed_sum (Γ:=Γ) (h:=h) hn action mark
  have hD := reduce_closed_sum (Γ:=Γ) (h:=h) hn action (fun _ => (1:ℝ))
  simp only [mul_one] at hD
  rw [hN,hD]
  simp only [mark,closed_first]
  exact original_array_weight_test_eq _ hc W hW a b

end SKCold.Current
end
#print axioms SKCold.Current.original_open_array_samples
#print axioms SKCold.Current.original_closed_array_samples
