module
public import SKColdActualCyclicPeriodRow
public import SKColdLineMeshNormalization
public import SKColdArrayGibbsSamples

@[expose] public section
noncomputable section
open Finset MeasureTheory Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open Winding

def finResidue (n : ℕ) : Fin (n+1) ≃ ZMod (n+1) :=
  (ZMod.finEquiv (n+1)).toEquiv

theorem finResidue_apply (n : ℕ) (i : Fin (n+1)) :
    finResidue n i=(i.val:ZMod (n+1)) := by
  have h : (finResidue n i).val=i.val := rfl
  simpa only [h] using (ZMod.natCast_zmod_val (finResidue n i)).symm

theorem cyclicNext_residue (n : ℕ) (i : Fin (n+1)) :
    finResidue n (cyclicNext (Nat.succ_pos n) i)=finResidue n i+1 := by
  simp only [finResidue_apply,cyclicNext]
  split
  · simp
  · next h =>
    simp only [Nat.cast_zero]
    symm
    calc
      _ = ((i.val+1:ℕ):ZMod (n+1)) := by push_cast; rfl
      _ = 0 := by rw [show i.val+1=n+1 by have hi:=i.isLt; omega,ZMod.natCast_self]

private def ringOrderAction {r : ℕ} [NeZero r] (A : ZMod r→ZMod r→ℝ) (σ : ZMod r→Parity) : ℝ :=
  ∑ i : ZMod r,∑ j : ZMod r,A i j*(spinChar (σ i)*spinChar (σ j))

private theorem ringOrderAction_add {r : ℕ} [NeZero r] (A B : ZMod r→ZMod r→ℝ)
    (σ : ZMod r→Parity) :
    ringOrderAction (fun i j=>A i j+B i j) σ=ringOrderAction A σ+ringOrderAction B σ := by
  simp only [ringOrderAction,add_mul,Finset.sum_add_distrib]

private theorem ringOrderAction_sub {r : ℕ} [NeZero r] (A B : ZMod r→ZMod r→ℝ)
    (σ : ZMod r→Parity) :
    ringOrderAction (fun i j=>A i j-B i j) σ=ringOrderAction A σ-ringOrderAction B σ := by
  simp only [ringOrderAction,sub_mul,Finset.sum_sub_distrib]

private theorem true_free_period_action {r : ℕ} [NeZero r] (Γ h : ℝ) (σ : ZMod r→Parity) :
    ringOrderAction (actualFreeCyclicRow Γ h) σ=
      2*∑ i : ZMod r,meshFreeBond (Marked.rho Γ h)*spinChar (σ i+σ (i+1)) := by
  let J := meshFreeBond (Marked.rho Γ h)
  have hit (a b : ZMod r) :
      (∑ j : ZMod r,(if j=b then J else 0)*(spinChar (σ a)*spinChar (σ j))) =
        J*spinChar (σ a+σ b) := by
    rw [Finset.sum_eq_single b]
    · simp only [if_true,spinChar_add]
    · intro c _ h
      simp [h]
    · simp
  have E : (∑ i : ZMod r,J*spinChar (σ i+σ (i-1))) =
      ∑ i : ZMod r,J*spinChar (σ i+σ (i+1)) := by
    calc
      _ = ∑ i : ZMod r,J*spinChar (σ (i+1)+σ ((i+1)-1)) :=
        (Equiv.sum_comp (Equiv.addRight (1:ZMod r)) (fun i=>J*spinChar (σ i+σ (i-1)))).symm
      _ = _ := by simp only [add_sub_cancel_right,add_comm]
  unfold ringOrderAction actualFreeCyclicRow
  change (∑ a : ZMod r,∑ b : ZMod r,((if b=a+1 then J else 0)+(if b=a-1 then J else 0))*
    (spinChar (σ a)*spinChar (σ b)))=2*∑ i : ZMod r,J*spinChar (σ i+σ (i+1))
  simp only [add_mul,Finset.sum_add_distrib,hit,E,two_mul]

def physicalCyclicArray (n : ℕ) (β h : ℝ) (K : ℝ→ℝ) (i j : Fin (n+1)) : ℝ :=
  (h^2/2)*periodizedBath β K (h*((j.val:ℝ)-i.val))

private theorem cyclicRow_action_split (n : ℕ) {Γ h β : ℝ} (hh : 0<h) (hb : β=h*(n+1))
    {K : ℝ→ℝ} (hi : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Set.Ici (0:ℝ)))
    (σ : ZMod (n+1)→Parity) :
    summablePeriodAction physicalDisp (physicalDispJ Γ h K) σ =
      bondAction cyclicSrc (cyclicDst (Nat.succ_pos n))
        (fullRingMatrixJ (meshFreeBond (Marked.rho Γ h)) (physicalCyclicArray n β h K))
        (spinRelabel (finResidue n).symm σ) - ((n+1:ℕ):ℝ)*(h^2*K 0)/2 := by
  let e := finResidue n
  let W (a b : ZMod (n+1)) :=
    h^2*periodizedBath β K (h*(((e.symm b).val:ℝ)-(e.symm a).val))
  let D (a b : ZMod (n+1)) := if b=a then h^2*K 0 else 0
  have hw (a b : ZMod (n+1)) :
      summablePeriodRow physicalDisp (physicalDispJ Γ h K) a b =
        actualFreeCyclicRow Γ h a b+W a b-D a b := by
    let c : ℤ := ((e.symm b).val:ℤ)-(e.symm a).val
    have hC : project (n+1) c=b-a := by
      unfold project
      have he' (a : ZMod (n+1)) : ((e.symm a).val:ZMod (n+1))=a :=
        (finResidue_apply n (e.symm a)).symm.trans (e.apply_symm_apply a)
      simp only [c,Int.cast_sub,Int.cast_natCast,he']
    have hb' : β=h*((n+1:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using hb
    have hc' : (c:ℝ)=((e.symm b).val:ℝ)-(e.symm a).val := by simp [c]
    rw [literal_cyclic_period_row (Nat.succ_pos n) hh hb' hi he hp hm a b c hC, hc']
    by_cases hab : b=a
    · simp only [W,D,hab,if_true]
      ring
    · simp [W,D,hab]
  have ha (M : ZMod (n+1)→ZMod (n+1)→ℝ) :
      (∑ i : ZMod (n+1),∑ j : ZMod (n+1),spinChar (σ i)*M i j*spinChar (σ j)) =
        ringOrderAction M σ := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hD : ringOrderAction D σ=((n+1:ℕ):ℝ)*(h^2*K 0) := by
    have h (i : ZMod (n+1)) :
        (∑ j : ZMod (n+1),D i j*(spinChar (σ i)*spinChar (σ j)))=h^2*K 0 := by
      rw [Finset.sum_eq_single i]
      · simp [D,←spinChar_add,addSelf]
      · intro j _ hj
        simp [D,hj]
      · simp
    simp only [ringOrderAction,h,Finset.sum_const,Finset.card_univ,
      ZMod.card,nsmul_eq_mul]
  have hFree :
      (∑ i : Fin (n+1),meshFreeBond (Marked.rho Γ h)*
        spinChar (σ (e i)+σ (e (cyclicNext (Nat.succ_pos n) i)))) =
      ∑ i : ZMod (n+1),meshFreeBond (Marked.rho Γ h)*spinChar (σ i+σ (i+1)) := by
    apply Fintype.sum_equiv e
    intro i
    rw [show e (cyclicNext (Nat.succ_pos n) i)=e i+1 from cyclicNext_residue n i]
  have hRet :
      (∑ i : Fin (n+1),∑ j : Fin (n+1),physicalCyclicArray n β h K i j*
        (spinChar (σ (e i))*spinChar (σ (e j)))) =
      ringOrderAction W σ/2 := by
    unfold ringOrderAction
    simp only [Finset.sum_div]
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp only [physicalCyclicArray,W,e.symm_apply_apply]
    ring
  unfold summablePeriodAction
  rw [ha]
  have hwFun : summablePeriodRow physicalDisp (physicalDispJ Γ h K) =
      (fun a b=>actualFreeCyclicRow Γ h a b+W a b-D a b) := funext (fun i=>funext (hw i))
  rw [hwFun]
  rw [ringOrderAction_sub,ringOrderAction_add,hD,true_free_period_action]
  unfold bondAction
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [cyclicSrc,cyclicDst,fullRingMatrixJ,Sum.elim_inl,Sum.elim_inr,id_eq,
    spinRelabel,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_symm]
  change _ =
    ((∑ i : Fin (n+1),meshFreeBond (Marked.rho Γ h)*
       spinChar (σ (e i)+σ (e (cyclicNext (Nat.succ_pos n) i))))+
      ∑ i : Fin (n+1),∑ j : Fin (n+1),physicalCyclicArray n β h K i j*
        spinChar (σ (e i)+σ (e j))) - ((n+1:ℕ):ℝ)*(h^2*K 0)/2
  rw [hFree]
  simp_rw [spinChar_add]
  rw [hRet]
  ring

/-- Exact normalized finite cyclic match between the literal winding-cover
current partition and the original conditioned telegraph prior. The only
discarded term is the state-independent z=0 diagonal. -/
theorem original_cyclic_winding_samples (n : ℕ)
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β h : ℝ} (prior : RateP Γ μ)
    (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h) (hb : β=h*(n+1))
    {K : ℝ→ℝ} (hi : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Set.Ici (0:ℝ)))
    {x : Fin (n+2)→ℝ} (hx : regular h x)
    (hL : x 0= -β/2) (hR : x (Fin.last (n+1))=β/2)
    (a b : ZMod (n+1)) :
    spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ h K)) (endpointParity a b) =
      ratioP (physicalLoopPrior μ β)
        (fun y=>Real.exp (boolArrayAction (physicalCyclicArray n β h K) (fun i=>sampleP x y i.castSucc)))
        (fun y=>boolPair ((finResidue n).symm a) ((finResidue n).symm b) (fun i=>sampleP x y i.castSucc)) := by
  rw [original_closed_array_samples prior hΓ hβ hh hx hL hR]
  exact spinExpect_pair_transport (finResidue n).symm _ _ (-(((n+1:ℕ):ℝ)*(h^2*K 0)/2))
    (fun σ=> by rw [cyclicRow_action_split n hh hb hi he hp hm,sub_eq_add_neg]) a b

end SKCold.Current
end

#print axioms SKCold.Current.finResidue_apply
#print axioms SKCold.Current.cyclicNext_residue
#print axioms SKCold.Current.original_cyclic_winding_samples
