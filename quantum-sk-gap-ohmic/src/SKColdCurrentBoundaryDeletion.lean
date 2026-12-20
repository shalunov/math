module
public import SKColdCurrentJointProduct

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

theorem originalSpinPartition_nonneg (src dst : E → V) {J : E → ℝ}
    (hJ : ∀ e, 0≤J e) (A : V → Parity) :
    0≤spinPartition (bondAction src dst J) A := by
  apply ge_of_tendsto (physicalCurrentCap_limit src dst J A)
  exact Eventually.of_forall fun M => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun m _ => singleWeight_nonneg src dst hJ A (fun e => m e))

/-- GKS for the exact finite original zero-field Ising spin partition,
proved from the positive-copy current expansion and full unrestricted sum. -/
theorem originalSpin_GKS_pair (src dst : E → V) {J : E → ℝ} (hJ : ∀ e, 0≤J e)
    (A : V → Parity) (a b : V) :
    spinPartition (bondAction src dst J) A *
      spinPartition (bondAction src dst J) (endpointParity a b) ≤
    spinPartition (bondAction src dst J) (A+endpointParity a b) *
      spinPartition (bondAction src dst J) 0 := by
  let B := endpointParity a b
  let C : ℝ := Fintype.card (V → Parity)
  have hc : 0<C := by unfold C; positivity
  have hnn := originalSpinPartition_nonneg src dst hJ
  have h := jointSectorWeight_pair_le (ENNReal.ofReal ∘ J) src dst A a b
  rw [jointSectorWeight_eq_product src dst hJ A B,
    jointSectorWeight_eq_product src dst hJ (A+B) 0] at h
  simp only [singleSector_eq_spinPartition src dst hJ] at h
  change ENNReal.ofReal (spinPartition (bondAction src dst J) A/C) *
    ENNReal.ofReal (spinPartition (bondAction src dst J) B/C) ≤
    ENNReal.ofReal (spinPartition (bondAction src dst J) (A+B)/C) *
    ENNReal.ofReal (spinPartition (bondAction src dst J) 0/C) at h
  rw [←ENNReal.ofReal_mul (div_nonneg (hnn A) hc.le),
    ←ENNReal.ofReal_mul (div_nonneg (hnn (A+B)) hc.le)] at h
  have hh := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (div_nonneg (hnn (A+B)) hc.le) (div_nonneg (hnn 0) hc.le))).mp h
  exact (div_le_div_iff_of_pos_right (mul_pos hc hc)).mp
    (by simpa only [div_mul_div_comm] using hh)

def addBond (J : E → ℝ) (e : E) (d : ℝ) : E → ℝ :=
  fun f => J f+(if f=e then d else 0)

theorem bondAction_addBond (src dst : E → V) (J : E → ℝ) (e : E) (d : ℝ) :
    bondAction src dst (addBond J e d) =
      tiltBond (bondAction src dst J) (endpointParity (src e) (dst e)) d := by
  funext σ
  simp only [bondAction,addBond,tiltBond,add_mul,Finset.sum_add_distrib,endpointParity,
    spinDot_add_right,spinDot_site]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ h
    simp [h]
  · simp

theorem originalSpin_expect_addBond (src dst : E → V) {J : E → ℝ}
    (hJ : ∀ e, 0≤J e) (A : V → Parity) (e : E) {d : ℝ} (hd : 0≤d) :
    spinExpect (bondAction src dst J) A ≤ spinExpect (bondAction src dst (addBond J e d)) A := by
  rw [bondAction_addBond]
  exact spinExpect_le_insert_bond _ _ _ hd (originalSpin_GKS_pair src dst hJ A (src e) (dst e))

def stagedBonds (J K : E → ℝ) (s : Finset E) : E → ℝ :=
  fun e => if e∈s then K e else J e

/-- Actual finite-volume boundary deletion: suppress any chosen physical
ferromagnetic edge weights, including couplings crossing a free window.
No GKS premise, hidden mesh assumption, or new axiom remains. -/
theorem originalSpin_expect_boundary_delete (src dst : E → V) {J K : E → ℝ}
    (hJ : ∀ e, 0≤J e) (hJK : ∀ e, J e≤K e) (A : V → Parity) :
    spinExpect (bondAction src dst J) A ≤ spinExpect (bondAction src dst K) A := by
  have aux (s : Finset E) :
      spinExpect (bondAction src dst J) A ≤ spinExpect (bondAction src dst (stagedBonds J K s)) A := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : stagedBonds J K ∅=J := by funext e; simp [stagedBonds]
      rw [h0]
    | @insert e s he ih =>
      apply ih.trans
      have hj' (f : E) : 0≤stagedBonds J K s f := by
        unfold stagedBonds
        split
        · exact (hJ _).trans (hJK _)
        · exact hJ _
      have h := originalSpin_expect_addBond src dst hj' A e (d := K e-J e)
        (sub_nonneg.mpr (hJK e))
      have hf : stagedBonds J K (insert e s) =
          addBond (stagedBonds J K s) e (K e-J e) := by
        funext f
        by_cases hfe : f=e
        · subst f
          simp [stagedBonds,addBond,he]
        · simp [stagedBonds,addBond,hfe]
      exact hf.symm ▸ h
  have hU : stagedBonds J K Finset.univ=K := by funext e; simp [stagedBonds]
  simpa only [hU] using aux (Finset.univ : Finset E)

end SKCold.Current
end

#print axioms SKCold.Current.originalSpin_GKS_pair
#print axioms SKCold.Current.originalSpin_expect_boundary_delete
