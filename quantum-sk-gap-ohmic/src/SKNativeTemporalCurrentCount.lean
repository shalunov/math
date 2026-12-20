module
public import SKColdCurrentLebowitz

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

/-- The gate is a path in the union of the two original labeled
currents, not a path in the vanilla complete interaction graph. -/
def missedPair (src dst : E→V) (cap : E→ℕ) (c d : V) : Prop :=
  ¬Nonempty (CopyWalk (src ∘ Sigma.fst : Copies cap→V) (dst ∘ Sigma.fst) c d)

omit [Fintype E] [Fintype V] in
private theorem switchCrossed (a b c d : V) :
    endpointParity a b+endpointParity c d+endpointParity c a=endpointParity b d := by
  funext u
  change (siteParity a u+siteParity b u)+(siteParity c u+siteParity d u)+
    (siteParity c u+siteParity a u)=siteParity b u+siteParity d u
  calc
    _ = (siteParity a u+siteParity a u)+(siteParity c u+siteParity c u)+
      (siteParity b u+siteParity d u) := by abel
    _ = _ := by rw [addSelf,addSelf,zero_add,zero_add]

/-- Connected combined multiplicities have zero product covariance
after exact cancellation. Disconnected multiplicities retain only the
two actual crossed source-sector products. Coincidence is allowed. -/
theorem fourCount_missedPair (src dst : E→V) (cap : E→ℕ) (a b c d : V) :
    Nat.card (sameGraphSectors src dst cap (endpointParity a b+endpointParity c d) 0) ≤
      Nat.card (sameGraphSectors src dst cap (endpointParity a b) (endpointParity c d)) +
      (if missedPair src dst cap c d then
        Nat.card (sameGraphSectors src dst cap (endpointParity b d) (endpointParity c a))+
        Nat.card (sameGraphSectors src dst cap (endpointParity a d) (endpointParity c b)) else 0) := by
  let C := sameGraphSectors src dst cap (endpointParity a b+endpointParity c d) 0
  have hS {u v : V}
      (p : CopyWalk (src ∘ Sigma.fst : Copies cap→V) (dst ∘ Sigma.fst) u v) :
      Nat.card C=Nat.card (sameGraphSectors src dst cap
        (endpointParity a b+endpointParity c d+endpointParity u v) (endpointParity u v)) := by
    simpa only [C,sameGraphSectors,id_eq,zero_add] using
      (source_card_eq id p (endpointParity a b+endpointParity c d) 0)
  by_cases hd : missedPair src dst cap c d
  · rw [if_pos hd]
    by_cases hC : Nonempty C
    · obtain ⟨q⟩ := hC
      rcases fourSource_connected _ _ q.val a b c d q.property.1 with ha|hb|hf
      · have hh := hS ha.some
        rw [switchCrossed] at hh
        change Nat.card C≤_
        omega
      · have hh := hS hb.some
        have hs : endpointParity b a=endpointParity a b := add_comm _ _
        rw [←hs,switchCrossed] at hh
        change Nat.card C≤_
        omega
      · exact False.elim (hd hf)
    · have hz : Nat.card C=0 := by
        let _ : IsEmpty C := ⟨fun u=>hC ⟨u⟩⟩
        exact Nat.card_of_isEmpty
      change Nat.card C≤_
      exact hz.symm ▸ Nat.zero_le _
  · rw [if_neg hd,add_zero]
    have h : Nonempty (CopyWalk (src ∘ Sigma.fst : Copies cap→V) (dst ∘ Sigma.fst) c d) := by
      by_contra hc
      exact hd hc
    have hh := hS h.some
    rw [add_assoc,show endpointParity c d+endpointParity c d=0 from funext fun u=>addSelf _,add_zero] at hh
    exact hh.le

def jointMissedWeight (J : E→ℝ≥0∞) (src dst : E→V) (A B : V→Parity) (c d : V) : ℝ≥0∞ :=
  ∑' cap : E→ℕ,if missedPair src dst cap c d then
    (Nat.card (sameGraphSectors src dst cap A B):ℝ≥0∞)*commonCurrentWeight J cap else 0

theorem jointLebowitz_missedPair (J : E→ℝ≥0∞) (src dst : E→V) (a b c d : V) :
    jointSectorWeight J src dst (endpointParity a b+endpointParity c d) 0 ≤
      jointSectorWeight J src dst (endpointParity a b) (endpointParity c d)+
      jointMissedWeight J src dst (endpointParity b d) (endpointParity c a) c d+
      jointMissedWeight J src dst (endpointParity a d) (endpointParity c b) c d := by
  unfold jointSectorWeight jointMissedWeight
  rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro cap
  have h := fourCount_missedPair src dst cap a b c d
  by_cases hd : missedPair src dst cap c d
  · rw [if_pos hd] at h
    simp only [if_pos hd,←add_mul,←Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : _≤_)) zero_le
  · rw [if_neg hd,add_zero] at h
    simp only [if_neg hd,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

/-- Exact unrestricted current-pair expression retaining actual failure
of connection, for arbitrary original nonnegative couplings. -/
theorem jointMissedWeight_pair_sum (src dst : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (A B : V→Parity) (c d : V) :
    jointMissedWeight (ENNReal.ofReal ∘ J) src dst A B c d =
      ∑' p : (E→ℕ)×(E→ℕ),if missedPair src dst (p.1+p.2) c d then
        ENNReal.ofReal (singleWeightR src dst J A p.1)*ENNReal.ofReal (singleWeightR src dst J B p.2)
        else 0 := by
  let f := fun p : Σ cap : E→ℕ,UpCount cap=>if missedPair src dst p.1 c d then
    ENNReal.ofReal (singleWeightR src dst J A (fun e=>(p.2 e:ℕ)))*
      ENNReal.ofReal (singleWeightR src dst J B (fun e=>p.1 e-(p.2 e:ℕ))) else 0
  calc
    _ = ∑' p,f p := by
      unfold jointMissedWeight
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro cap
      by_cases hd : missedPair src dst cap c d
      · simp only [f,if_pos hd]
        rw [jointSector_card_splits,Nat.cast_sum,Finset.sum_mul,tsum_fintype]
        exact Finset.sum_congr rfl (fun u _=>jointFiberWeighted src dst hJ cap u A B)
      · simp [f,hd]
    _ = _ := by
      rw [←(jointMultiplicities E).tsum_eq f]
      apply tsum_congr
      intro p
      unfold f jointMultiplicities
      simp [Pi.add_apply]

end SKCold.Current
end
#print axioms SKCold.Current.fourCount_missedPair
#print axioms SKCold.Current.jointLebowitz_missedPair
#print axioms SKCold.Current.jointMissedWeight_pair_sum
