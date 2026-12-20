module
public import SKNativeTemporalParityArrays

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

theorem pairSector_all_counts (src dst : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (A B : V→Parity) :
    (∑' p,pairFactorR src dst J A B p)=jointSectorWeight (ENNReal.ofReal ∘ J) src dst A B := by
  rw [jointSectorWeight_eq_product src dst hJ]
  unfold pairFactorR
  rw [ENNReal.tsum_prod (f:=fun a b=>ENNReal.ofReal (singleWeightR src dst J A a)*
    ENNReal.ofReal (singleWeightR src dst J B b))]
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,singleSectorWeight]

/-- Any specified set of edges which connects the genuine marks when
all occupied removes the corresponding positive fraction of crossed
current weight. This is the exact source temporal-saving step prior
to specializing to the consecutive Markov backbone. -/
theorem jointMissedWeight_le_pathLoss (src dst : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (A B : V→Parity) (c d : V) (Q : Finset E)
    (hQ : ∀ cap : E→ℕ,(∀ e∈Q,0<cap e)→¬missedPair src dst cap c d) :
    jointMissedWeight (ENNReal.ofReal ∘ J) src dst A B c d ≤
      (1-(∏ e∈Q,ENNReal.ofReal (Real.tanh (J e)^2)))*
        jointSectorWeight (ENNReal.ofReal ∘ J) src dst A B := by
  let F := pairFactorR src dst J A B
  let P : (E→ℕ)×(E→ℕ)→Prop := fun p=>∀ e∈Q,0<p.1 e+p.2 e
  let G := fun p=>if P p then F p else 0
  let H := fun p=>if P p then 0 else F p
  let k : ℝ≥0∞ := ∏ e∈Q,ENNReal.ofReal (Real.tanh (J e)^2)
  let S := ∑' p,F p
  have hS : S≠⊤ := by
    change (∑' p,pairFactorR src dst J A B p)≠⊤
    rw [pairSector_all_counts src dst hJ,jointSectorWeight_eq_product src dst hJ,
      singleSector_eq_spinPartition src dst hJ,singleSector_eq_spinPartition src dst hJ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hMass : k*S≤∑' p,G p := pair_source_sector_path_mass src dst hJ A B Q
  have hpart : (∑' p,H p)+(∑' p,G p)=S := by
    rw [←ENNReal.tsum_add]
    apply tsum_congr
    intro p
    by_cases h : P p <;> simp [H,G,h]
  have hG : (∑' p,G p)≠⊤ := by
    exact ne_top_of_le_ne_top hS (ENNReal.tsum_le_tsum fun p=>by
      by_cases h : P p <;> simp [G,h])
  have hH : (∑' p,H p)=S-(∑' p,G p) := ENNReal.eq_sub_of_add_eq hG hpart
  rw [←pairSector_all_counts src dst hJ,jointMissedWeight_pair_sum src dst hJ]
  change (∑' p,if missedPair src dst (p.1+p.2) c d then F p else 0)≤(1-k)*S
  calc
    _ ≤ ∑' p,H p := by
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : P p
      · have hc : ¬missedPair src dst (p.1+p.2) c d := hQ _ hp
        simp [H,hp,hc]
      · by_cases hm : missedPair src dst (p.1+p.2) c d <;> simp [H,hp,hm]
    _ = S-(∑' p,G p) := hH
    _ ≤ S-k*S := tsub_le_tsub_left hMass S
    _ = (1-k)*S := by
      simpa only [one_mul] using (ENNReal.sub_mul (a:=(1:ℝ≥0∞)) (b:=k) (c:=S) (fun _ _=>hS)).symm

end SKCold.Current
end
#print axioms SKCold.Current.pairSector_all_counts
#print axioms SKCold.Current.jointMissedWeight_le_pathLoss
