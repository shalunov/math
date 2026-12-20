module
public import SKNativeTemporalCovariance
public import SKNativeTemporalPhysicalPath

@[expose] public section
noncomputable section
open Finset Filter Topology Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

/-- The actual normalized spin covariance gains exactly the loss factor
from a genuine fixed free path; no positivity or parity approximations. -/
theorem originalSpin_temporal_cov_bound (src dst : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (Q : Finset E) (a b c d : V) {q : ℝ} (hq : q∈Set.Icc (0:ℝ) 1)
    (hk : ENNReal.ofReal q≤∏ e∈Q,ENNReal.ofReal (Real.tanh (J e)^2))
    (hQ : ∀ cap : E→ℕ,(∀ e∈Q,0<cap e)→¬missedPair src dst cap c d) :
    let M := spinExpect (bondAction src dst J)
    M (endpointParity a b+endpointParity c d)-M (endpointParity a b)*M (endpointParity c d) ≤
      (1-q)*(M (endpointParity b d)*M (endpointParity c a)+
        M (endpointParity a d)*M (endpointParity c b)) := by
  intro M
  let A := endpointParity a b
  let B := endpointParity c d
  let U := endpointParity b d
  let V₀ := endpointParity c a
  let X := endpointParity a d
  let Y := endpointParity c b
  let H := bondAction src dst J
  let Z := spinPartition H 0
  let N : ℝ := Fintype.card (V→Parity)
  let k := N*N
  let C (S T : V→Parity) := jointSectorWeight (ENNReal.ofReal ∘ J) src dst S T
  let Zp (S T : V→Parity) := spinPartition H S*spinPartition H T
  have hn : 0<N := by unfold N; positivity
  have hz : 0<Z := spinPartition_empty_pos H
  have hk₀ : 0<k := mul_pos hn hn
  have hP := originalSpinPartition_nonneg src dst hJ
  have hZp (S T : V→Parity) : 0≤Zp S T := mul_nonneg (hP S) (hP T)
  have hE (S T : V→Parity) : C S T=ENNReal.ofReal (Zp S T/k) := by
    unfold C
    rw [jointSectorWeight_eq_product src dst hJ,singleSector_eq_spinPartition src dst hJ,
      singleSector_eq_spinPartition src dst hJ]
    change ENNReal.ofReal (spinPartition H S/N)*ENNReal.ofReal (spinPartition H T/N)=_
    rw [←ENNReal.ofReal_mul (div_nonneg (hP S) hn.le),div_mul_div_comm]
  have hfour := jointLebowitz_missedPair (ENNReal.ofReal ∘ J) src dst a b c d
  have hmiss (S T : V→Parity) :
      jointMissedWeight (ENNReal.ofReal ∘ J) src dst S T c d≤ENNReal.ofReal (1-q)*C S T := by
    have h := jointMissedWeight_le_pathLoss src dst hJ S T c d Q hQ
    apply h.trans
    have he : (1:ℝ≥0∞)-ENNReal.ofReal q=ENNReal.ofReal (1-q) := by
      rw [ENNReal.ofReal_sub 1 hq.1,ENNReal.ofReal_one]
    rw [←he]
    exact mul_le_mul_of_nonneg_right (tsub_le_tsub_left hk 1) zero_le
  have h := hfour.trans (add_le_add (add_le_add le_rfl (hmiss U V₀)) (hmiss X Y))
  change C (A+B) 0≤C A B+ENNReal.ofReal (1-q)*C U V₀+ENNReal.ofReal (1-q)*C X Y at h
  simp only [hE,←ENNReal.ofReal_mul (sub_nonneg.mpr hq.2)] at h
  have h₁ := div_nonneg (hZp A B) hk₀.le
  have h₂ := mul_nonneg (sub_nonneg.mpr hq.2) (div_nonneg (hZp U V₀) hk₀.le)
  have h₃ := mul_nonneg (sub_nonneg.mpr hq.2) (div_nonneg (hZp X Y) hk₀.le)
  rw [←ENNReal.ofReal_add h₁ h₂,←ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃] at h
  have hr := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg h₁ h₂) h₃)).mp h
  have hp : Zp (A+B) 0≤Zp A B+(1-q)*(Zp U V₀+Zp X Y) := by
    apply (div_le_div_iff_of_pos_right hk₀).mp
    simpa only [add_div,mul_add,mul_div_assoc,add_assoc] using hr
  have hp' := div_le_div_of_nonneg_right hp (mul_nonneg hz.le hz.le)
  have hL : Zp (A+B) 0/(Z*Z)=spinPartition H (A+B)/Z := by
    dsimp [Zp,Z]
    field_simp
  have hR (S T : V→Parity) : Zp S T/(Z*Z)=M S*M T := by
    simp only [Zp,M,Z,H,spinExpect,div_mul_div_comm]
  have hTerm : ((1-q)*(Zp U V₀+Zp X Y))/(Z*Z)=(1-q)*(M U*M V₀+M X*M Y) := by
    rw [mul_div_assoc,add_div,hR,hR]
  rw [hL,add_div,hR A B,hTerm] at hp'
  change M (A+B)≤M A*M B+(1-q)*(M U*M V₀+M X*M Y) at hp'
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hp')

end SKCold.Current
end
#print axioms SKCold.Current.originalSpin_temporal_cov_bound
