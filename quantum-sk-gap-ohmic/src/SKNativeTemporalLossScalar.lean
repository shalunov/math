module
public import SKNativeTemporalPhysicalPath

@[expose] public section
noncomputable section
open Finset Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

def timeSegmentLoss {n : ℕ} (Γ h : ℝ) (a b : Fin (n+1)) : ℝ :=
  1-Real.exp (-(4*Γ)*(h*|(a.val:ℝ)-(b.val:ℝ)|))

theorem timeSegmentLoss_swap {n : ℕ} (Γ h : ℝ) (a b : Fin (n+1)) :
    timeSegmentLoss Γ h a b=timeSegmentLoss Γ h b a := by rw [timeSegmentLoss,timeSegmentLoss,abs_sub_comm]

theorem timeSegmentLoss_nonneg {n : ℕ} {Γ h : ℝ} (hΓ : 0≤Γ) (hh : 0≤h) (a b : Fin (n+1)) :
    0≤timeSegmentLoss Γ h a b := by
  apply sub_nonneg.mpr
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by norm_num) hΓ))
    (mul_nonneg hh (abs_nonneg _))

end SKCold.Current
end
#print axioms SKCold.Current.timeSegmentLoss_nonneg
#print axioms SKCold.Current.timeSegmentLoss_swap
