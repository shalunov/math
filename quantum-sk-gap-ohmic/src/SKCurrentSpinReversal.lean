module
public import SKCurrentPhysicalMixed

@[expose] public section
noncomputable section
open Finset BigOperators Classical
namespace SK.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

set_option linter.unusedVariables false in
def flipSpins : (V→Bool)≃(V→Bool) where
  toFun σ := fun x=>!(σ x)
  invFun σ := fun x=>!(σ x)
  left_inv σ := funext fun x=>Bool.not_not _
  right_inv σ := funext fun x=>Bool.not_not _

set_option linter.unusedSectionVars false in
omit [DecidableEq E] in
theorem biasedAction_flip (s t : E→V) (J : E→ℝ) (h : V→ℝ) (σ : V→Bool) :
    biasedAction s t J (-h) (flipSpins σ)=biasedAction s t J h σ := by
  unfold biasedAction flipSpins
  simp [sign_flip,Pi.neg_apply,mul_assoc]

omit [DecidableEq E] in
theorem weightedBiasAvg_flip (s t : E→V) (J : E→ℝ) (h : V→ℝ) (F : (V→Bool)→ℝ) :
    weightedBiasAvg s t J (-h) F=weightedBiasAvg s t J h (fun σ=>F (flipSpins σ)) := by
  unfold weightedBiasAvg
  rw [← Equiv.sum_comp (flipSpins (V:=V)) (fun σ=>F σ*Real.exp (biasedAction s t J (-h) σ)),
    ← Equiv.sum_comp (flipSpins (V:=V)) (fun σ=>Real.exp (biasedAction s t J (-h) σ))]
  simp [biasedAction_flip]

omit [DecidableEq E] in
theorem biasedConnected_flip (s t : E→V) (J : E→ℝ) (h : V→ℝ) (x y : V) :
    biasedConnected s t J (-h) x y=biasedConnected s t J h x y := by
  unfold biasedConnected
  simp_rw [weightedBiasAvg_flip]
  have hm (z : V) : weightedBiasAvg s t J h (fun σ=>sign (flipSpins σ z)) =
      -weightedBiasAvg s t J h (fun σ=>sign (σ z)) := by
    unfold weightedBiasAvg flipSpins
    simp only [Equiv.coe_fn_mk,sign_flip,neg_mul]
    rw [sum_neg_distrib,neg_div]
  rw [hm x,hm y,neg_mul_neg]
  congr 1
  unfold weightedBiasAvg flipSpins
  simp [sign_flip]

/-- Original finite mixed current comparison for a sitewise bias of
    either one sign, exactly as used in the printed physical model. -/
theorem actual_mixed_current_one_sign (s t : E→V) {L J : E→ℝ} {h : V→ℝ}
    (hL : ∀ e,0≤L e) (hJ : ∀ e,0≤J e) (hh : (∀ a,0≤h a) ∨ (∀ a,h a≤0)) (x y : V) :
    biasedConnected s t J h x y-zeroFieldCov s t L x y ≤
      ∑ e,(max (J e-L e) 0)*(zeroFieldCov s t L x (s e)*biasedConnected s t J h (t e) y+
        zeroFieldCov s t L x (t e)*biasedConnected s t J h (s e) y) := by
  rcases hh with hh|hh
  · exact actual_mixed_ising_current_comparison s t hL hJ hh x y
  · have hn (a : V) : 0≤(-h) a := neg_nonneg.mpr (hh a)
    simpa only [biasedConnected_flip] using actual_mixed_ising_current_comparison s t hL hJ hn x y

end SK.RandomCurrent
end
end
#print axioms SK.RandomCurrent.biasedConnected_flip
#print axioms SK.RandomCurrent.actual_mixed_current_one_sign
