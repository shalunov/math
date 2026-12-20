module
public import SKColdPhysicalCyclicNormalization

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

theorem summable_period_row_translate {r : ℕ} [NeZero r]
    (d : ℕ→ℕ) (J : ℕ→ℝ) (a b c : ZMod r) :
    summablePeriodRow d J (a+c) (b+c)=summablePeriodRow d J a b := by
  unfold summablePeriodRow
  apply tsum_congr
  intro i
  rw [show a+c+(d i:ZMod r)=a+(d i:ZMod r)+c by abel,
    show a+c-(d i:ZMod r)=a-(d i:ZMod r)+c by abel]
  simp only [add_right_cancel_iff]

/-- Exact translation of the true normalized periodized zero-field law.
This centers the pin at physical time zero rather than at a seam. -/
theorem summable_period_pair_translate {r : ℕ} [NeZero r]
    (d : ℕ→ℕ) (J : ℕ→ℝ) (a b c : ZMod r) :
    spinExpect (summablePeriodAction d J) (endpointParity a b)=
      spinExpect (summablePeriodAction d J) (endpointParity (a+c) (b+c)) := by
  refine spinExpect_pair_transport (Equiv.addRight c) _ _ 0 ?_ a b
  intro σ
  rw [add_zero]
  unfold summablePeriodAction
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight c)
  intro i
  apply Fintype.sum_equiv (Equiv.addRight c)
  intro j
  change spinChar (σ i)*summablePeriodRow d J i j*spinChar (σ j) =
    spinChar (σ ((Equiv.addRight c).symm ((Equiv.addRight c) i)))*
      summablePeriodRow d J (i+c) (j+c)*
      spinChar (σ ((Equiv.addRight c).symm ((Equiv.addRight c) j)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,summable_period_row_translate]

end SKCold.Current
end

#print axioms SKCold.Current.summable_period_row_translate
#print axioms SKCold.Current.summable_period_pair_translate
