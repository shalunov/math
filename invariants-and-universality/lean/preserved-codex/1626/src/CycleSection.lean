module
public import CycleDigitLift
public import CycleRoots

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
noncomputable section
set_option synthInstance.maxSize 512

/-! The decoder d on Labels UAxis, its Borel section and the actual
identification of H(U) with P_d(Bhat). The residual at step k vanishes
modulo (k+1)!, so the finite digit choice applies at (k+2)!. -/

def digit (k : ℕ) := (digitLift k).choose

def residual : ℕ → Bhat → Bhat
  | 0, x => x
  | k+1, x => residual k x - (k+1).factorial • (digit k (residual k x)).val

theorem residual_zero (x : Bhat) (k : ℕ) : (residual k x).val (k+1) = 0 := by
  induction k with
  | zero => exact (one_smul ℕ (x.val 1)).symm.trans (quotientMod_killed (Nat.factorial 1) (x.val 1))
  | succ k ih =>
    have e := (digitLift k).choose_spec.2 (residual k x) ih
    rw [residual]
    exact sub_eq_zero.mpr e.symm

theorem residual_measurable (k : ℕ) : Measurable (residual k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    have m := cyclicCompletion_nsmul bIndex_measurable_lt BOrder BOrder_measurable (k+1).factorial
    have q := (digitLift k).choose_spec.1.comp ih
    simp only [residual, sub_eq_add_neg]
    exact baddBhat.add.comp (ih.prodMk (baddBhat.neg.comp (m.comp q.subtype_coe)))

def sectionDigits (x : Bhat) : Labels UAxis := (fun k => digit k (residual k x), default)

theorem sectionDigits_measurable : Measurable sectionDigits :=
  (Measurable.of_eval fun k => (digitLift k).choose_spec.1.comp (residual_measurable k)).prodMk
    measurable_const

theorem residual_tail (x : Bhat) (k : ℕ) :
    x - tail 0 (sectionDigits x) =
      residual k x - (k+1).factorial • tail k (sectionDigits x) := by
  induction k with
  | zero => simp [residual]
  | succ k ih =>
    rw [ih,tail_transition k,nsmul_add,residual,Nat.factorial_succ (k+1),
      Nat.mul_comm (k+2),mul_smul,← sub_sub]
    rfl

theorem sectionDigits_rightInverse : RightInverse sectionDigits (tail 0) := by
  intro x
  suffices x - tail 0 (sectionDigits x) = 0 from (sub_eq_zero.mp this).symm
  apply Subtype.ext
  funext k
  rw [residual_tail x k]
  have hr := (residual k x).property k (k+1) (Nat.le_succ k)
  rw [residual_zero, map_zero] at hr
  change (residual k x).val k - (k+1).factorial • (tail k (sectionDigits x)).val k = 0
  rw [← hr, Nat.factorial_succ, mul_smul, quotientMod_killed, nsmul_zero, sub_zero]

def rootEquiv : H UAxis ≃+ records (tail 0) :=
  rootRecordsEquiv (E := Bhat) (g := tail) tail_transition

theorem rootEquiv_bimeasurable :
    Measurable rootEquiv ∧ Measurable rootEquiv.symm := by
  let _ := baddBhat.std
  exact rootRecords_bimeasurable (E := Bhat) (g := tail) tail_transition tail_measurable
    baddBhat.add baddBhat.neg

#print axioms residual_zero
#print axioms residual_measurable
#print axioms sectionDigits_measurable
#print axioms residual_tail
#print axioms sectionDigits_rightInverse
#print axioms rootEquiv_bimeasurable
end
end InvariantsUniversality.BorelCycles
