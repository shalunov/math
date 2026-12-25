module
public import IUPrintedBorelTensorAxisStock
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
noncomputable section
set_option synthInstance.maxSize 512

/-! §16.2.6. The printed positive index l is the Lean index l - 1.
The k-th reduction uses just k summands even for a noninitial tail. -/

abbrev Bhat := ModularCompletion (B CantorLex)
abbrev Adic := Bhat × RAxis

theorem baddBhat : BorelAddStructure Bhat :=
  ⟨cyclicCompletion_standardBorel bIndex_measurable_lt BOrder BOrder_measurable,
   cyclicCompletion_add bIndex_measurable_lt BOrder BOrder_measurable,
   cyclicCompletion_neg bIndex_measurable_lt BOrder BOrder_measurable⟩

theorem baddAdic : BorelAddStructure Adic := baddBhat.prod baddCompletion

def trunc : ℕ → ℕ → Labels UAxis → Bhat
  | 0, _, _ => 0
  | k+1, n, y => (y.1 n).val + (n+2) • trunc k (n+1) y

theorem trunc_step (k n : ℕ) (y : Labels UAxis) :
    trunc (k+1) n y = trunc k n y + (n+2).ascFactorial k • (y.1 (n+k)).val := by
  induction k generalizing n with
  | zero => simp [trunc]
  | succ k ih =>
    rw [trunc, ih, nsmul_add, ← add_assoc, ← mul_smul,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial, show n+1+k = n+(k+1) by omega]
    rfl

theorem trunc_stable (k n : ℕ) (y : Labels UAxis) :
    (trunc (k+1) n y).val k = (trunc k n y).val k := by
  change readModularStage k (trunc (k+1) n y) = readModularStage k (trunc k n y)
  rw [trunc_step, map_add, map_nsmul]
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_ascFactorial (n+2) k
  rw [ha, mul_smul, quotientMod_killed, add_zero]

def tail (n : ℕ) (y : Labels UAxis) : Bhat :=
  ⟨fun k => (trunc k n y).val k, modular_consecutive _ fun k =>
    ((trunc (k+1) n y).property k (k+1) (Nat.le_succ k)).trans (trunc_stable k n y)⟩

theorem tail_transition (n : ℕ) (y : Labels UAxis) :
    tail n y = (y.1 n).val + (n+2) • tail (n+1) y := by
  apply Subtype.ext
  funext k
  exact (trunc_stable k n y).symm

theorem trunc_measurable (k n : ℕ) : Measurable (trunc k n) := by
  induction k generalizing n with
  | zero => exact measurable_const
  | succ k ih =>
    have e : Measurable (fun y : Labels UAxis => (y.1 n).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_fst)
    have sm := cyclicCompletion_nsmul bIndex_measurable_lt BOrder BOrder_measurable (n+2)
    exact baddBhat.add.comp (e.prodMk (sm.comp (ih (n+1))))

theorem tail_measurable (n : ℕ) : Measurable (tail n) := by
  apply (completionMeasurable_iff_digits BOrder (tail n)).mpr
  intro k
  exact (completionMeasurable_iff_digits BOrder (trunc k n)).mp (trunc_measurable k n) k

#print axioms tail_transition
#print axioms tail_measurable
end
end InvariantsUniversality.BorelCycles
