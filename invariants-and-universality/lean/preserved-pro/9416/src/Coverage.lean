import Weak
import Mathlib.Data.Int.Basic
/-!
This calibration follows the exact existing weak raw address, including all
noncanonical tokens. It proves degree coverage without claiming that the raw
address map is onto Cantor or that it reflects the free-group shift.
-/
open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416

def actualWeakGeneratorWeight (i : Fin 2) : ℤ := if i.val = 0 then 1 else 0

def actualWeakGeneratorExponent (g : FreeTwo) : ℤ :=
  FreeGroup.sum (FreeGroup.map actualWeakGeneratorWeight g)

def actualWeakLetterWeight (a : Fin 2 × Bool) : ℤ :=
  if a.2 then actualWeakGeneratorWeight a.1 else -actualWeakGeneratorWeight a.1

theorem actualWeakGeneratorExponent_mk (w : List (Fin 2 × Bool)) :
    actualWeakGeneratorExponent (FreeGroup.mk w) = (w.map actualWeakLetterWeight).sum := by
  have hLetter :
      ((fun a : ℤ × Bool => cond a.2 a.1 (-a.1)) ∘
        (fun a : Fin 2 × Bool => (actualWeakGeneratorWeight a.1, a.2))) = actualWeakLetterWeight := by
    funext a
    cases h : a.2 <;> simp [actualWeakLetterWeight, h]
  rw [actualWeakGeneratorExponent, FreeGroup.map.mk, FreeGroup.sum_mk, List.map_map, hLetter]

def actualWeakSignTokenCount (sign : Bool) (token : ℕ) : ℕ :=
  if token % 2 = 0 then
    if token < 2 then (if sign then 1 else 0) else (if sign then 0 else 1)
  else 0

theorem actualWeakSignTokenCount_native {O : Set (ℕ →. ℕ)} (sign : Bool) :
    ActualTotalRecursiveIn O (actualWeakSignTokenCount sign) := by
  have hm : ActualTotalRecursiveIn O (fun k => k % 2) :=
    ActualTotalRecursiveIn.modConst (by decide)
  have hlt : ActualTotalRecursiveIn O (fun k => if k < 2 then 1 else 0) :=
    ActualTotalRecursiveIn.lessThan ActualTotalRecursiveIn.id (ActualTotalRecursiveIn.const 2)
  cases sign with
  | false =>
    have hf := ActualTotalRecursiveIn.branchZero hlt (ActualTotalRecursiveIn.const 1)
      (ActualTotalRecursiveIn.zero (O := O))
    apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero hm hf ActualTotalRecursiveIn.zero)
    intro k
    by_cases h : k < 2 <;> simp [actualWeakSignTokenCount, h]
  | true =>
    apply nativeRecursiveIn_pointwise_eq
      (ActualTotalRecursiveIn.branchZero hm hlt ActualTotalRecursiveIn.zero)
    intro k
    by_cases h : k < 2 <;> simp [actualWeakSignTokenCount, h]

def actualWeakSignCount (sign : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => actualWeakSignTokenCount sign n.unpair.1 + actualWeakSignCount sign n.unpair.2
termination_by n => n
decreasing_by exact (Nat.unpair_right_le n).trans_lt (Nat.lt_succ_self n)

def actualWeakSignCountStep (sign : Bool) (a : ℕ) : ℕ :=
  let n := a.unpair.1
  let past := a.unpair.2
  if n = 0 then 0
  else actualWeakSignTokenCount sign (n-1).unpair.1 +
    serialPastRead n (n-1).unpair.2 past

theorem actualWeakSignCountStep_native {O : Set (ℕ →. ℕ)} (sign : Bool) :
    ActualTotalRecursiveIn O (actualWeakSignCountStep sign) := by
  have hn : ActualTotalRecursiveIn O (fun a => a.unpair.1) := ActualTotalRecursiveIn.left
  have hp : ActualTotalRecursiveIn O (fun a => a.unpair.2) := ActualTotalRecursiveIn.right
  have hPred := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.pred hn
  have hHead := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left hPred
  have hTail := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right hPred
  have hAddress : ActualTotalRecursiveIn O
      (fun a => Nat.pair a.unpair.1 (Nat.pair a.unpair.1.pred.unpair.2 a.unpair.2)) :=
    ActualTotalRecursiveIn.pair hn (ActualTotalRecursiveIn.pair hTail hp)
  have hRead := ActualTotalRecursiveIn.comp (serialPastRead_native (O := O)) hAddress
  have hWeight := ActualTotalRecursiveIn.comp (actualWeakSignTokenCount_native (O := O) sign) hHead
  apply nativeRecursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.branchZero hn ActualTotalRecursiveIn.zero
      (ActualTotalRecursiveIn.sum hWeight hRead))
  intro a
  simp only [actualWeakSignCountStep, Function.comp_def, Nat.unpair_pair, Nat.pred_eq_sub_one]

theorem actualWeakSignCount_serial_exact (sign : Bool) (n : ℕ) :
    serialRegisterOutput (actualWeakSignCountStep sign) n = actualWeakSignCount sign n := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
    simp only [serialRegisterOutput, actualWeakSignCountStep, actualWeakSignCount, Nat.unpair_pair, ↓reduceIte]
  | succ k =>
    have ht : k.unpair.2 < k+1 := (Nat.unpair_right_le k).trans_lt (Nat.lt_succ_self k)
    have hRead := serialPastRead_actual (actualWeakSignCountStep sign) (k+1) k.unpair.2 ht
    change actualWeakSignCountStep sign (Nat.pair (k+1) (serialPastRegister (actualWeakSignCountStep sign) (k+1))) =
      actualWeakSignCount sign (k+1)
    rw [actualWeakSignCount]
    simp only [actualWeakSignCountStep, Nat.unpair_pair, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, hRead]
    rw [ih _ ht]

theorem actualWeakSignCount_native {O : Set (ℕ →. ℕ)} (sign : Bool) :
    ActualTotalRecursiveIn O (actualWeakSignCount sign) :=
  (funext (actualWeakSignCount_serial_exact sign)) ▸
    serialRegisterOutput_native (actualWeakSignCountStep_native sign)

theorem actualWeakLetterWeight_rawToken (token : ℕ) :
    actualWeakLetterWeight (rawWeakLetterAt token) =
      (actualWeakSignTokenCount true token : ℤ) - (actualWeakSignTokenCount false token : ℤ) := by
  by_cases hz : token % 2 = 0 <;> by_cases hp : token < 2 <;>
    simp [actualWeakLetterWeight, actualWeakGeneratorWeight, rawWeakLetterAt,
      actualWeakSignTokenCount, hz, hp]

theorem actualWeakGeneratorExponent_rawAddress (n : ℕ) :
    actualWeakGeneratorExponent (FreeGroup.mk (rawWeakWordAt n)) =
      (actualWeakSignCount true n : ℤ) - (actualWeakSignCount false n : ℤ) := by
  rw [actualWeakGeneratorExponent_mk]
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
    simpa only [rawWeakWordAt, actualWeakSignCount, List.map_nil, List.sum_nil] using
      (show (0 : ℤ) = ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) from rfl)
  | succ k =>
    have ht : k.unpair.2 < k+1 := (Nat.unpair_right_le k).trans_lt (Nat.lt_succ_self k)
    rw [rawWeakWordAt, List.map_cons, List.sum_cons, actualWeakLetterWeight_rawToken, ih _ ht]
    simp only [actualWeakSignCount, Int.natCast_add]
    omega

def actualWeakExponentAbsAddress (n : ℕ) : ℕ :=
  (actualWeakSignCount true n - actualWeakSignCount false n) +
  (actualWeakSignCount false n - actualWeakSignCount true n)

theorem actualWeakExponentAbsAddress_native {O : Set (ℕ →. ℕ)} :
    ActualTotalRecursiveIn O actualWeakExponentAbsAddress := by
  have hPos : ActualTotalRecursiveIn O (actualWeakSignCount true) := actualWeakSignCount_native true
  have hNeg : ActualTotalRecursiveIn O (actualWeakSignCount false) := actualWeakSignCount_native false
  have hF := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.sub (ActualTotalRecursiveIn.pair hPos hNeg)
  have hR := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.sub (ActualTotalRecursiveIn.pair hNeg hPos)
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.sum hF hR)
  intro n
  simp only [actualWeakExponentAbsAddress, Function.comp_def, Nat.unpair_pair]

theorem actualWeakGeneratorExponent_abs_rawAddress (n : ℕ) :
    (actualWeakGeneratorExponent (FreeGroup.mk (rawWeakWordAt n))).natAbs =
      actualWeakExponentAbsAddress n := by
  rw [actualWeakGeneratorExponent_rawAddress]
  unfold actualWeakExponentAbsAddress
  let p := actualWeakSignCount true n
  let q := actualWeakSignCount false n
  change ((p : ℤ) - (q : ℤ)).natAbs = (p-q) + (q-p)
  by_cases h : q ≤ p
  · have e : (p : ℤ) - (q : ℤ) = ((p-q : ℕ) : ℤ) := by omega
    rw [e, Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, Nat.add_zero]
  · have h' : p ≤ q := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have e : (p : ℤ) - (q : ℤ) = -((q-p : ℕ) : ℤ) := by omega
    rw [e, Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_eq_zero_of_le h', Nat.zero_add]

end InvariantsUniversality.SmoothFiber9416

/-!
Literal raw weak address hits every physical Turing degree. No appeal to
a surjective weak label, rounding of codes, or a reduced free-group word
algorithm is made. At address a^n one reads position n of the supplied y.
-/
open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416

def actualWeakPositivePowerStep (n : ℕ) : ℕ :=
  (Nat.pair 0 n).succ

def actualWeakPositivePowerAddress (n : ℕ) : ℕ :=
  (actualWeakPositivePowerStep^[n]) 0

theorem actualWeakPositivePowerStep_native {O : Set (ℕ →. ℕ)} :
    ActualTotalRecursiveIn O actualWeakPositivePowerStep :=
  ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ
    (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const 0) ActualTotalRecursiveIn.id)

theorem actualWeakPositivePowerAddress_native {O : Set (ℕ →. ℕ)} :
    ActualTotalRecursiveIn O actualWeakPositivePowerAddress := by
  have hIn : ActualTotalRecursiveIn O (fun n => Nat.pair 0 n) :=
    ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const 0) ActualTotalRecursiveIn.id
  have hIter : ActualTotalRecursiveIn O
      (fun a => (actualWeakPositivePowerStep^[a.unpair.2]) a.unpair.1) :=
    recursiveIn_iterated_step (actualWeakPositivePowerStep_native (O := O))
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp hIter hIn)
  intro n
  simp only [actualWeakPositivePowerAddress, Function.comp_def, Nat.unpair_pair]

theorem actualWeakWordAt_positivePowerAddress (n : ℕ) :
    rawWeakWordAt (actualWeakPositivePowerAddress n) = List.replicate n (0, true) := by
  induction n with
  | zero => simp only [actualWeakPositivePowerAddress, Function.iterate_zero_apply, rawWeakWordAt, List.replicate_zero]
  | succ n ih =>
    change rawWeakWordAt ((actualWeakPositivePowerStep^[n+1]) 0) =
      List.replicate (n+1) (0, true)
    rw [Function.iterate_succ_apply']
    change rawWeakWordAt ((Nat.pair (rawWeakLetterIndex (0,true)) (actualWeakPositivePowerAddress n)).succ) =
      List.replicate (n+1) (0,true)
    rw [rawWeakWordAt_push, ih, List.replicate_succ]

theorem actualWeakExponent_rawPositivePowerAbs (n : ℕ) :
    (actualWeakGeneratorExponent (FreeGroup.mk (rawWeakWordAt (actualWeakPositivePowerAddress n)))).natAbs = n := by
  rw [actualWeakGeneratorExponent_mk, actualWeakWordAt_positivePowerAddress]
  have he (n : ℕ) :
      ((List.replicate n ((0 : Fin 2),true)).map actualWeakLetterWeight).sum = (n : ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Int.natCast_succ]
      have hOne : actualWeakLetterWeight (0,true) = 1 := rfl
      rw [hOne, add_comm]
  rw [he, Int.natAbs_natCast]

def actualWeakDegreeWitness (y : Tape) : FreeTwoNames :=
  fun g => y (actualWeakGeneratorExponent g).natAbs

theorem actualWeakDegreeWitness_read (y : Tape) (n : ℕ) :
    rawWeakFreeTwoTape (actualWeakDegreeWitness y) n = y (actualWeakExponentAbsAddress n) :=
  congrArg y (actualWeakGeneratorExponent_abs_rawAddress n)

theorem actualWeakDegreeWitness_reads_every_bit (y : Tape) (n : ℕ) :
    rawWeakFreeTwoTape (actualWeakDegreeWitness y) (actualWeakPositivePowerAddress n) = y n :=
  congrArg y (actualWeakExponent_rawPositivePowerAbs n)

theorem actualWeakDegreeWitness_same_native_degree (y : Tape) :
    actualTapeDegreeSame (rawWeakFreeTwoTape (actualWeakDegreeWitness y)) y := by
  constructor
  · let O : Set (ℕ →. ℕ) := {physicalTapeOracle y}
    have hRead : ActualTotalRecursiveIn O (fun k => (y k).toNat) := Nat.RecursiveIn.oracle _ rfl
    change ActualTotalRecursiveIn O (fun k => (rawWeakFreeTwoTape (actualWeakDegreeWitness y) k).toNat)
    apply nativeRecursiveIn_pointwise_eq
      (ActualTotalRecursiveIn.comp hRead (actualWeakExponentAbsAddress_native (O := O)))
    intro k
    exact congrArg (fun b : Bool => Part.some b.toNat) (actualWeakDegreeWitness_read y k).symm
  · let O : Set (ℕ →. ℕ) :=
      {physicalTapeOracle (rawWeakFreeTwoTape (actualWeakDegreeWitness y))}
    have hRead : ActualTotalRecursiveIn O
        (fun k => (rawWeakFreeTwoTape (actualWeakDegreeWitness y) k).toNat) :=
      Nat.RecursiveIn.oracle _ rfl
    change ActualTotalRecursiveIn O (fun k => (y k).toNat)
    apply nativeRecursiveIn_pointwise_eq
      (ActualTotalRecursiveIn.comp hRead (actualWeakPositivePowerAddress_native (O := O)))
    intro k
    exact congrArg (fun b : Bool => Part.some b.toNat) (actualWeakDegreeWitness_reads_every_bit y k)

theorem rawWeakFreeTwoTape_hits_every_actual_turing_degree (y : Tape) :
    ∃ x : FreeTwoNames, actualTapeDegreeSame (rawWeakFreeTwoTape x) y :=
  ⟨actualWeakDegreeWitness y, actualWeakDegreeWitness_same_native_degree y⟩

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakFreeTwoTape_hits_every_actual_turing_degree
