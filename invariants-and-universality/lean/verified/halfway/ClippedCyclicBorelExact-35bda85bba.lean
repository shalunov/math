module
public import ClippedCyclicTruncationExact
public import DigitMaskExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem selectedCyclicCoordinates_apply {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (s : Finset X) (x : ModularCompletion (CyclicSum o)) (i : X) :
    selectedCyclicCoordinates o ho s x i = if i ∈ s then actualCoordinate o ho i x else 0 := by
  unfold selectedCyclicCoordinates
  rw [DFinsupp.mk_apply]
  split_ifs <;> rfl

section
variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X]

theorem modularReduceDigits_measurable (hX : MeasurableSet {p : X×X | p.1<p.2})
    (o : X → ℕ) (ho : Measurable o) (m : ℕ) (hm : 0 < m) :
    Measurable (fun x : ModularCompletion (CyclicSum o) =>
      modularStageDigits o m hm (reduceModular m hm x)) := by
  let M := ModularCompletion (CyclicSum o)
  let read (x : M) := modularStageDigits o _ (Nat.factorial_pos m) (x.val m)
  have hread : Measurable read := (completionMeasurable_iff_digits o (id : M→M)).mp measurable_id m
  have hd := cyclicDigitReduction_measurable hX (gcdOrders_pos o (Nat.factorial_pos m))
    (gcdOrders_pos o hm) (gcdOrders_measurable o ho m) (gcdOrders_dvd o (Nat.dvd_factorial hm le_rfl))
  have he (x : M) : modularStageDigits o m hm (reduceModular m hm x) =
      stageDigitReduce o hm (Nat.factorial_pos m) (Nat.dvd_factorial hm le_rfl) (read x) := by
    rw [reduceModular_late m hm le_rfl,modularStageDigits_natural]
  simp_rw [he]
  exact hd.comp hread

theorem clippedCyclicTruncation_digits_measurable (hX : MeasurableSet {p : X×X | p.1<p.2})
    (o : X → ℕ) (opos : ∀ i, 0 < o i) (ho : Measurable o) (m : ℕ) (hm : 0 < m) :
    Measurable (fun x : ModularCompletion (CyclicSum o) =>
      digitEquiv o opos (clippedCyclicTruncation o opos m hm x)) := by
  let M := ModularCompletion (CyclicSum o)
  let early (x : M) := (modularStageDigits o m hm (reduceModular m hm x)).val
  have hearly : Measurable early := (modularReduceDigits_measurable hX o ho m hm).subtype_coe
  let n (x : M) := max m ((early x).support.sup o)
  have hn : Measurable n := (measurable_of_countable (max m : ℕ→ℕ)).comp
    ((digitSupportSup_measurable o ho).comp hearly)
  let read (i : ℕ) (x : M) := (modularStageDigits o _ (Nat.factorial_pos i) (x.val i)).val
  have hread (i : ℕ) : Measurable (read i) :=
    ((completionMeasurable_iff_digits o (id : M→M)).mp measurable_id i).subtype_coe
  let late (x : M) := read (n x) x
  have hlate : Measurable late := measurable_countable_cases n hn read hread
  have hmask := (digitMask_measurable hX).comp (hearly.prodMk hlate)
  have identify (x : M) : (digitEquiv o opos (clippedCyclicTruncation o opos m hm x)).val =
      (late x).filter (fun i => early x i ≠ 0) := by
    ext i
    rw [digitEquiv_value,Finsupp.filter_apply]
    by_cases hi : early x i ≠ 0
    · have hh : i ∈ (early x).support := Finsupp.mem_support_iff.mpr hi
      have hN : o i ≤ n x := (Finset.le_sup hh).trans (le_max_right _ _)
      have e : clippedCyclicTruncation o opos m hm x i = actualCoordinate o opos i x := by
        rw [clippedCyclicTruncation,selectedCyclicCoordinates_apply,ite_eq_left (show i ∈ visibleCyclicCoordinates o x m hm from hh)]
      rw [e,ite_eq_left hi]
      exact actualCoordinate_late_digit o opos i (n x) hN x
    · have hh : i ∉ (early x).support := fun h => hi (Finsupp.mem_support_iff.mp h)
      have e : clippedCyclicTruncation o opos m hm x i = 0 := by
        rw [clippedCyclicTruncation,selectedCyclicCoordinates_apply,ite_eq_right (show i ∉ visibleCyclicCoordinates o x m hm from hh)]
      rw [e,ite_eq_right hi,map_zero,ZMod.val_zero]
  exact (show Measurable (fun x : M => (digitEquiv o opos (clippedCyclicTruncation o opos m hm x)).val)
    from by simp_rw [identify]; exact hmask).subtype_mk

end
end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.clippedCyclicTruncation_digits_measurable
