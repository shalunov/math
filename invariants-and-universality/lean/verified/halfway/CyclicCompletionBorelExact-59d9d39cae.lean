module
public import CyclicDigitCompletionExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

section Meas
variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]

scoped instance cyclicCompletionMeasurable (o : X → ℕ) :
    MeasurableSpace (ModularCompletion (CyclicSum o)) :=
  MeasurableSpace.comap (digitCompletionEquiv o) inferInstance

theorem digitCompletionEquiv_measurable (o : X → ℕ) : Measurable (digitCompletionEquiv o) :=
  comap_measurable _

theorem completionMeasurable_iff_digits (o : X → ℕ) {P : Type*} [MeasurableSpace P]
    (f : P → ModularCompletion (CyclicSum o)) :
    Measurable f ↔ ∀ n : ℕ, Measurable (fun p =>
      modularStageDigits o _ (Nat.factorial_pos n) ((f p).val n)) := by
  have h : Measurable f ↔ Measurable (digitCompletionEquiv o ∘ f) := measurable_comap_iff
  rw [h]
  constructor
  · exact fun hf n => (measurable_pi_apply n).comp hf.subtype_coe
  · intro h
    exact (Measurable.of_eval h).subtype_mk

variable [StandardBorelSpace X]

theorem cyclicCompletion_standardBorel (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) : StandardBorelSpace (ModularCompletion (CyclicSum o)) := by
  let : StandardBorelSpace (digitCompatible o) := digitCompatible_standardBorel hX o ho
  exact measuredModelOfEquiv (digitCompletionEquiv o)

theorem cyclicCompletion_add (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) :
    Measurable (fun z : ModularCompletion (CyclicSum o) × ModularCompletion (CyclicSum o) =>
      z.1 + z.2) := by
  let S := ModularCompletion (CyclicSum o)
  apply (completionMeasurable_iff_digits o (fun z : S×S => z.1+z.2)).mpr
  intro n
  let d := fun z : S => modularStageDigits o _ (Nat.factorial_pos n) (z.val n)
  have hd : Measurable d := (completionMeasurable_iff_digits o (id : S → S)).mp measurable_id n
  have h := (cyclicDigitAdd_measurable hX _ (gcdOrders_pos o (Nat.factorial_pos n)) (gcdOrders_measurable o ho (Nat.factorial n))).comp
    ((hd.comp (measurable_fst : Measurable (Prod.fst : S×S → S))).prodMk (hd.comp measurable_snd))
  have e (z : S×S) : d (z.1+z.2) =
      digitEquiv _ (gcdOrders_pos o (Nat.factorial_pos n))
        ((digitEquiv _ (gcdOrders_pos o (Nat.factorial_pos n))).symm (d z.1) +
          (digitEquiv _ (gcdOrders_pos o (Nat.factorial_pos n))).symm (d z.2)) := by
    unfold d modularStageDigits
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv]
    change digitEquiv _ _ (gcdCyclicQuotientEquiv o _ (z.1.val n + z.2.val n)) = _
    rw [map_add]
  change Measurable (fun z : S×S => d (z.1+z.2))
  simp_rw [e]
  exact h

theorem cyclicCompletion_neg (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) :
    Measurable (fun z : ModularCompletion (CyclicSum o) => -z) := by
  let S := ModularCompletion (CyclicSum o)
  apply (completionMeasurable_iff_digits o (fun z : S => -z)).mpr
  intro n
  let d := fun z : S => modularStageDigits o _ (Nat.factorial_pos n) (z.val n)
  have hd : Measurable d := (completionMeasurable_iff_digits o (id : S → S)).mp measurable_id n
  have h := (cyclicDigitNeg_measurable hX _ (gcdOrders_pos o (Nat.factorial_pos n)) (gcdOrders_measurable o ho (Nat.factorial n))).comp hd
  have e (z : S) : d (-z) = digitEquiv _ (gcdOrders_pos o (Nat.factorial_pos n))
        (-(digitEquiv _ (gcdOrders_pos o (Nat.factorial_pos n))).symm (d z)) := by
    unfold d modularStageDigits
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv]
    change digitEquiv _ _ (gcdCyclicQuotientEquiv o _ (-z.val n)) = _
    rw [map_neg]
  change Measurable (fun z : S => d (-z))
  simp_rw [e]
  exact h

theorem cyclicCompletion_nsmul (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) (m : ℕ) :
    Measurable (fun z : ModularCompletion (CyclicSum o) => m • z) := by
  induction m with
  | zero => simp only [zero_nsmul]; exact measurable_const
  | succ m ih =>
    simp only [succ_nsmul]
    exact (cyclicCompletion_add hX o ho).comp (ih.prodMk measurable_id)

theorem cyclicCompletion_torsion_measurable (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) : MeasurableSet (modularTorsion (CyclicSum o) :
      Set (ModularCompletion (CyclicSum o))) := by
  let : StandardBorelSpace (ModularCompletion (CyclicSum o)) := cyclicCompletion_standardBorel hX o ho
  change MeasurableSet {z : ModularCompletion (CyclicSum o) | ∃ n : ℕ, 0 < n ∧ n • z = 0}
  apply measurable_exists
  intro n
  by_cases h : 0 < n
  · simp only [h,true_and]
    exact measurableSet_eq_fun (cyclicCompletion_nsmul hX o ho n) measurable_const
  · simp [h]

theorem cyclicCompletion_torsion_standardBorel (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) : StandardBorelSpace (modularTorsion (CyclicSum o)) := by
  let : StandardBorelSpace (ModularCompletion (CyclicSum o)) := cyclicCompletion_standardBorel hX o ho
  exact (cyclicCompletion_torsion_measurable hX o ho).standardBorel

theorem cyclicTorsion_add (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) :
    Measurable (fun z : modularTorsion (CyclicSum o) × modularTorsion (CyclicSum o) => z.1+z.2) :=
  ((cyclicCompletion_add hX o ho).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))).subtype_mk

theorem cyclicTorsion_neg (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) : Measurable (fun z : modularTorsion (CyclicSum o) => -z) :=
  ((cyclicCompletion_neg hX o ho).comp measurable_subtype_coe).subtype_mk

end Meas

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.cyclicCompletion_torsion_standardBorel
#print axioms InvariantsUniversality.BorelTensors.cyclicTorsion_add
#print axioms InvariantsUniversality.BorelTensors.cyclicTorsion_neg
