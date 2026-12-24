module
public import PositiveCyclicAxisRecordsExact
public import ModularTruncationCoherenceExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

def cyclicIntegerWord {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i) (x : CyclicSum o) : X →₀ ℤ :=
  (digitEquiv o ho x).val.mapRange (fun a : ℕ => (a:ℤ)) rfl

theorem cyclicPack_integerWord {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i) (x : CyclicSum o) :
    cyclicPack o (cyclicIntegerWord o ho x) = x := by
  apply DFinsupp.ext
  intro i
  rw [cyclicPack_apply]
  change (((digitEquiv o ho x).val i : ℤ) : IntCyclic (o i)) = x i
  rw [← digitEquiv_symm_value o ho,Equiv.symm_apply_apply]

section Actual

variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X]

def freeAxisRecords (hX : MeasurableSet {p : X×X | p.1<p.2}) :
    CyclicAxisRecords (fun _ : X => 0) (FactorialCompletion X) where
  order := fun _ => 1
  pos_order _ := Nat.one_pos
  meas_order := measurable_const
  record m x := if hm : 0 < m then (canonicalCode (freeTruncation m hm x)).val else (0,fun _ => (default,0))
  meas_record m := by
    by_cases hm : 0 < m
    · simp only [dite_eq_left hm]
      exact measurable_subtype_coe.comp (canonicalCode_measurable.comp (freeTruncation_measurable hX m hm))
    · simp only [dite_eq_right hm]
      exact measurable_const
  refines m n x hm hn _ hmn := by
    simp only [dite_eq_left hm,dite_eq_left hn,pack_canonicalCode]
    obtain ⟨d,hd⟩ := freeTruncation_refines hm hn hmn x
    refine ⟨cyclicPack _ d,?_⟩
    rw [← map_sub,hd,map_nsmul]
  add_mod m x y hm _ _ _ := by
    simp only [dite_eq_left hm,pack_canonicalCode]
    obtain ⟨d,hd⟩ := freeTruncation_add m hm x y
    refine ⟨cyclicPack _ d,?_⟩
    rw [← map_add,← map_sub,hd,map_nsmul]

omit [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X] in
theorem totalTorsionAnnihilator (o : X → ℕ) (x : modularTorsion (CyclicSum o)) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨n,hn,hx⟩ := x.property
  exact ⟨n,hn,Subtype.ext hx⟩

def torsionAxisRecords (hX : MeasurableSet {p : X×X | p.1<p.2})
    (o : X → ℕ) (ho : ∀ i, 0 < o i) (hmeas : Measurable o) :
    CyclicAxisRecords o (modularTorsion (CyclicSum o)) where
  order := leastPositiveAnnihilator (totalTorsionAnnihilator o)
  pos_order x := (leastPositiveAnnihilator_spec _ x).1
  meas_order := by
    let : StandardBorelSpace (modularTorsion (CyclicSum o)) := cyclicCompletion_torsion_standardBorel hX o hmeas
    exact leastPositiveAnnihilator_measurable (cyclicTorsion_add hX o hmeas) _
  record m x := if hm : 0 < m then
    (canonicalCode (cyclicIntegerWord o ho (clippedCyclicTruncation o ho m hm x.val))).val
    else (0,fun _ => (default,0))
  meas_record m := by
    by_cases hm : 0 < m
    · simp only [dite_eq_left hm]
      have hr := (clippedCyclicTruncation_digits_measurable hX o ho hmeas m hm).subtype_coe.comp
        (measurable_subtype_coe : Measurable (Subtype.val : modularTorsion (CyclicSum o) → _))
      have he := (finsupp_mapRange_measurable hX (fun a : ℕ => (a : ℤ)) rfl
        (measurable_of_countable _)).comp hr
      exact measurable_subtype_coe.comp (canonicalCode_measurable.comp he)
    · simp only [dite_eq_right hm]
      exact measurable_const
  refines m n x hm hn _ hmn := by
    simp only [dite_eq_left hm,dite_eq_left hn,pack_canonicalCode,cyclicPack_integerWord]
    exact clippedCyclicTruncation_refines o ho hm hn hmn x.val
  add_mod m x y hm _ _ _ := by
    simp only [dite_eq_left hm,pack_canonicalCode,cyclicPack_integerWord]
    exact clippedCyclicTruncation_add o ho m hm x.val y.val

theorem torsionAxisRecords_witness (hX : MeasurableSet {p : X×X | p.1<p.2})
    (o : X → ℕ) (ho : ∀ i, 0 < o i) (hmeas : Measurable o) :
    (torsionAxisRecords hX o ho hmeas).TorsionWitness := by
  intro m x hm _
  change leastPositiveAnnihilator (totalTorsionAnnihilator o) x •
    cyclicPack o (pack ((torsionAxisRecords hX o ho hmeas).record m x)) = 0
  unfold torsionAxisRecords
  simp only [dite_eq_left hm,pack_canonicalCode,cyclicPack_integerWord]
  apply selectedCyclicCoordinates_killed
  have h := (leastPositiveAnnihilator_spec (totalTorsionAnnihilator o) x).2
  exact congrArg Subtype.val h

end Actual
end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.freeAxisRecords
#print axioms InvariantsUniversality.BorelTensors.torsionAxisRecords_witness
