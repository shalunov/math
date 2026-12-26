import IU845ZeroOne
open IU845
#check @IU845.printed_internal_zero_one_8_4_5
#print IU845.printed_internal_zero_one_8_4_5
#print IU845.ZeroOne845
#print IU845.ZF
#print IU845.AD
#print IU845.Scope
#print IU845.Power
#print IU845.QuotientMap
#print IU845.Fair
#print IU845.UF
#print IU845.Complete
#print IU845.Probability
#print IU845.FiniteLaw
#print IU845.Indicator
#print IU845.Represents
#print IU845.Represented
#print IU845.Completed
#print IU845.Null
#print IU845.Commutes
#print IU845.InRows
#print IU845.Relation
#print IU845.Test
#print IU845.Level
#print IU845.HitImage
#print IU845.Score
#print IU845.Integral01
#print IU845.RawZero
#print IU845.ExpectedZero
#print IU845.Receiver844
#print IU845.NullSwapGoal
#check @IU845.centered_sections
#check @IU845.expected_witness
#check @IU845.Join.receive
#check @IU845.Join.completedSwap
#check @IU842.ZF.nullSwap845
#check @IU842.ZF.interchange845
#print axioms IU845.printed_internal_zero_one_8_4_5
#print axioms IU845.ZeroOne845
#print axioms IU845.complete_by_baire
#print axioms IU845.incomplete_non_baire
#print axioms IU845.Join.Category.fromAD
#print axioms IU.SmallTests.arbitrary_baire
#print axioms IU845.indicator_probability
#print axioms IU845.centered_sections
#print axioms IU845.represented_commutes
#print axioms IU845.error_sections
#print axioms IU845.Join.completedSwap
#print axioms IU845.Cover.completed_product
#print axioms IU845.representative_error_rows
#print axioms IU845.descend_exception
#print axioms IU845.commutation_suffices
#print axioms IU845.commutes_raw
#print axioms IU845.expected_suffices
#print axioms IU845.expected_witness
#print axioms IU845.zero_expected_iff_raw
#print axioms IU845.Join.receive
#print axioms IU845.Join.sameZF
#print axioms IU845.Join.sameAD
#print axioms IU845.Join.lawIn
#print axioms IU845.Join.lawOut
#print axioms IU845.Join.pushFair
#print axioms IU845.Join.returnPart
#print axioms IU845.normalize_positive_part
#print axioms IU845.ratio_law
#print axioms IU845.normalized_countable
#print axioms IU844.printed_internal_positive_part_8_4_4
#print axioms IU842.printed_internal_raw_comparisons_8_4_2
#print axioms IU842.ZF.completedLaw
#print axioms IU842.ZF.cylDetermine
#print axioms IU842.ZF.nullSwap845
#print axioms IU842.ZF.interchange845
#print axioms IU842.ZF.strict845
#print axioms IU842.ZF.iterated845
#print axioms IU842.ZF.weight845
#print axioms IU842.ZF.weightedSum845
#print axioms IU842.ZF.weightedLimit845
#print axioms IU842.Mass.prodAdd
#print axioms IU842.Mass.prodPositive

universe u
example (M : Type u) [L.Structure M] :
    ZF M → ∀ w C coin z o Y q U : M, Scope w C coin z o Y q → UF Y U →
      Complete w Y U ∧ ∃ τ, Indicator z o Y U τ ∧ Probability w o Y τ (fun A => Sub A Y) ∧
        (Represented w C o Y q τ ↔ Commutes w C coin z Y U) ∧
        (Represented w C o Y q τ ↔ ExpectedZero w C coin z o Y q τ) :=
  printed_internal_zero_one_8_4_5 M

open Lean in
run_meta do
  let h := (← getEnv).header
  for m in h.moduleNames, d in h.moduleData do
    let names := d.imports.toList.map (fun i => toString i.module)
    IO.println ("IMPORT|" ++ toString m ++ "|" ++ String.intercalate "," names)
