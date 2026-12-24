import IUEndCompactCardinality
import IUEndCompactProjectiveHard

open Set Function Ordinal Cardinal
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u

/-- The arbitrary compact family part of the printed theorem.
The actual common H for the first block is chosen once before A. -/
theorem printed_endCompact_arbitrary_bank_upper
    (a : Ordinal.{u}) (hc : Countable (Iio a)) (inf : ω≤a) :
    let L := (instantiatedPrintedIntervalTheorem a hc).L
    ∃ r : ℕ→Ordinal.{u}, ∀ A : Set EndCompactBankSpace, IsCompact A →
      EndCompactPiTwo {U | endCompactResidual a L (endNumberFirstBlock a) r A U=a} := by
  let L := (instantiatedPrintedIntervalTheorem a hc).L
  obtain ⟨le,pos,drop,first,r,hr,_,cof⟩ := endNumber_modeled_first_block_schedule hc inf L
  exact ⟨r,fun A hA=>endCompact_residual_bound_PiTwo hc le pos drop first L r hr cof A hA⟩

/-- One compact bank independent of the countable height witnesses both
continuous Pi^1_2 completeness and the continuum testing minimum. -/
theorem printed_endCompact_one_complete_bank :
    ∃ A : Set EndCompactBankSpace,IsCompact A ∧
      ∀ (a : Ordinal.{u}) (hc : Countable (Iio a)),ω≤a →
        let L := (instantiatedPrintedIntervalTheorem a hc).L
        ∃ r : ℕ→Ordinal.{u},
          EndCompactRequestComplete {U | endCompactResidual a L (endNumberFirstBlock a) r A U=a} ∧
          endNumberMinimum (a:=a) L (endCompactRuleS (A:=A)) endCompactRuleT
            (endCompactRuleQ L (endNumberFirstBlock a) r)=Cardinal.continuum := by
  let A := endCompactFullBank endCompactUniversalQ
  have comp : IsCompact A := endCompactFullBank_compact _
  refine ⟨A,comp,fun a hc inf=>?_⟩
  let L := (instantiatedPrintedIntervalTheorem a hc).L
  obtain ⟨le,pos,drop,first,r,hr,mono,cof⟩ := endNumber_modeled_first_block_schedule hc inf L
  exact ⟨r,⟨endCompact_residual_bound_PiTwo hc le pos drop first L r hr cof A comp,
    endCompact_hard_on_Baire_reals hc le pos drop first L r hr mono cof⟩,
    endCompact_universal_count_exact hc le pos drop first L r hr mono cof⟩

/-- Both arms of 18.4.4, with standard actual Cantor-node codings and
the previously established exact testing count. -/
theorem printed_compact_families_unconditional_bounds_18_4_4 :
    (∀ (a : Ordinal.{u}) (hc : Countable (Iio a)),ω≤a →
      let L := (instantiatedPrintedIntervalTheorem a hc).L
      ∃ r : ℕ→Ordinal.{u}, ∀ A : Set EndCompactBankSpace, IsCompact A →
        EndCompactPiTwo {U | endCompactResidual a L (endNumberFirstBlock a) r A U=a}) ∧
    ∃ A : Set EndCompactBankSpace,IsCompact A ∧
      ∀ (a : Ordinal.{u}) (hc : Countable (Iio a)),ω≤a →
        let L := (instantiatedPrintedIntervalTheorem a hc).L
        ∃ r : ℕ→Ordinal.{u},
          EndCompactRequestComplete {U | endCompactResidual a L (endNumberFirstBlock a) r A U=a} ∧
          endNumberMinimum (a:=a) L (endCompactRuleS (A:=A)) endCompactRuleT
            (endCompactRuleQ L (endNumberFirstBlock a) r)=Cardinal.continuum :=
  ⟨printed_endCompact_arbitrary_bank_upper,printed_endCompact_one_complete_bank⟩

#print axioms printed_endCompact_arbitrary_bank_upper
#print axioms printed_endCompact_one_complete_bank
#print axioms printed_compact_families_unconditional_bounds_18_4_4
end
end InvariantsUniversality.Chapter18
