import IUGregoryActualPhysicalLiteralSelectedRow
import IUGregoryActualOriginalWFTarskiConstruction
import IUGregoryActualHCHullNativeAxioms
import IUGregoryPositiveProperTablePair
import IUGregoryWFValidDirectParser
import IUGregoryRawOmegaProperTablesOnly

open Set Function
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment

namespace CountableActualHCPresentation

/-- Use the actual value of the selected physical root. The original
σ truth is passed through the previously checked same-assignment
physical parser read; sigma itself is not replaced by a selected
external syntactic enumeration. -/
theorem tables_of_uncountable_model
    {H : Set ActualHC} (N : CountableActualHCPresentation H) (rank : ℕ≃N.RankSet)
    (sigma : Formula 0) (root : ℕ) (hRoot : N.value root=sigma.physicalSetCode)
    {D : Type u} (R : RelationTape D) (hu : ¬Countable D) (hSigma : sigma.realize R Fin.elim0) :
    Nonempty (RawOmegaProperTables (N.code rank) root) := by
  let B := RawBank.actualDirectParser N.memBits N.numAddress
  have parser := RawBank.actualDirectParser_valid N.standard
  have wf := RawBank.validDirectParser_depends_wf parser N.well_founded
  have hNorm (i : ℕ) : N.physical.val (N.numAddress i)=HCUniverse.numeral i := N.numeral_read i
  have eq : N.physical.nums N.numAddress=N.numAddress := rfl
  have sem := N.physical.literalOriginalFormula_reads_selected_row N.numAddress hNorm wf
    (by simpa only [eq] using parser) (by simpa only [eq] using N.standard)
    (unordered_pairing_of_actual_ordered_pairs N.actual_pairs) sigma hRoot
  let p := B.formulaOfWF wf 0 (root+4)
  have finalRead : (p.recoverPhysicalAddresses N.numAddress).realize R Fin.elim0 ↔ sigma.realize R Fin.elim0 := by
    exact sem.2 D R Fin.elim0
  have hTop := (p.realize_recoverPhysicalAddresses R N.numAddress Fin.elim0).mp (finalRead.mpr hSigma)
  obtain ⟨L,U,T,V,f,hi,hne,hT,hV,hEq,top⟩ := RawBank.positive_total_table_pair wf N.numAddress root R hu hTop
  exact ⟨⟨B,parser,L,U,T,V,f,hi,hne,hT,hV,hEq,top⟩⟩

end CountableActualHCPresentation

/-- Produce one actual transitive HC witness containing every
designated seed object, the original σ root, and both literal
countable tables. Additional physical graph parameters can be
chosen before the hull and survive in this same presentation. -/
theorem positive_omega_presentation_from_uncountable_original_model
    (seed : Set ActualHC) (hc : seed.Countable) (sigma : Formula 0)
    {D : Type u} (R : RelationTape D) (hu : ¬Countable D) (hSigma : sigma.realize R Fin.elim0) :
    ∃ (H : Set ActualHC) (N : CountableActualHCPresentation H) (rank : ℕ≃N.RankSet) (root : ℕ),
      seed⊆H ∧ N.value root=sigma.physicalSetCode ∧
      (N.code rank).ExactNativeAxioms ∧ Nonempty (RawOmegaProperTables (N.code rank) root) := by
  obtain ⟨H,hH,hSeed⟩ := ActualHCHull_exists (insert sigma.physicalSetCode seed) (hc.insert _)
  obtain ⟨N⟩ := CountableActualHCPresentation.exists_of_hull hH
  obtain ⟨rank⟩ := N.rankEnumeration_exists
  obtain ⟨root,hroot⟩ := N.covers (hSeed (Or.inl rfl))
  exact ⟨H,N,rank,root,fun z hz=>hSeed (Or.inr hz),hroot,N.code_satisfies_actual_native_axioms rank,
    N.tables_of_uncountable_model rank sigma root hroot R hu hSigma⟩

end InvariantsUniversality.GregoryFragment
