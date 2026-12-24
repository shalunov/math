import IUPrintedErasureOmittedLettersStock
import IUPrintedErasureFirstReflectionStock
import LNEnumerate

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

variable {b : Ordinal.{u}}

structure ErasureReader (H : Set (RawPlacementPresentation b)) (r : Rank b) where
  enumerate : ℕ→ShortRaw r→RawLetter r
  measurable : ∀ n,Measurable (enumerate n)
  covers : ∀ p u,(p,u)∈possibleOmittedLetter H r→∃ n,enumerate n p=u

theorem omitted_has_reader [Countable (Rank b)] {H : Set (RawPlacementPresentation b)}
    (hH : AnalyticSet H) (r : Rank b) (hNo : ∀ x∈H,∀ y∈H,¬PlacementFirstDifference x y r) :
    Nonempty (ErasureReader H r) := by
  let : PolishSpace (ShortRaw r) := PolishSpace.mk
  let : BorelSpace (ShortRaw r) := inferInstance
  let : PolishSpace (RawLetter r) := PolishSpace.mk
  let : BorelSpace (RawLetter r) := inferInstance
  obtain ⟨B,hB,hsub,hCount⟩ := ErasureReflection.analytic_countable_sections_borel_envelope
    (possibleOmittedLetter_analytic hH r) (possibleOmittedLetter_countable H r hNo)
  let blank : RawLetter r := fun _=>false
  let B' : Set (ShortRaw r×RawLetter r) := B ∪ Prod.snd ⁻¹' {blank}
  have hB' : MeasurableSet B' := hB.union ((measurableSet_singleton blank).preimage measurable_snd)
  have hCount' (p : ShortRaw r) : {u | (p,u)∈B'}.Countable := by
    have eq : {u | (p,u)∈B'}={u | (p,u)∈B}∪{blank} := rfl
    rw [eq]
    exact (hCount p).union (countable_singleton _)
  obtain ⟨e,he,cover⟩ := LusinNovikov.exists_total_borel_enumerator hB' hCount'
    (fun p=>⟨blank,show (p,blank)∈B' from Or.inr rfl⟩)
  exact ⟨⟨e,he,fun p u h=>(cover p u).mp (Or.inl (hsub h))⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.omitted_has_reader
