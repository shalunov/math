import IUPrintedLimitTransferSourcePathReadoutStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
variable {b : Ordinal.{u}} [Countable (Rank b)] (beta : Rank b)
variable (schema : ℕ→ℕ→Option (Before beta))

def arrowLiteralSchema (q : Rank b) : ℕ→ℕ→Option (Before q) :=
  if h : q=beta then h.symm ▸ schema else fun _ _=>none

omit [Countable (Rank b)] in
theorem arrowLiteralSchema_at : arrowLiteralSchema beta schema beta=schema := by
  simp [arrowLiteralSchema]

def arrowLiteralPathData (x : RawPlacementPresentation b) (i : ℕ) : ℕ×(ℕ→ℕ) :=
  let w := sourceTransferWord schema x i
  (w.type,fun n=>if schema w.type n=none then 0 else w.slots n)

def arrowLiteralRaw (x : RawPlacementPresentation b) : RawAugmentedPlacement b :=
  (fun q=> if q=beta then fun _ _=>false else x q,
    fun q i=>if q=beta then arrowLiteralPathData beta schema x i else (0,fun _=>0))

def arrowLiteralSource (x : RawPlacementPresentation b) : LiteralTypedPlacementSource
    (arrowLiteralSchema beta schema) ({beta} : Set (Rank b)) :=
  ⟨arrowLiteralRaw beta schema x,by
    constructor
    · intro q hq
      have hh : q=beta := hq
      simp [arrowLiteralRaw,hh]
    · intro q hq
      have hh : q≠beta := hq
      simp [arrowLiteralRaw,hh]
    · intro q i n h
      by_cases hq : q=beta
      · subst q
        simp only [arrowLiteralRaw,ite_true,arrowLiteralSchema_at,arrowLiteralPathData] at h ⊢
        rw [ite_eq_left h]
      · simp [arrowLiteralRaw,hq]⟩

theorem arrowLiteralSource_measurable : Measurable (arrowLiteralSource beta schema) := by
  apply Measurable.subtype_mk
  refine (show Measurable (fun x=>(arrowLiteralRaw beta schema x).1) from ?_).prodMk ?_
  · refine Measurable.of_eval fun q=>?_
    by_cases hq : q=beta
    · simp only [arrowLiteralRaw,hq,ite_true]
      exact measurable_const
    · simp only [arrowLiteralRaw,hq,ite_false]
      exact measurable_pi_apply q
  · refine Measurable.of_eval fun q=>Measurable.of_eval fun i=>?_
    by_cases hq : q=beta
    · subst q
      simp only [ite_true,arrowLiteralPathData]
      refine (sourceTransferHeader_measurable (lam:=beta) i).prodMk (Measurable.of_eval fun n=>?_)
      let f (p : ℕ×ℕ) := if schema p.1 n=none then 0 else p.2
      exact (measurable_of_countable f).comp ((sourceTransferHeader_measurable (lam:=beta) i).prodMk
        (sourceTransferSlot_measurable schema i n))
    · simp only [hq,ite_false]
      exact measurable_const

theorem arrowLiteralSource_recovers {H : Set (RawPlacementPresentation b)}
    (hMode : SourceUsesTypedPaths schema H) {x : RawPlacementPresentation b} (hx : x∈H) :
    interpretedPlacement ({beta} : Set (Rank b))
      (literalSourceToAugmented (arrowLiteralSchema beta schema) {beta} (arrowLiteralSource beta schema x))=x := by
  let z := literalSourceToAugmented (arrowLiteralSchema beta schema) {beta} (arrowLiteralSource beta schema x)
  funext q i P
  by_cases hq : q=beta
  · subst q
    have ht : beta∈({beta} : Set (Rank b)) := rfl
    apply Bool.eq_iff_iff.mpr
    rw [interpretedPlacement_path _ _ ht]
    rw [sourceTransferWord_reads schema hMode hx i P]
    have hW : actualPlacementWord z beta i =
        ((sourceTransferWord schema x i).type,transferTypedTerm schema (sourceTransferWord schema x i)) := by
      apply Prod.ext
      · rw [show z = typedPlacementPathAdapter (arrowLiteralSchema beta schema) (arrowLiteralRaw beta schema x) from rfl,
          typedPlacementPathAdapter_header]
        simp [arrowLiteralRaw,arrowLiteralPathData]
      · funext n
        rw [show z = typedPlacementPathAdapter (arrowLiteralSchema beta schema) (arrowLiteralRaw beta schema x) from rfl,
          typedPlacementPathAdapter_term,arrowLiteralSchema_at]
        simp only [arrowLiteralRaw,ite_true,arrowLiteralPathData,transferTypedTerm]
        cases h : schema (sourceTransferWord schema x i).type n <;> simp only [Option.map_none,Option.map_some,
          reduceCtorEq,ite_false]
    change (actualPlacementWord z beta i).asRecords P ↔ _
    rw [hW]
  · have hq' : q∉({beta} : Set (Rank b)) := hq
    simp [interpretedPlacement,hq',literalSourceToAugmented,typedPlacementPathAdapter,arrowLiteralSource,
      arrowLiteralRaw,hq]

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.arrowLiteralSource_recovers
