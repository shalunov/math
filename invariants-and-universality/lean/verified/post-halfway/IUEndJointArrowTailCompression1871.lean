import IUEndJointArrowShiftedTest1871
import IUPrintedArrowClassificationAssemblyStock

universe u v
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory
open Chapter4 Chapter4.Interval Chapter4.Interval.ErasureNames Chapter4.Interval.DegreeOrdinal
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 6400000

variable {a cut : Ordinal.{u}} (hu : cut≤a)
variable (M : InstantiatedPrintedIntervalTheorem a) [Countable (Rank a)]
variable {X : Type v} [MeasurableSpace X] [StandardBorelSpace X]
local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D

/-- On the raw full-height representation, erase all levels except the
tail ranks of the chosen color. No Borel uniform choice of a prefix's
roster enumerations is needed: the existing erasure and path-transfer
theorems keep all actual omitted references. -/
theorem jointArrow_classification_of_fixed_prefix_test
    {p : ℕ} (hp : 2≤p) (A : DegreeCNF (a-cut)) (hPos : 0<a-cut)
    (R : ArrowRankPartition p A) (F : X→X→Prop) (f : X→ActualDiagram M)
    (mf : Measurable f) (red : ∀ x y,F x y↔ActualPrefix M a (f x) (f y))
    (same : ∀ x y,ActualPrefix M cut (f x) (f y)) (s : Fin p)
    (mono : ∀ z : Pair,z.1.1∈range f→z.1.2∈range f→
      jointArrowTest hu M (by omega) R.part z=s) :
    ArrowRawClassification p A F := by
  let G := arrowReadRaw M ∘ f
  have mG := (arrowReadRaw_measurable M).comp mf
  have hH : AnalyticSet (range G) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mG
  let T : Set (Rank (a-cut)) := {r | R.part r=s}
  let S := jointArrowKeep hu T
  have hPat : ComparableDifferencePattern (range G) S := by
    rw [range_comp]
    exact jointArrowTest_pattern hu M hp R.part s (range f)
      (by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact same x y) mono
  have hEq (x y : X) : F x y↔PlacementEq (G x) (G y) :=
    (red x y).trans (arrowReadRaw_eq M (f x) (f y))
  let keep := jointArrowKeepIso hu T
  have comp := printed_compression_comparable_differences_4_5_8 _ _ hH hPat
  by_cases hS : S.Nonempty
  · let e := retainedRankIso S
    let _ : Countable (Rank (retainedOrderType S)) := e.symm.injective.countable
    let put : Rank (retainedOrderType S) ↪o Rank (arrowHeight p (a-cut)) :=
      (e.symm.toOrderEmbedding.trans keep.symm.toOrderEmbedding).trans (R.place s)
    have put_reads (r : T) : put (e (keep r))=R.place s r := by
      change R.place s (keep.symm (e.symm (e (keep r))))=_
      rw [e.symm_apply_apply,keep.symm_apply_apply]
    by_cases he : arrowExceptional p A
    · rcases R.guard he s with ⟨lam,_,hLim,hTlam,hCof,hVal⟩|hSkip
      · let t := jointTailRank hu lam
        have ht : t∈S := (keep ⟨lam,hTlam⟩).2
        have hLimit : IsSuccLimit t.1 := Ordinal.isSuccLimit_add cut hLim
        have htc : TransferCofinal S t := jointArrowKeep_cofinal hu lam hLim hCof
        obtain ⟨schema,hPath⟩ := arrowReadRaw_usesPaths M t hLimit
        have hMode : SourceUsesTypedPaths schema (range G) :=
          fun x hx=> hPath x (by rcases hx with ⟨y,rfl⟩; exact ⟨f y,rfl⟩)
        obtain ⟨Z,q,schema',hq,_,mZ,hPaths,_,hZe,hZi⟩ :=
          (printed_limit_transfer_compression_4_5_9 _ _ hH hPat t ht hLimit htc schema hMode).realization
        have hq' : q=e (keep ⟨lam,hTlam⟩) :=
          Subtype.ext (hq.trans (transferRank_exact S t ht).symm)
        refine arrowClassification_from_padded p A F put (Z ∘ G) (mZ.comp mG)
          (fun x y=>(hEq x y).trans (hZe (G x) (mem_range_self x) (G y) (mem_range_self y)))
          (fun x y=>hZi (G x) (mem_range_self x) (G y) (mem_range_self y)) ?_
        intro _
        have hγ : (put q).1=arrowGamma p A := by rw [hq',put_reads,hVal]
        refine ⟨put q,hγ,fun i n=>(schema' i n).map
          (fun b=>(⟨put b.1,put.strictMono b.2⟩ : Before (put q))),?_⟩
        have hPush := arrowPad_paths_present put q schema' hPaths
        rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
        exact hPush _ ⟨_,⟨G x,rfl⟩,rfl⟩
      · obtain ⟨Z,mZ,_,hZe,hZi⟩ := comp.incomparable_compression_if_nonempty hS
        refine arrowClassification_from_padded p A F put (Z ∘ G) (mZ.comp mG)
          (fun x y=>(hEq x y).trans (hZe (G x) (mem_range_self x) (G y) (mem_range_self y)))
          (fun x y=>hZi (G x) (mem_range_self x) (G y) (mem_range_self y)) ?_
        intro _
        let beta : Rank (arrowHeight p (a-cut)) :=
          ⟨arrowGamma p A,arrowGamma_lt_height p A (by omega) he⟩
        have hf : beta∉range put := by
          rintro ⟨r,hr⟩
          exact hSkip (keep.symm (e.symm r)) (congrArg Subtype.val hr)
        exact ⟨beta,rfl,fun _ _=>none,arrowPad_paths_blank put beta hf (range (Z ∘ G))⟩
    · obtain ⟨Z,mZ,_,hZe,hZi⟩ := comp.incomparable_compression_if_nonempty hS
      exact arrowClassification_from_padded p A F put (Z ∘ G) (mZ.comp mG)
        (fun x y=>(hEq x y).trans (hZe (G x) (mem_range_self x) (G y) (mem_range_self y)))
        (fun x y=>hZi (G x) (mem_range_self x) (G y) (mem_range_self y)) (fun h=>False.elim (he h))
  · have hs : S=∅ := not_nonempty_iff_eq_empty.mp hS
    obtain ⟨g,mg,ge⟩ := comp.smooth_if_empty hs
    exact arrowClassification_from_smooth p A F (by omega) hPos (g ∘ G) (mg.comp mG)
      (fun x y=>(hEq x y).trans (ge (G x) (mem_range_self x) (G y) (mem_range_self y)))

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.jointArrow_classification_of_fixed_prefix_test
