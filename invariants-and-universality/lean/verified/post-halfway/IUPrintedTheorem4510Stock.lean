import IUPrintedArrowClassificationAssemblyStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open ErasureNames DegreeOrdinal Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 6700000
variable {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X] [StandardBorelSpace X]
variable (M : InstantiatedPrintedIntervalTheorem a) [Countable (Rank a)]
variable (p : ℕ) (hp : 2≤p) (A : DegreeCNF a) (F : X→X→Prop)

local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D

def arrowOneColorTest (R : ArrowRankPartition p A) : Pair→Fin p :=
  arrowCanonicalActualColor M (by omega) R.part

theorem arrow_one_test_necessity (ha : 0<a) (R : ArrowRankPartition p A)
    (h : PrintedPairRestrictionFor M F 1 (arrowOneColorTest M p hp A R)) :
    ArrowRawClassification p A F := by
  obtain ⟨s,G,mG,hEq,hRaw,hLim⟩ := arrow_explicit_test_compresses M F hp R.part h
  let S : Set (Rank a) := {r | R.part r=s}
  change PrintedComparableDifferencesConclusion (range G) S at hRaw
  by_cases hS : S.Nonempty
  · let e := retainedRankIso S
    let _ : Countable (Rank (retainedOrderType S)) := e.symm.injective.countable
    let put : Rank (retainedOrderType S) ↪o Rank (arrowHeight p a) :=
      e.symm.toOrderEmbedding.trans (R.place s)
    have put_reads (r : S) : put (e r)=R.place s r := by
      change R.place s (e.symm (e r))=_
      rw [e.symm_apply_apply]
    by_cases he : arrowExceptional p A
    · rcases R.guard he s with ⟨lam,_,hLimit,hSlam,hCof,hVal⟩|hSkip
      · obtain ⟨Z,q,schema,hq,_,mZ,hPaths,_,hZe,hZi⟩ := (hLim lam hSlam hLimit hCof).realization
        have eq : q=e ⟨lam,hSlam⟩ := Subtype.ext (hq.trans (transferRank_exact S lam hSlam).symm)
        refine arrowClassification_from_padded p A F put (Z ∘ G) (mZ.comp mG)
          (fun x y=>(hEq x y).trans (hZe (G x) (mem_range_self x) (G y) (mem_range_self y)))
          (fun x y=>hZi (G x) (mem_range_self x) (G y) (mem_range_self y)) ?_
        intro _
        have hV : (put q).1=arrowGamma p A := by rw [eq,put_reads,hVal]
        refine ⟨put q,hV,fun k n=>(schema k n).map
          (fun b=> (⟨put b.1,put.strictMono b.2⟩ : Before (put q))),?_⟩
        have hPush := arrowPad_paths_present put q schema hPaths
        intro u hu
        rcases hu with ⟨v,⟨x,rfl⟩,rfl⟩
        exact hPush _ ⟨_,⟨G x,rfl⟩,rfl⟩
      · obtain ⟨Z,mZ,_,hZe,hZi⟩ := hRaw.incomparable_compression_if_nonempty hS
        refine arrowClassification_from_padded p A F put (Z ∘ G) (mZ.comp mG)
          (fun x y=>(hEq x y).trans (hZe (G x) (mem_range_self x) (G y) (mem_range_self y)))
          (fun x y=>hZi (G x) (mem_range_self x) (G y) (mem_range_self y)) ?_
        intro _
        let beta : Rank (arrowHeight p a) := ⟨arrowGamma p A,arrowGamma_lt_height p A (by omega) he⟩
        have hf : beta∉range put := by
          rintro ⟨q,hq⟩
          have hq' : (put q).1=arrowGamma p A := congrArg Subtype.val hq
          exact hSkip (e.symm q) hq'
        exact ⟨beta,rfl,fun _ _=>none,arrowPad_paths_blank put beta hf (range (Z ∘ G))⟩
    · obtain ⟨Z,mZ,_,hZe,hZi⟩ := hRaw.incomparable_compression_if_nonempty hS
      exact arrowClassification_from_padded p A F put (Z ∘ G) (mZ.comp mG)
        (fun x y=>(hEq x y).trans (hZe (G x) (mem_range_self x) (G y) (mem_range_self y)))
        (fun x y=>hZi (G x) (mem_range_self x) (G y) (mem_range_self y)) (fun h=>False.elim (he h))
  · have hs : S=∅ := not_nonempty_iff_eq_empty.mp hS
    obtain ⟨f,mf,hfe⟩ := hRaw.smooth_if_empty hs
    exact arrowClassification_from_smooth p A F (by omega) ha (f ∘ G) (mf.comp mG)
      (fun x y=>(hEq x y).trans (hfe (G x) (mem_range_self x) (G y) (mem_range_self y)))

/-- This tester depends on the source ordinal and palette only, not the target. -/
def printedArrowTestPartition : ArrowRankPartition p A := (arrowRankPartitions p hp A).some

/-- Homogeneous targets of every countable jump, 4.5.10 (tf:arrows).
One explicit invariant symmetric Borel test suffices; the exact
height is the natural-sum minimum and the exceptional limit roster
is given as actual typed paths. -/
theorem printed_homogeneous_targets_4_5_10 [Nonempty X]
    (hF : Equivalence F) (bF : MeasurableSet {z : X×X | F z.1 z.2}) (ha : 0<a) :
    let R := printedArrowTestPartition p hp A
    PrintedPairColoringValid M (arrowOneColorTest M p hp A R) ∧
      ((∀ c : Pair→Fin p,PrintedPairColoringValid M c→PrintedPairRestrictionFor M F 1 c) ↔
        ArrowRawClassification p A F) ∧
      (PrintedPairRestrictionFor M F 1 (arrowOneColorTest M p hp A R) ↔ ArrowRawClassification p A F) := by
  let R := printedArrowTestPartition p hp A
  have hv : PrintedPairColoringValid M (arrowOneColorTest M p hp A R) :=
    arrowCanonicalActualColor_valid M _ R.part
  have hn := arrow_one_test_necessity M p hp A F ha R
  have hs := printed_arrows_sufficient_4_5_10 p A F M hF bF inferInstance ha hp
  exact ⟨hv,⟨fun H=>hn (H _ hv),hs⟩,⟨hn,fun h=>hs h _ hv⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printed_homogeneous_targets_4_5_10
