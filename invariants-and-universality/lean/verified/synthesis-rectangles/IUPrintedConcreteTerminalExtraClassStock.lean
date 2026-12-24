import IUPrintedConcretePairPortTransportStock
import IUPrintedCorpusTerminalNewClassDonorsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {k : Rank a} {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

/-- Actual class freshness, not just avoidance of member indices,
for an extra class in the normalized concrete pair. -/
theorem terminal_newExtraClass
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q
      (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hb : P.extra b=true) (w : (scheduleNode S r).physicalParent)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (Used : Finset ℕ) (part : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    ∃ i, (actualPairRankPosition S P k r b i).1=w ∧
      (∀ j∈Used,P.extraClassKey S k r hr b hb i≠P.extraClassKey S k r hr b hb j) ∧
      ∀ z₀∈lower, occurrenceReadRaw P S k z (.bit b q r h i z₀.1)=z₀.2 := by
  let D := printedDiagramSpec S
  let T := fun r l B=>A (printedLookupKey tag r l B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let old := fun b : Bool=>if b then C y else C x
  obtain ⟨s,hs,hlt,p,hShape,hts,htl,p',hTop,hOwners⟩ := R.extraOwner r hr b hb
  have e : s=q := Subtype.ext (hs.trans hq.symm)
  subst s
  let parent := printedMotionParent (F b).inverse p' ((scheduleNode S r).physicalParentCode w)
  let low := lower.map (fun u=>(((F b).perm q).symm u.1,u.2))
  let V := Used.image (fun i=>((F b).perm r).symm i)
  have hLow : (low.map Prod.fst).Nodup := by
    simpa only [low,List.map_map,Function.comp_def] using hLo.map ((F b).perm q).symm.injective
  obtain ⟨i,hi,hFresh,hRead⟩ := printedActualCorpus_terminal_new_extra_class_donor
    S hc tag E Q parts A hA r q hts htl p' hTop (if b then y else x) parent part
    (printedSideNextShared D q k hs.symm hlt p hShape x y b) low V hLow
  let i' := (F b).perm r i
  have hp : parentSpec (D.shape r)=p' := by rw [hTop]; rfl
  have hI : (actualPairRankPosition S P k r b i').1=w :=
    (printedNormalize_Parent_iff S P k r (F b) b p' hp w i).mpr hi
  refine ⟨i',hI,?_,?_⟩
  · intro j hj he
    have hPar := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst he)
    have H := (hOwners i' j hPar).mp he
    have e : ((F b).perm r).symm i'=i := Equiv.symm_apply_apply _ _
    rw [e] at H
    exact hFresh _ (Finset.mem_image_of_mem _ hj) H
  · intro z₀ hz
    have E := hRead (((F b).perm q).symm z₀.1,z₀.2) (List.mem_map_of_mem hz)
    have HB := printedNormalize_bit_at_image S P k F old b q r h i (((F b).perm q).symm z₀.1)
    rw [Equiv.apply_symm_apply] at HB
    apply HB.trans
    rw [occurrenceReadRaw_bit P S k old b r ⟨q,htl⟩ h _ _ p' hTop]
    cases b <;> exact E

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.terminal_newExtraClass
