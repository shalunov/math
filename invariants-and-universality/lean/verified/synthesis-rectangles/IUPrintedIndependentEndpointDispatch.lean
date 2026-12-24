import IUPrintedIndependentRawSeedInterfaces

universe u

namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem FinitePairGraph.scored_of_motion
    (G : FinitePairGraph S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hG : ∀ s r i j,(G.side s).graph r i j → (read C s).perm r i=j)
    (hW : ∀ s q,q∈W s → (∀ t∈q.targetSlots,G.Covers s t) →
      q.targetHolds (readSide (act p C) s)) : G.Scored p W := by
  intro s q hq hC
  refine ((q.reassignSource (G.pick s)).target_after_iff _ (read C s) ?_).mp ?_
  · exact (q.reassignSource_respectsMatch _ _).mpr
      (fun t ht => hG s _ _ _ (G.graph_pick s t (hC t ht)))
  · rw [q.reassignSource_targetHolds,←readSide_act p C s]
    exact hW s q hq hC

theorem ClosedSourceSupport.frozenPath_agrees
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N)
    (s : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i j n m : ℕ)
    (hp : (((A.freeze p N).graphAt C).side s).graph r i j)
    (hq : ∃ l,(((A.freeze p N).graphAt C).side s).graph (scheduleLadder L r hr n).1 l m) :
    prefixRead n (S.words r n) (readPath d s r hr j) =
      prefixRead n (S.words r n) (readPath (act p C) s r hr j) := by
  have hi := A.oldPath_of_freeze p N ⟨s,r,i⟩ hp.1 hr
  let x := A.pathIndex s r hr i hi
  have hTmp : x.tmp C=j := (pathIndex_tmp A C s r hr i hi).trans hp.2
  obtain ⟨l,hL⟩ := hq
  have hn : n≤N := by
    by_contra h
    exact A.freeze_no_laterRank p N hN x n (lt_of_not_ge h)
      ⟨s,(scheduleLadder L r hr n).1,l⟩ hL.1 rfl
  apply prefixRead_eq_of_deeper (S.words r) hn
  have H := hD.2 x
  change prefixRead N (S.words r N) (readPath d x.val.side r hr (x.tmp C)) =
    prefixRead N (S.words r N) (readPath (act p C) x.val.side r hr (x.tmp C)) at H
  have hs (z : IndependentPairData (printedDiagramSpec S) k.1) :
      readPath z x.val.side r hr j=readPath z s r hr j :=
    raw_path_active z r hr s x.val.side j (path_slot_active r s i)
  rw [hTmp,hs,hs] at H
  exact H

theorem ClosedSourceSupport.initial_frozenScored
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N)
    (hBottom : d∈(A.freeze p N).BottomSection p C)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hTruth : ∀ s q,q∈W s→q.targetHolds (readSide d s)) :
    ((A.freeze p N).graphAt C).Scored p W := by
  let G := (A.freeze p N).graphAt C
  apply G.scored_of_motion p C W (fun _ _ _ _ h=>h.2)
  intro s q hq hCovered
  have hT := hTruth s q hq
  cases q with
  | base r hr _ j n v =>
    obtain ⟨i,hi⟩ := hCovered (r,j) (by simp [PrintedRawFiniteRead.targetSlots])
    have hp := hBottom ⟨s,r,i⟩ hi.1 hr
    change readPayload d s r hr ((read C s).perm r i)=
      readPayload (act p C) s r hr ((read C s).perm r i) at hp
    rw [hi.2] at hp
    change readPayload d s r hr j n=v at hT
    change readPayload (act p C) s r hr j n=v
    rwa [←hp]
  | bit q r h _ j _ m v =>
    obtain ⟨i,hi⟩ := hCovered (r,j) (by simp [PrintedRawFiniteRead.targetSlots])
    obtain ⟨l,hl⟩ := hCovered (q,m) (by simp [PrintedRawFiniteRead.targetSlots])
    have hp := hD.1 ⟨⟨s,r,i⟩,hi.1⟩ ⟨⟨s,q,l⟩,hl.1⟩ h rfl
    change rawBit d s q r h ((read C s).perm r i) ((read C s).perm q l)=
      rawBit (act p C) s q r h ((read C s).perm r i) ((read C s).perm q l) at hp
    rw [hi.2,hl.2] at hp
    change rawBit d s q r h j m=v at hT
    change rawBit (act p C) s q r h j m=v
    rwa [←hp]
  | path r hr _ j n _ m =>
    obtain ⟨i,hi⟩ := hCovered (r,j) (by simp [PrintedRawFiniteRead.targetSlots])
    have hn := hCovered ((scheduleLadder L r hr n).1,m) (by simp [PrintedRawFiniteRead.targetSlots])
    have hEq := A.frozenPath_agrees p d C N hN hD s r hr i j n m hi hn
    change prefixRead n (S.words r n) (readPath d s r hr j)=m at hT
    change prefixRead n (S.words r n) (readPath (act p C) s r hr j)=m
    exact hEq.symm.trans hT

theorem independentOldPathSeedsFor
    [Countable (Rank a)] (p : IndependentPairData (printedDiagramSpec S) k.1)
    (gap : PrintedWidthTwo (L:=L) a) (hDistinct : WholeTreePathsDistinct p)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (oU : IsOpen U) (hBottom : FiniteBottomSectionsFor p U) :
    IndependentOldPathSeedsFor p U := by
  intro T C hC
  obtain ⟨A,hA⟩ := exists_closedSourceSupport S k T
  obtain ⟨N,hN⟩ := exists_freezeDepth A p hDistinct (inferInstance : Countable (Rank a)) gap
  obtain ⟨d,hD,hB,hd⟩ := A.frozenNeighborhood_choose p C N U hBottom
  obtain ⟨W,hL,hR,hEnd⟩ := independent_finite_target_tests S k d U oU hd
  have hTruth (s : Bool) (q : PrintedRawFiniteRead L S) (hq : q∈W s) :
      q.targetHolds (readSide d s) := by
    cases s
    · exact hL q hq
    · exact hR q hq
  let G := (A.freeze p N).graphAt C
  let M := readBound W
  let B := A.forceContinuations p d C N M hN hD
  have hSub : B.Includes G := A.continuation_includes p d C N M hN hD
  have hSeed : G.Scored p W := A.initial_frozenScored p d C N hN hD hB W hTruth
  refine ⟨B,d,W,fun e he=>hSub _ _ _ _ ?_,hTruth,hEnd,?_⟩
  · exact ⟨A.freeze_contains_old p N (hA e he),hC e he⟩
  · apply G.score_rungStage B p W hSub hSeed ?_ ?_
      (A.continuation_no_adjacency p d C N M gap hN hD) ?_
    · intro s r hr h
      obtain ⟨x,n,_,rfl⟩ := A.newRank_in_continuation p d C N M hN hD s r h
      obtain ⟨q,hq⟩ := oldPath_rung_successor x n
      exact (ne_of_gt ((show 0≤q from zero_le).trans_lt (lt_add_one q))) (hq.trans hr)
    · intro s r hr h
      obtain ⟨x,n,_,rfl⟩ := A.newRank_in_continuation p d C N M hN hD s r h
      obtain ⟨q,hq⟩ := oldPath_rung_successor x n
      exact hr.succ_ne q hq
    · intro s r hr i j n l m hw src hSrc
      have hn : n≤M := (readDepth_lt W s _ hw).le
      have hValue : prefixRead n (S.words r n) (readPath d s r hr j)=m := hTruth s _ hw
      exact A.oldPathContinuations_match p d C N M hN hD s r hr src j n m hn hSrc hValue

theorem independent_finiteExtensionDensityFor
    [Countable (Rank a)] (p : IndependentPairData (printedDiagramSpec S) k.1)
    (gap : PrintedWidthTwo (L:=L) a) (hDistinct : WholeTreePathsDistinct p)
    (hTrial : OrdinaryTrials S k p)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (oU : IsOpen U) (hBottom : FiniteBottomSectionsFor p U) :
    FiniteExtensionDensityFor p U :=
  independent_finiteExtensionDensityFor_of_oldPaths_trials p U hTrial
    (independentOldPathSeedsFor p gap hDistinct U oU hBottom)

/-- The exact two physical maps into a prescribed residual target.
For this source only the supplied target bank is tested. -/
theorem independent_reindexes_fixed_residual
    [Countable (Rank a)] (p : IndependentPairData (printedDiagramSpec S) k.1)
    (gap : PrintedWidthTwo (L:=L) a) (hDistinct : WholeTreePathsDistinct p)
    (hTrial : OrdinaryTrials S k p)
    (U : ℕ→Set (IndependentPairData (printedDiagramSpec S) k.1))
    (oU : ∀ n,IsOpen (U n)) (hBottom : ∀ n,FiniteBottomSectionsFor p (U n))
    (V : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (hV : (⋂ n,U n)⊆V) :
    ∃ h∈V,∃ e : Bool→RawReindexing (printedDiagramSpec S),
      (∀ r : Rank a,r.1<k.1 → (e false).perm r=(e true).perm r) ∧
      (e false).map p.left=h.left ∧ (e true).map p.right=h.right := by
  obtain ⟨K,_,hKD,hKV⟩ := reindexings_meet_fixed_open_bank p U oU (fun n =>
    independent_finiteExtensionDensityFor p gap hDistinct hTrial (U n) (oU n) (hBottom n)) V hV
  let F : Bool→RawReindexing (printedDiagramSpec S) := fun _=>parentwisePrintedReindex S (fun _ _=>Equiv.refl ℕ)
  have hZ : Nonempty (Space (printedDiagramSpec S) k.1) := ⟨write F (by intro r _h; rfl)⟩
  let _ := hZ
  obtain ⟨c,hc⟩ := hKD.nonempty
  exact ⟨act p c,hKV hc,read c,read_agreesBelow c,(act_left p c).symm,(act_right p c).symm⟩

#print axioms independent_reindexes_fixed_residual

#print axioms independentOldPathSeedsFor
#print axioms independent_finiteExtensionDensityFor

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching
