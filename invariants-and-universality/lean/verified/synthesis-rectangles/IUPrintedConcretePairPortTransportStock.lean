import IUPrintedConcretePairOwnerReadbackStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem NodeChart.physicalParent_eq_of_unaddressed {a : Ordinal.{u}} {r : Rank a}
    (N : NodeChart r) (h : N.parent=none) (v w : N.physicalParent) : v=w := by
  cases N with
  | plain => exact @Subsingleton.elim Unit inferInstance v w
  | first _ => exact @Subsingleton.elim Unit inferInstance v w
  | later _ _ _ _ => simp [NodeChart.parent] at h

theorem printedNormalize_Parent_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (F : RawReindexing (printedDiagramSpec S)) (b : Bool)
    (p : Option (ParentSpec r)) (hp : parentSpec ((printedDiagramSpec S).shape r)=p)
    (w : (scheduleNode S r).physicalParent) (i : ℕ) :
    (actualPairRankPosition S P k r b (F.perm r i)).1=w ↔
      printedHasParent (D:=printedDiagramSpec S) p
        (printedMotionParent F.inverse p ((scheduleNode S r).physicalParentCode w)) i := by
  cases p with
  | none =>
    have hn := hp
    rw [(printedDiagramAddressData S).nodeParent] at hn
    exact ⟨fun _=>trivial,fun _=>(scheduleNode S r).physicalParent_eq_of_unaddressed hn _ _⟩
  | some q =>
    change _ ↔ q.parent i=(F.perm q.rank.1).symm ((scheduleNode S r).physicalParentCode w)
    rw [Equiv.eq_symm_apply]
    have E := actualPairRankPosition_parent S P k r b q hp (F.perm r i)
    rw [F.parent r q hp] at E
    exact ⟨fun h=>E.symm.trans (congrArg (scheduleNode S r).physicalParentCode h),
      fun h=>(scheduleNode S r).physicalParentCode.injective (E.trans h)⟩

theorem printedNormalize_bit_at_image {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S)) (z : Bool→Diagram (printedDiagramSpec S))
    (b : Bool) (r s : Rank a) (h : r.1+1=s.1) (i j : ℕ) :
    occurrenceReadRaw P S k (fun b=>(F b).map (z b))
       (.bit b r s h ((F b).perm s i) ((F b).perm r j))=
      occurrenceReadRaw P S k z (.bit b r s h i j) :=
  congrArg (fun b : PrintedPairFibre=>b.2.2)
    (P.normalizedOccurrenceRead_reindex S k z F (.bit b r s h i j))

namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a→List ℕ→PrintedRestrictionCode→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem original_prior_at_same_position
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (r : Rank a) (hr : r.1<k.1) (i : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q T
    vertexEq (printedDiagramSpec S) (C x) (C y) r
      ((F false).perm r |>.symm i) ((F true).perm r |>.symm i) := by
  obtain ⟨M,hM⟩ := R.prior
  have H := hM r hr ((F false).perm r |>.symm i)
  rw [Equiv.apply_symm_apply] at H
  exact (M.matchesValue r hr _ _).mpr (((F true).perm r).injective
    ((Equiv.apply_symm_apply _ _).trans H))

theorem privateLetter
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (b : Bool) (h : P.privatePart b=true) :
    ∃ d : PrintedAlphabetName (printedDiagramSpec S) k,
      d∉PrintedSharedNamesLeft (printedDiagramSpec S) (if b then y else x) (if b then x else y) k := by
  rw [R.privateExact] at h
  cases b <;> exact of_decide_eq_true h

theorem splitCommon_sharedWord
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (b : Bool) (i : ℕ) (h : P.splitCommonRaw S k b i) :
    ∀ d∈(renderedPrintedOutput S hc E (if b then y else x) k ((F b).perm k |>.symm i)).word,
      d∈PrintedSharedNamesLeft (printedDiagramSpec S) (if b then y else x) (if b then x else y) k := by
  obtain ⟨j,hJ⟩ := P.splitCommon_has_other_slot S k b i h
  let D := printedDiagramSpec S
  cases b
  · have hV := (R.splitOwner i j ((P.vertexOwner_atSplit_cross S k i j).mp hJ).1).mp hJ
    have H := (printedCorpusRankInterface_of_trials S hc tag E Q T hT k x y hP).readback _ _ hV
    intro d hd
    obtain ⟨e,_,he⟩ := printedForall₂_exists_left H.2 d hd
    exact ⟨e,he⟩
  · have hV := (R.splitOwner j i ((P.vertexOwner_atSplit_cross S k j i).mp hJ.symm).1).mp hJ.symm
    have H := (printedCorpusRankInterface_of_trials S hc tag E Q T hT k x y hP).readback _ _ hV
    intro d hd
    have HH := List.Forall₂.flip H.2
    obtain ⟨e,_,he⟩ := printedForall₂_exists_left HH d hd
    exact ⟨e,alphabetNameEq_symm D L hc he⟩


theorem splitCommon_of_sharedWord
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (b : Bool) (i : ℕ)
    (hW : ∀ d∈(renderedPrintedOutput S hc E (if b then y else x) k ((F b).perm k |>.symm i)).word,
      d∈PrintedSharedNamesLeft (printedDiagramSpec S) (if b then y else x) (if b then x else y) k) :
    P.splitCommonRaw S k b i := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z := fun b : Bool=>if b then y else x
  let u := ((F b).perm k).symm i
  let w := (actualPairRankPosition S P k k b i).1
  let p := parentSpec (D.shape k)
  let a₀ := printedMotionParent (F b).inverse p ((scheduleNode S k).physicalParentCode w)
  let a₁ := printedMotionParent (F (!b)).inverse p ((scheduleNode S k).physicalParentCode w)
  have hp₀ : printedHasParent (D:=D) p a₀ u :=
    (printedNormalize_Parent_iff S P k k (F b) b p rfl w u).mp (by simp [u,w])
  have hP' : Prefix D k.1 (z b) (z (!b)) := by
    cases b
    · exact hP
    · exact (prefixEquivalence L hc D k.1).symm hP
  have hParent (q : ParentSpec k) (hq : p=some q) :
      vertexEq D (C (z b)) (C (z (!b))) q.rank.1 a₀ a₁ := by
    let w₀ := (scheduleNode S k).physicalParentCode w
    have E₀ : a₀=((F b).perm q.rank.1).symm w₀ := by simp [a₀,hq,printedMotionParent,RawReindexing.inverse,w₀]
    have E₁ : a₁=((F (!b)).perm q.rank.1).symm w₀ := by simp [a₁,hq,printedMotionParent,RawReindexing.inverse,w₀]
    rw [E₀,E₁]
    have H := R.original_prior_at_same_position q.rank.1 q.rank.2 w₀
    cases b
    · exact H
    · exact (readsFullVertex L hc D q.rank.1).equivalence.symm
        (show VertexComparison D id q.rank.1
          (C x,((F false).perm q.rank.1).symm w₀) (C y,((F true).perm q.rank.1).symm w₀) from H)
  have hWt : ∀ e∈(renderedPrintedOutput S hc E (z b) k u).word,
      e∈PrintedSharedNamesLeft D (z b) (z (!b)) k := by
    cases b <;> exact hW
  have hMate : ∃ j, printedHasParent (D:=D) p a₁ j ∧ vertexEq D (C (z b)) (C (z (!b))) k u j := by
    cases e : D.shape k with
    | base h =>
      obtain ⟨j,hj⟩ := (printedBottomSlot_common_iff_word S hc tag E Q T k h e (z b) (z (!b)) u).mpr hWt
      exact ⟨j,by rw [show p=none by simp [p,e,parentSpec]]; trivial,hj⟩
    | limit h _ _ =>
      obtain ⟨j,hj⟩ := (printedLimitSlot_common_iff_word S hc tag E Q T hT k h (z b) (z (!b)) hP' u).mpr hWt
      exact ⟨j,by rw [show p=none by simp [p,e,parentSpec]]; trivial,hj⟩
    | successor s hs q =>
      have hp : p=q := by simp [p,e,parentSpec]
      have H₀ : printedHasParent (D:=D) q a₀ u := hp ▸ hp₀
      have H₁ (q₁ : ParentSpec k) (hq₁ : q=some q₁) :
          vertexEq D (C (z b)) (C (z (!b))) q₁.rank.1 a₀ a₁ := hParent q₁ (hp.trans hq₁)
      obtain ⟨j,hj,hEq⟩ := (printedSuccessorSlot_common_iff_word_at_paired_parent
        S hc tag E Q T hT k s.1 hs s.2 q e (z b) (z (!b)) hP' u a₀ a₁ H₀ H₁).mpr hWt
      exact ⟨j,hp.symm ▸ hj,hEq⟩
  obtain ⟨j,hJ,hEq⟩ := hMate
  let j' := (F (!b)).perm k j
  have hj' : (actualPairRankPosition S P k k (!b) j').1=w :=
    (printedNormalize_Parent_iff S P k k (F (!b)) (!b) p rfl w j).mpr hJ
  have Hj : ((F (!b)).perm k).symm j'=j := Equiv.symm_apply_apply _ _
  cases b with
  | false =>
    have hOwn := (R.splitOwner i j' hj'.symm).mpr (Hj.symm ▸ hEq)
    obtain ⟨n,hn,_⟩ := (splitChildOwner_shared _ _).mp ((P.vertexOwner_atSplit_cross S k _ _).mp hOwn).2
    exact ⟨n,hn⟩
  | true =>
    have hEq' : vertexEq D (C x) (C y) k j u :=
      (readsFullVertex L hc D k).equivalence.symm
        (show VertexComparison D id k (C y,u) (C x,j) from hEq)
    have hOwn := (R.splitOwner j' i hj').mpr (Hj.symm ▸ hEq')
    obtain ⟨n,_,hn⟩ := (splitChildOwner_shared _ _).mp ((P.vertexOwner_atSplit_cross S k _ _).mp hOwn).2
    exact ⟨n,hn⟩


end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.splitCommon_sharedWord
#print axioms InvariantsUniversality.Chapter4.Interval.printedNormalize_Parent_iff
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.splitCommon_of_sharedWord
