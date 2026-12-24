import IUPrintedConcreteExactUpperClassKeysStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a→List ℕ→PrintedRestrictionCode→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem firstClass_twoSided_iff_word_on_singleton
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (b : Bool) (hb : P.privatePart b=false) (i : ℕ) :
    (P.classDigitRaw S k r hr b i).1.1=.twoSided ↔
      ∀ e∈(renderedPrintedOutput S hc E (if b then y else x) r ((F b).perm r |>.symm i)).word,
        e∈printedSideNextShared (printedDiagramSpec S) r k hr.symm hlt p h x y b := by
  let D := printedDiagramSpec S
  let w := (actualPairRankPosition S P k r b i).1
  let w' := (scheduleNode S r).physicalParentCode w
  let p₀ := printedMotionParent (F b).inverse p w'
  let p₁ := printedMotionParent (F (!b)).inverse p w'
  let i₀ := ((F b).perm r).symm i
  have hp : parentSpec (D.shape r)=p := by rw [h]; rfl
  have hi : printedHasParent (D:=D) p p₀ i₀ :=
    (printedNormalize_Parent_iff S P k r (F b) b p hp w i₀).mp (by simp [i₀,w])
  have H := printedSharedClass_singleton_twoSided_iff_word S hc E r k hr.symm hlt p h
    (if b then y else x) (if b then x else y) i₀ p₀ p₁ hi
    (R.pairedCatalogueParent_of_normalized hT gap hP r hr hlt p h w b)
    (R.allNames_shared_on_singleton b hb)
  exact (R.firstClass_twoSided_iff_original_keys r hr hlt p h w b i rfl).trans
    (by cases b <;> exact H)

theorem extra_properNextShared
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (b : Bool) (hb : P.extra b=true) :
    ∃ d : PrintedAlphabetName (printedDiagramSpec S) r,
      d∉printedSideNextShared (printedDiagramSpec S) r k hr.symm hlt p h x y b := by
  obtain ⟨hb₀,hOcc⟩ := (P.extra_exact b).mp hb
  let K : ActiveClassKind P.occurs b :=
    ⟨if b then .rightOnly else .leftOnly,hOcc,by cases b <;> rfl⟩
  have hK : K.1≠.twoSided := by cases b <;> simp [K]
  have hm : Nonempty (printedMemberOnSide K.1 (fun s=>!(P.privatePart s)) b) := by
    unfold printedMemberOnSide
    rw [ite_eq_left K.2.2]
    by_cases H : (!(P.privatePart b))=true
    · rw [ite_eq_left H]; exact ⟨()⟩
    · rw [ite_eq_right H]; exact ⟨0⟩
  obtain ⟨member⟩ := hm
  let w := (scheduleNode S r).parentSlot 0
  let cast := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr b))
  let i := (actualPairRankPosition S P k r b).symm (w,cast.symm ⟨K,0,member⟩)
  have Hi : P.classDigitRaw S k r hr b i=⟨K,0,member⟩ := by
    change cast ((actualPairRankPosition S P k r b) i).2=_
    rw [(actualPairRankPosition S P k r b).apply_symm_apply]
    exact cast.apply_symm_apply _
  have H := R.firstClass_twoSided_iff_word_on_singleton hT gap hP r hr hlt p h b hb₀ i
  by_contra hf
  apply hK
  have hh := H.mpr (fun d _=>by by_contra hn; exact hf ⟨d,hn⟩)
  rw [Hi] at hh
  exact hh

theorem firstClass_eq_of_kept_shared_restrictions
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (b : Bool) (i j : ℕ) (hp : (actualPairRankPosition S P k r b i).1=(actualPairRankPosition S P k r b j).1)
    (hKeep : let D := printedDiagramSpec S
      let z := if b then y else x
      let o := if b then x else y
      let Q := printedLiteralRestriction D r k hr.symm hlt p h z
      let M (i : ℕ) := printedLiteralSuccessorFields_at S hc E r k p z ((F b).perm r |>.symm i)
      ∀ U : List (PrintedAlphabetName D k), (∀ e∈U,e∈PrintedSharedNamesLeft D z o k) →
        Q (M i) U=Q (M j) U) :
    P.firstClassKey S k r hr b i=P.firstClassKey S k r hr b j := by
  obtain ⟨p₀,hlt₀,h₀,hh⟩ := R.firstOwner r hr
  have E : p₀=p := congrArg parentSpec (h₀.symm.trans h)
  subst p₀
  apply (hh b b i j hp).mpr
  apply (printedOriginalFirstKey_orient_iff S hc E r k hr.symm hlt p h x y b b b _ _).mpr
  simp only [printedOrientedFirstKey]
  funext W
  refine hKeep W.1.1 (fun e he=>?_ )
  obtain ⟨f,_,hf⟩ := printedForall₂_exists_left W.2 e he
  exact ⟨f,hf⟩

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.firstClass_twoSided_iff_word_on_singleton
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.extra_properNextShared
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.firstClass_eq_of_kept_shared_restrictions
