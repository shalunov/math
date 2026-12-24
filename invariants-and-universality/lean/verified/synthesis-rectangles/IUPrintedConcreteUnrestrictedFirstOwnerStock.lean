import IUPrintedConcreteFirstKindTransportStock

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


theorem printedSharedClass_same_side_parent
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r k : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (q : ParentSpec r)
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm (some q))
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (hq : q.rank.1.1<k.1) (i j : ℕ)
    (e : printedSharedClassKeyLeft S hc E r k hr.symm hlt (some q) h x y i =
      printedSharedClassKeyLeft S hc E r k hr.symm hlt (some q) h x y j) :
    q.parent i=q.parent j := by
  let D := printedDiagramSpec S
  let B := PrintedSharedNamesLeft D x y k
  have hLift (v : PrintedAlphabetName D q.rank.1) : printedNameLift D q.rank.1 v k hq.le∈B := by
    obtain ⟨w,hw⟩ := printedNameCounterpart_below_prefix D hP hq v
    exact ⟨printedNameLift D q.rank.1 w k hq.le,
      (printedNameLift_preserves_reflects D x y q.rank.1 k hq.le v w).mpr hw⟩
  apply printedOneSideClass_extra_recovers_parent S hc E r k hr.symm hlt q h x B hq.le hLift
  funext U
  obtain ⟨V,hV⟩ := printedSharedNamesLeft_word_mate D x y k U.1 U.2
  exact congrFun e (⟨(U.1,V),hV⟩ : PrintedPairedFiniteWord D x y k)

private theorem noParentSubsingleton {a : Ordinal.{u}} {r : Rank a}
    (N : NodeChart r) (h : N.parent = none) : Subsingleton N.physicalParent := by
  cases N with
  | plain => exact inferInstanceAs (Subsingleton Unit)
  | first _ => exact inferInstanceAs (Subsingleton Unit)
  | later _ _ _ _ => simp [NodeChart.parent] at h

theorem unrestricted_firstOwner
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p) (b c : Bool) (i j : ℕ) :
    P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j ↔
      printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
      printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j) := by
  let D := printedDiagramSpec S
  obtain ⟨p₀,hlt₀,h₀,hOwners⟩ := R.firstOwner r hr
  have ep : p₀=p := congrArg parentSpec (h₀.symm.trans h)
  subst p₀
  constructor
  · intro H
    exact (hOwners b c i j ((scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst H))).mp H
  · intro H
    apply (hOwners b c i j ?_).mpr H
    cases p with
    | none =>
      have hp : parentSpec (D.shape r)=none := by rw [h]; rfl
      have hp' : (scheduleNode S r).parent=none :=
        ((printedDiagramAddressData S).nodeParent r).symm.trans hp
      exact @Subsingleton.elim _ (noParentSubsingleton (scheduleNode S r) hp') _ _
    | some q =>
      have hq' : parentSpec (D.shape r)=some q := by rw [h]; rfl
      have hp : (scheduleNode S r).parent=some q :=
        ((printedDiagramAddressData S).nodeParent r).symm.trans hq'
      have hprior := printedParent_below_window S gap k r (windowFirst_le_second k r hr) q hp
      let w (b : Bool) (i : ℕ) := (scheduleNode S r).physicalParentCode ((actualPairRankPosition S P k r b i).1)
      have hww (b : Bool) (i : ℕ) :
          q.parent (((F b).perm r).symm i)=((F b).perm q.rank.1).symm (w b i) :=
        by
          apply ((F b).perm q.rank.1).injective
          rw [Equiv.apply_symm_apply]
          change _=(scheduleNode S r).physicalParentCode ((actualPairRankPosition S P k r b i).1)
          rw [actualPairRankPosition_parent S P k r b q hq']
          simpa only [Equiv.apply_symm_apply] using
            ((F b).parent r q hq' (((F b).perm r).symm i)).symm
      have hMatch (w₀ : ℕ) := (printedCorpusRankInterface_of_trials S hc tag E Q T hT q.rank.1 x y
        (fun l hl=>hP l (hl.trans hprior))).readback _ _ (R.original_prior_at_same_position q.rank.1 hprior w₀)
      have hPr' : Prefix D k.1 y x := (prefixEquivalence L hc D k.1).symm hP
      apply (scheduleNode S r).physicalParentCode.injective
      change w b i=w c j
      cases b <;> cases c
      · have G := printedSharedClass_same_side_parent S hc E r k hr hlt q h x y hP hprior _ _ H
        rw [hww false i,hww false j] at G
        exact ((F false).perm q.rank.1).symm.injective G
      · have HM := hMatch (w false i)
        rw [←hww false i] at HM
        have G := printedSharedClass_compares_only_mated_address_parents S hc E r k hr.symm hlt q h x y hP hprior
          _ _ _ HM H
        rw [hww true j] at G
        exact ((F true).perm q.rank.1).symm.injective G.symm
      · have HM := hMatch (w false j)
        rw [←hww false j] at HM
        have G := printedSharedClass_compares_only_mated_address_parents S hc E r k hr.symm hlt q h x y hP hprior
          _ _ _ HM H.symm
        rw [hww true i] at G
        exact ((F true).perm q.rank.1).symm.injective G
      · have H' := (printedOriginalFirstKey_orient_iff S hc E r k hr.symm hlt (some q) h x y true true true _ _).mp H
        have G := printedSharedClass_same_side_parent S hc E r k hr hlt q h y x hPr' hprior _ _ H'
        rw [hww true i,hww true j] at G
        exact ((F true).perm q.rank.1).symm.injective G

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.unrestricted_firstOwner
