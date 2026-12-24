import IUPrintedConcreteFirstKindTransportStock
import IUPrintedCorpusOrdinaryUpperShapesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

theorem printedOneSideClassKey_univ_injective {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) :
    Injective (printedOneSideClassKey S hc E r s hs hlt p h x univ) := by
  intro i j he
  by_contra hn
  obtain ⟨W,_,_,hW⟩ := printedUpperPorts_prepare_after_prefix S hc E s r hs hlt p h x [] []
    [i,j] (by simp [hn])
  have H := congrFun he (⟨W.map (E.read s),fun _ _=>mem_univ _⟩ :
    PrintedOneSideTestWords (printedDiagramSpec S) s univ)
  simp only [List.nil_append,List.map_cons,List.map_nil,List.nodup_cons,List.mem_singleton] at hW
  exact hW.1 H

namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a→List ℕ→PrintedRestrictionCode→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem allNames_shared_on_singleton
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (b : Bool) (hb : P.privatePart b=false) :
    ∀ d : PrintedAlphabetName (printedDiagramSpec S) k,
      d∈PrintedSharedNamesLeft (printedDiagramSpec S) (if b then y else x) (if b then x else y) k := by
  rw [R.privateExact] at hb
  intro d
  by_contra hn
  have h : printedPhysicalSplitPrivate (printedDiagramSpec S) x y k b=true := by
    cases b <;> exact decide_eq_true ⟨d,hn⟩
  exact Bool.false_ne_true (hb.symm.trans h)

theorem noExtra_nextShared_eq_univ
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (b : Bool) (hb : P.privatePart b=false) (he : P.extra b=false) :
    printedSideNextShared (printedDiagramSpec S) r k hr.symm hlt p h x y b=univ := by
  let D := printedDiagramSpec S
  let z (b : Bool) := if b then y else x
  let w := (scheduleNode S r).parentSlot 0
  let w' := (scheduleNode S r).physicalParentCode w
  let p₀ := printedMotionParent (F b).inverse p w'
  let p₁ := printedMotionParent (F (!b)).inverse p w'
  apply eq_univ_of_forall
  intro e
  by_contra hNo
  have hNo' : e∉PrintedNextSharedNamesLeft D r k hr.symm hlt p h (z b) (if b then x else y) := by
    cases b <;> exact hNo
  obtain ⟨i,hi,hBad⟩ := (printedSharedClass_singleton_oneSided_at_parent_iff S hc E r k hr.symm hlt p h
    (z b) (if b then x else y) p₀ p₁ (R.pairedCatalogueParent_of_normalized hT gap hP r hr hlt p h w b)
    (R.allNames_shared_on_singleton b hb)).mpr ⟨e,hNo'⟩
  let i' := (F b).perm r i
  have hp : parentSpec (D.shape r)=p := by rw [h]; rfl
  have hI : (actualPairRankPosition S P k r b i').1=w :=
    (printedNormalize_Parent_iff S P k r (F b) b p hp w i).mpr hi
  have hM := R.firstClass_twoSided_iff_original_keys r hr hlt p h w b i' hI
  have hM' : (P.classDigitRaw S k r hr b i').1.1≠.twoSided := by
    intro he
    apply hBad
    have H := hM.mp he
    have H' : ((F b).perm r).symm i'=i := Equiv.symm_apply_apply _ _
    rw [H'] at H
    exact H
  have ho := (P.classDigitRaw S k r hr b i').1.2.1
  have hInc := (P.classDigitRaw S k r hr b i').1.2.2
  have hOnly : (P.classDigitRaw S k r hr b i').1.1=(if b then .rightOnly else .leftOnly) := by
    generalize (P.classDigitRaw S k r hr b i').1.1=c at hInc hM' ⊢
    cases b <;> cases c <;> simp_all [SplitClassKind.incident]
  exact Bool.false_ne_true (he.symm.trans ((P.extra_exact b).mpr ⟨hb,hOnly ▸ ho⟩))

theorem extraOwner_iff_original_key
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (gap : PrintedWidthTwo (L:=L) a)
    (r s : Rank a) (hr : r.1=k.1+2) (hs : s.1=k.1+1) (hlt : k.1<s.1) (p : Option (ParentSpec s))
    (h : (printedDiagramSpec S).shape s=.successor ⟨k,hlt⟩ hs.symm p)
    (hts : s.1+1=r.1) (htl : s.1<r.1) (p' : Option (ParentSpec r))
    (h' : (printedDiagramSpec S).shape r=.successor ⟨s,htl⟩ hts p')
    (b : Bool) (hb : P.extra b=true) (i j : ℕ) :
    let D := printedDiagramSpec S
    let H := printedSideNextShared D s k hs.symm hlt p h x y b
    P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j ↔
      printedOneSideClassKey S hc E r s hts htl p' h' (if b then y else x) H ((F b).perm r |>.symm i)=
      printedOneSideClassKey S hc E r s hts htl p' h' (if b then y else x) H ((F b).perm r |>.symm j) := by
  obtain ⟨s₀,hs₀,hlt₀,p₀,h₀,htr₀,htl₀,p₀',h₀',H⟩ := R.extraOwner r hr b hb
  have es : s₀=s := Subtype.ext (hs₀.trans hs.symm)
  subst s₀
  have ep : p₀=p := congrArg parentSpec (h₀.symm.trans h)
  have ep' : p₀'=p' := congrArg parentSpec (h₀'.symm.trans h')
  subst p₀
  subst p₀'
  dsimp only
  constructor
  · intro he
    exact (H i j ((scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst he))).mp he
  · intro he
    apply (H i j ?_).mpr he
    cases p' with
    | none =>
      have hn : (scheduleNode S r).parent=none := by
        have hp : parentSpec ((printedDiagramSpec S).shape r)=none := by rw [h']; rfl
        rw [(printedDiagramAddressData S).nodeParent] at hp
        exact hp
      exact (scheduleNode S r).physicalParent_eq_of_unaddressed hn _ _
    | some q =>
      have hp : parentSpec ((printedDiagramSpec S).shape r)=some q := by rw [h']; rfl
      have hearly : q.rank.1.1<k.1 := printedParent_below_window S gap k r hr.le q
        ((printedDiagramAddressData S).nodeParent r ▸ hp)
      have ht₀ : q.rank.1.1≤s.1 := hearly.le.trans hlt.le
      have hLift (e : PrintedAlphabetName (printedDiagramSpec S) q.rank.1) :
          printedNameLift (printedDiagramSpec S) q.rank.1 e s ht₀∈
            printedSideNextShared (printedDiagramSpec S) s k hs.symm hlt p h x y b := by
        have E' := printedNextShared_alphabet_lift_of_all_lower (printedDiagramSpec S) L hc s k q.rank.1
          hs.symm hlt p h (if b then y else x) (if b then x else y)
          (R.allNames_shared_on_singleton b ((P.extra_exact b).mp hb).1) (hearly.trans hlt) hearly.le e
        cases b <;> exact E'
      have Hq := printedOneSideClass_extra_recovers_parent S hc E r s hts htl q h' (if b then y else x) _
        ht₀ hLift he
      let ii := ((F b).perm r).symm i
      let jj := ((F b).perm r).symm j
      have Ei := actualPairRankPosition_parent S P k r b q hp i
      have Ej := actualPairRankPosition_parent S P k r b q hp j
      apply (scheduleNode S r).physicalParentCode.injective
      rw [Ei,Ej]
      have hI : (F b).perm r ii=i := Equiv.apply_symm_apply _ _
      have hJ : (F b).perm r jj=j := Equiv.apply_symm_apply _ _
      have H := congrArg ((F b).perm q.rank.1) Hq
      have H₁ := (F b).parent r q hp ii
      have H₂ := (F b).parent r q hp jj
      rw [hI] at H₁
      rw [hJ] at H₂
      exact H₁.trans (H.trans H₂.symm)

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOneSideClassKey_univ_injective
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.extraOwner_iff_original_key
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.noExtra_nextShared_eq_univ
