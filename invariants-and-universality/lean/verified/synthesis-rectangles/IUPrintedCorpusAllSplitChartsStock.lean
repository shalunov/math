import IUPrintedCorpusTerminalChartStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedClassKinds_equal_of_matching_profile {V W : Bool→Type v} {K : Type w}
    (key : ∀ b,V b→K) (key' : ∀ b,W b→K)
    (h : ∀ b (z : V b), ∃ z' : W b,
      (∃ w : V (!b), key (!b) w=key b z) ↔ (∃ w : W (!b), key' (!b) w=key' b z'))
    (k : SplitClassKind) (hk : PrintedClassesOccur key k) :
    PrintedClassesOccur key' k := by
  obtain ⟨c⟩ := hk
  let b := k.incident true
  have hb : k.incident b=true := by cases k <;> rfl
  obtain ⟨z,hz⟩ := (c.2 b).mpr hb
  obtain ⟨z',hz'⟩ := h b z
  refine ⟨⟨key' b z',?_⟩⟩
  have bo (b d : Bool) (h : d≠b) : d= !b := by cases b <;> cases d <;> simp_all
  intro d
  by_cases hd : d=b
  · subst d
    exact ⟨fun _=>hb,fun _=>⟨z',rfl⟩⟩
  · rw [bo b d hd]
    exact hz'.symm.trans (by rw [hz]; exact c.2 (!b))

theorem printedPhysicalFirstSuccessorRoster_kind_independent_of_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ p₁ q₁ : ℕ)
    (hOld : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hNew : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) =
      PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₁ q₁) := by
  let D := printedDiagramSpec S
  let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
  let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
  let V := PrintedPhysicalClassSlots (D:=D) p
  let key (l c : ℕ) := printedPhysicalClassKey S hc E r s hs hlt p h x y l c
  have leftE (l c i : ℕ) (v : V l c false) (he : v.1=i) :
      (∃ w : V l c true, key l c true w=key l c false v) ↔
      ∃ j, printedHasParent (D:=D) p c j ∧ X i=Y j := by
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w.1,w.2,(congrArg X he).symm.trans hw.symm⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨⟨j,hj⟩,hx.symm.trans (congrArg X he).symm⟩
  have rightE (l c i : ℕ) (v : V l c true) (he : v.1=i) :
      (∃ w : V l c false, key l c false w=key l c true v) ↔
      ∃ j, printedHasParent (D:=D) p l j ∧ X j=Y i := by
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w.1,w.2,hw.trans (congrArg Y he)⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨⟨j,hj⟩,hx.trans (congrArg Y he).symm⟩
  have step (p₀ q₀ p₁ q₁ : ℕ)
      (h₀ : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
      (h₁ : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁)
      (b : Bool) (z : V p₀ q₀ b) :
      ∃ z' : V p₁ q₁ b, (∃ w : V p₀ q₀ (!b), key p₀ q₀ (!b) w=key p₀ q₀ b z) ↔
        (∃ w : V p₁ q₁ (!b), key p₁ q₁ (!b) w=key p₁ q₁ b z') := by
    cases b
    · obtain ⟨i,hi,hBody,hIncidence⟩ := printedSharedClass_retune_same_incidence S hc E r s hs hlt p h x y z.1 p₀ q₀ p₁ q₁ 0 z.2 h₀ h₁
      exact ⟨⟨i,hi⟩,(leftE p₀ q₀ z.1 z rfl).trans
        (hIncidence.trans (leftE p₁ q₁ i ⟨i,hi⟩ rfl).symm)⟩
    · obtain ⟨i,hi,hIncidence⟩ := printedSharedClass_right_infinitely_many_same_kind S hc E r s hs hlt p h x y z.1 p₀ q₀ p₁ q₁ z.2 h₀ h₁
      exact ⟨⟨i 0,(hIncidence 0).1⟩,(rightE p₀ q₀ z.1 z rfl).trans
        (((hIncidence 0).2).trans (rightE p₁ q₁ (i 0) ⟨i 0,(hIncidence 0).1⟩ rfl).symm)⟩
  exact funext (fun k=>propext
    ⟨printedClassKinds_equal_of_matching_profile (key p₀ q₀) (key p₁ q₁) (step p₀ q₀ p₁ q₁ hOld hNew) k,
     printedClassKinds_equal_of_matching_profile (key p₁ q₁) (key p₀ q₀) (step p₁ q₁ p₀ q₀ hNew hOld) k⟩)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalFirstSuccessorRoster_kind_independent_of_parent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedPhysicalClassSingleton_eq_complement {a : Ordinal.{u}}
    (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (x y : Diagram D) (s : Rank a) :
    printedPhysicalClassSingleton D x y s=(fun b=> !(printedPhysicalSplitPrivate D x y s b)) := by
  funext b
  have h (P : PrintedAlphabetName D s→Prop) :
      decide (∀ e, P e)= !(decide (∃ e,¬P e)) := by
    by_cases hAll : ∀ e, P e
    · have hNone : ¬∃ e,¬P e := fun ⟨e,he⟩=>he (hAll e)
      simp [hAll,hNone]
    · have hSome := not_forall.mp hAll
      simp [hAll,hSome]
  cases b
  · exact h _
  · have he : (∀ e : PrintedAlphabetName D s,e∈PrintedSharedNamesRight D x y s) =
        (∀ e : PrintedAlphabetName D s,e∈PrintedSharedNamesLeft D y x s) := by
      exact propext (forall_congr' (fun e=>(printedSharedNamesLeft_swap_iff D L hc x y s e).symm))
    change decide (∀ e : PrintedAlphabetName D s,e∈PrintedSharedNamesRight D x y s)=
      !(decide (∃ e : PrintedAlphabetName D s,e∉PrintedSharedNamesLeft D y x s))
    rw [he]
    exact h _

/-- This is the old physical index underlying a slot in the left
tower or in the prefix-normalized right tower. -/
def printedUnnormalizeIndex {a : Ordinal.{u}} {D : DiagramSpec a} (N : RawReindexing D)
    (r : Rank a) : Bool→ℕ→ℕ
  | false,i => i
  | true,i => (N.perm r).symm i

def printedOriginalFirstKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) :
    Bool→ℕ→PrintedPairedFiniteWord (printedDiagramSpec S) x y s→PrintedRestrictionCode
  | false,i => printedSharedClassKeyLeft S hc E r s hs hlt p h x y i
  | true,i => printedSharedClassKeyRight S hc E r s hs hlt p h x y i

structure PrintedPhysicalFirstLocal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (N : RawReindexing (printedDiagramSpec S))
    (par : (scheduleNode S r).physicalParent) (occurs : SplitClassKind→Prop) where
  slots : ∀ b, FirstSuccessorChildDigit occurs (fun b=> !(printedPhysicalSplitPrivate (printedDiagramSpec S) x y s b)) b ≃
    {i : ℕ // (scheduleNode S r).parentSlot i=par}
  key_iff : ∀ b c u v,
    printedOriginalFirstKey S hc E r s hs hlt p h x y b (printedUnnormalizeIndex N r b (slots b u).1)=
      printedOriginalFirstKey S hc E r s hs hlt p h x y c (printedUnnormalizeIndex N r c (slots c v).1) ↔
      firstSuccessorClassOwner u=firstSuccessorClassOwner v

theorem printedFirstChildDigit_cast_owner {o o' : SplitClassKind→Prop} {b b' : Bool→Bool}
    (ho : o=o') (hb : b=b') (s : Bool) (x : FirstSuccessorChildDigit o b s) :
    firstSuccessorClassOwner
      ((Equiv.cast (congrArg₂ (fun k c=>FirstSuccessorChildDigit k c s) ho hb)) x)=
      firstSuccessorClassOwner x := by
  cases ho
  cases hb
  rfl

set_option maxHeartbeats 1500000 in
def printedPhysicalFirstLocal_from_roster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (N : RawReindexing (printedDiagramSpec S))
    (par : (scheduleNode S r).physicalParent) (q₀ : ℕ)
    (hN : printedMotionParent N p q₀=(scheduleNode S r).physicalParentCode par)
    (hP : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y ((scheduleNode S r).physicalParentCode par) q₀)
    (occurs : SplitClassKind→Prop)
    (hOccurs : occurs=PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y
      ((scheduleNode S r).physicalParentCode par) q₀)) :
    PrintedPhysicalFirstLocal S hc E r s hs hlt p h x y N par occurs := by
  let D := printedDiagramSpec S
  let code := (scheduleNode S r).physicalParentCode par
  let pick := printedPhysicalClassKey S hc E r s hs hlt p h x y code q₀
  let single := printedPhysicalClassSingleton D x y s
  let pv := fun b=> !(printedPhysicalSplitPrivate D x y s b)
  let e := printedPhysicalFirstSuccessorRoster S hc E r s hs hlt p h x y code q₀ hP
  have hSingle : single=pv := printedPhysicalClassSingleton_eq_complement D L hc x y s
  have hp : parentSpec (D.shape r)=p := by rw [h]; rfl
  let f := printedNodeChildFibre S r p hp par
  let cast := Equiv.subtypeEquivRight
    (fun i : ℕ => show printedHasParent (D:=D) p (printedMotionParent N p q₀) i ↔
      printedHasParent (D:=D) p code i from by rw [hN])
  let move := (printedMotionParentFibre N r p hp q₀).trans cast
  let d (b : Bool) : FirstSuccessorChildDigit occurs pv b≃FirstSuccessorChildDigit (PrintedClassesOccur pick) single b :=
    Equiv.cast (congrArg₂ (fun k c=>FirstSuccessorChildDigit k c b) hOccurs hSingle.symm)
  have hOwn (b : Bool) (u : FirstSuccessorChildDigit occurs pv b) :
      firstSuccessorClassOwner (d b u)=firstSuccessorClassOwner u :=
    printedFirstChildDigit_cast_owner hOccurs hSingle.symm b u
  let slot (b : Bool) : FirstSuccessorChildDigit occurs pv b ≃ {i : ℕ // (scheduleNode S r).parentSlot i=par} :=
    match b with
    | false => (d false).trans ((e.equiv false).trans f)
    | true => (d true).trans ((e.equiv true).trans (move.trans f))
  have hOld (b : Bool) (u : FirstSuccessorChildDigit occurs pv b) :
      printedOriginalFirstKey S hc E r s hs hlt p h x y b (printedUnnormalizeIndex N r b (slot b u).1)=
      pick b (e.read b (d b u)) := by
    cases b
    · rfl
    · change printedSharedClassKeyRight S hc E r s hs hlt p h x y
          ((N.perm r).symm (N.perm r (e.read true (d true u)).1)) =
        printedSharedClassKeyRight S hc E r s hs hlt p h x y (e.read true (d true u)).1
      rw [Equiv.symm_apply_apply]
  refine ⟨slot,fun b c u v=>?_⟩
  change printedOriginalFirstKey S hc E r s hs hlt p h x y b (printedUnnormalizeIndex N r b (slot b u).1)=
    printedOriginalFirstKey S hc E r s hs hlt p h x y c (printedUnnormalizeIndex N r c (slot c v).1) ↔ _
  rw [hOld b u,hOld c v,e.read_owner_iff b c (d b u) (d c v),hOwn b u,hOwn c v]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalFirstLocal_from_roster

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedPhysicalFirstLocal_exact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hPast : Prefix (printedDiagramSpec S) s.1 x y)
    (hParentEarlier : ∀ q, p=some q→q.rank.1.1<s.1)
    (M : PrefixMatching (printedDiagramSpec S) s.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (N : RawReindexing (printedDiagramSpec S))
    (hN : ∀ q (hq : q.1<s.1) i, N.perm q (M.perm q hq i)=i)
    (par : (scheduleNode S r).physicalParent)
    (l₀ c₀ : ℕ) (hRef : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y l₀ c₀) :
    PrintedPhysicalFirstLocal S hc E r s hs hlt p h x y N par
      (PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y l₀ c₀)) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let v := (scheduleNode S r).physicalParentCode par
  let get (q : Option (ParentSpec r)) (e : p=q) : ℕ :=
    match q with
    | none => v
    | some q => M.perm q.rank.1 (hParentEarlier q e) v
  let w := get p rfl
  have hN' : printedMotionParent N p w=v := by
    unfold w get
    cases p
    · rfl
    · apply hN
  have hP : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y v w := by
    apply printedPairedCatalogueParent_of_common_records S hc E r s hs hlt p h x y v w
    intro q hq
    have hLt := hParentEarlier q hq
    have hW : w=M.perm q.rank.1 hLt v := by
      cases hq
      rfl
    have hV : vertexEq D (C x) (C y) q.rank.1 v w := (M.matchesValue q.rank.1 hLt v w).mpr hW
    exact ⟨hLt.le,(printedCorpusRankInterface_of_trials S hc tag E Q T hT q.rank.1 x y
      (fun u hu=>hPast u (hu.trans hLt))).readback v w hV⟩
  exact printedPhysicalFirstLocal_from_roster S hc E r s hs hlt p h x y N par w hN' hP _
    (printedPhysicalFirstSuccessorRoster_kind_independent_of_parent S hc E r s hs hlt p h x y l₀ c₀ v w hRef hP)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalFirstLocal_exact

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedTwoSidedDigit_has_other_member {occurs : SplitClassKind→Prop} {single : Bool→Bool}
    (b : Bool) (u : FirstSuccessorChildDigit occurs single b) (hKind : u.1.1=.twoSided) :
    ∃ v : FirstSuccessorChildDigit occurs single (!b), firstSuccessorClassOwner u=firstSuccessorClassOwner v := by
  have hOccurs : occurs .twoSided := hKind ▸ u.1.2.1
  have hMember : Nonempty (printedMemberOnSide .twoSided single (!b)) := by
    unfold printedMemberOnSide
    simp only [SplitClassKind.incident,ite_true]
    by_cases h : single (!b)
    · simpa [h] using (show Nonempty Unit from ⟨()⟩)
    · simpa [h] using (show Nonempty ℕ from ⟨0⟩)
  obtain ⟨v⟩ := hMember
  exact ⟨⟨⟨.twoSided,hOccurs,rfl⟩,u.2.1,v⟩,Prod.ext hKind rfl⟩

structure PrintedPhysicalExtraLocal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (N : RawReindexing (printedDiagramSpec S)) (b : Bool) (par : (scheduleNode S r).physicalParent) where
  slots : ℕ×ℕ ≃ {i : ℕ // (scheduleNode S r).parentSlot i=par}
  key_iff : ∀ u v,
    printedOneSideClassKey S hc E r s hs hlt p h x H (printedUnnormalizeIndex N r b (slots u).1)=
      printedOneSideClassKey S hc E r s hs hlt p h x H (printedUnnormalizeIndex N r b (slots v).1) ↔ u.1=v.1

def printedPhysicalExtraLocal_exact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v→v∈H→u∈H)
    (hSome : ∃ e : PrintedAlphabetName (printedDiagramSpec S) s,e∉H)
    (N : RawReindexing (printedDiagramSpec S)) (b : Bool) (par : (scheduleNode S r).physicalParent)
    (q₀ : ℕ) (hBefore : b=false→q₀=(scheduleNode S r).physicalParentCode par)
    (hAfter : b=true→printedMotionParent N p q₀=(scheduleNode S r).physicalParentCode par) :
    PrintedPhysicalExtraLocal S hc E r s hs hlt p h x H N b par := by
  let D := printedDiagramSpec S
  let code := (scheduleNode S r).physicalParentCode par
  have hp : parentSpec (D.shape r)=p := by rw [h]; rfl
  let R := printedPhysicalExtraRoster S hc E r s hs hlt p h x H hH hSome q₀
  let V := {i : ℕ // printedHasParent (D:=D) p q₀ i}
  let f := printedNodeChildFibre S r p hp par
  cases b
  · let cast : V≃{i : ℕ // printedHasParent (D:=D) p code i} :=
      Equiv.subtypeEquivRight (fun _=>by rw [hBefore rfl])
    let sl := R.equiv.trans (cast.trans f)
    refine ⟨sl,?_⟩
    intro u v
    exact R.key_iff u v
  · let cast := Equiv.subtypeEquivRight
      (fun i : ℕ => show printedHasParent (D:=D) p (printedMotionParent N p q₀) i ↔
        printedHasParent (D:=D) p code i from by rw [hAfter rfl])
    let move := (printedMotionParentFibre N r p hp q₀).trans cast
    let sl := R.equiv.trans (move.trans f)
    refine ⟨sl,?_⟩
    intro u v
    change printedOneSideClassKey S hc E r s hs hlt p h x H ((N.perm r).symm (N.perm r (R.equiv u).1)) =
      printedOneSideClassKey S hc E r s hs hlt p h x H ((N.perm r).symm (N.perm r (R.equiv v).1)) ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact R.key_iff u v

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalExtraLocal_exact
#print axioms InvariantsUniversality.Chapter4.Interval.printedTwoSidedDigit_has_other_member

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.splitCommon_has_other_slot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (b : Bool) (i : ℕ)
    (h : P.splitCommonRaw S k b i) :
    ∃ j, P.vertexOwner S k k b i=P.vertexOwner S k k (!b) j := by
  obtain ⟨n,hn⟩ := h
  let par := (actualPairRankPosition S P k k b i).1
  let g := actualPairRankPosition S P k k (!b)
  let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k k (!b)=.split (P.privatePart (!b)) from
    by simp [PairWindowSpec.childAt]))
  let w : SplitChildDigit (P.privatePart (!b)) := ⟨Sum.inl n,trivial⟩
  let j := g.symm (par,e.symm w)
  have hPos : g j=(par,e.symm w) := g.apply_symm_apply _
  have hW : P.splitDigitRaw S k (!b) j=w := by
    change e (g j).2=w
    rw [hPos]
    exact e.apply_symm_apply w
  have hOpp : (P.splitDigitRaw S k (!b) j).1=Sum.inl n := congrArg Subtype.val hW
  have hp : (actualPairRankPosition S P k k (!b) j).1 =
      (actualPairRankPosition S P k k b i).1 := congrArg Prod.fst hPos
  refine ⟨j,?_⟩
  cases b
  · exact (P.vertexOwner_atSplit_cross S k i j).mpr
      ⟨hp.symm,(splitChildOwner_shared _ _).mpr ⟨n,hn,hOpp⟩⟩
  · exact ((P.vertexOwner_atSplit_cross S k j i).mpr
      ⟨hp,(splitChildOwner_shared _ _).mpr ⟨n,hOpp,hn⟩⟩).symm

theorem PairWindowSpec.twoSidedClass_has_other_slot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1) (b : Bool) (i : ℕ)
    (h : (P.classDigitRaw S k r hr b i).1.1=.twoSided) :
    ∃ j, P.firstClassKey S k r hr b i=P.firstClassKey S k r hr (!b) j := by
  obtain ⟨u,hU⟩ := printedTwoSidedDigit_has_other_member b (P.classDigitRaw S k r hr b i) h
  let g := actualPairRankPosition S P k r (!b)
  let par := (actualPairRankPosition S P k r b i).1
  let cast := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr (!b)))
  let j := g.symm (par,cast.symm u)
  have hPos : g j=(par,cast.symm u) := g.apply_symm_apply _
  have hKey : P.classDigitRaw S k r hr (!b) j=u := by
    change cast (g j).2=u
    rw [hPos]
    exact cast.apply_symm_apply u
  refine ⟨j,?_⟩
  unfold PairWindowSpec.firstClassKey
  change ((scheduleNode S r).physicalParentCode par,firstSuccessorClassOwner (P.classDigitRaw S k r hr b i))=
    ((scheduleNode S r).physicalParentCode (g j).1,firstSuccessorClassOwner (P.classDigitRaw S k r hr (!b) j))
  rw [hPos,hKey,hU]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.splitCommon_has_other_slot
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.twoSidedClass_has_other_slot

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedCorpusSortPair {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (N : RawReindexing (printedDiagramSpec S))
    (R : ∀ b, PrintedChartLocalEnumeration S P k b) :
    Bool→RawReindexing (printedDiagramSpec S)
  | false=>printedSortFromLocalEnumeration S P k false (R false)
  | true=>N.after (printedSortFromLocalEnumeration S P k true (R true))

set_option maxHeartbeats 2000000 in
theorem printedPhysicalSplitSort_rows_and_values {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S))
    (M : PrefixMatching (printedDiagramSpec S) k.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (N : RawReindexing (printedDiagramSpec S))
    (hN : ∀ q (hq : q.1<k.1) i, N.perm q (M.perm q hq i)=i)
    (hDiff : printedPhysicalSplitPrivate (printedDiagramSpec S) x y k false=true ∨
      printedPhysicalSplitPrivate (printedDiagramSpec S) x y k true=true)
    (occurs : SplitClassKind→Prop) (hTwo : occurs .twoSided)
    (Local : ∀ par, PrintedPhysicalSplitLocal S hc tag E Q T k x y N par) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
    let hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
    ∀ R : ∀ b, PrintedChartLocalEnumeration S P k b,
      (∀ b r, r.1<k.1→R b r=printedLocalEnumeration_default S P k b r) →
      (∀ b p₀, R b k p₀ =
        (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b)) →
      let F := printedCorpusSortPair S P k N R
      let z := fun b=>(F b).map (if b then C y else C x)
      (∀ r b c i j, P.vertexOwner S k r b i=P.vertexOwner S k r c j→z b r i=z c r j) ∧
      (∀ i j, P.vertexOwner S k k false ((F false).perm k i)=P.vertexOwner S k k true ((F true).perm k j)→
        vertexEq D (C x) (C y) k i j) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
  let hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  dsimp only
  intro R hDefault hRLocal
  let B (b : Bool) := printedSortFromLocalEnumeration S P k b (R b)
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ := by
    refine printedSortFromLocalEnumeration_fixes_before S P k b (R b) ?_ r hr
    exact hDefault b
  let F := printedCorpusSortPair S P k N R
  let z := fun b=>(F b).map (if b then C y else C x)
  have hTogether (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
      (F false).perm q i=(F true).perm q (M.perm q hq i) :=
    RawReindexing.after_prefix_alignment M N (B false) (B true) hN
      (fun q hq i=>by rw [hFixed false q hq]; rfl)
      (fun q hq i=>by rw [hFixed true q hq]; rfl) q hq i
  have semantic (u v : ℕ)
      (hEq : P.vertexOwner S k k false ((F false).perm k u)=P.vertexOwner S k k true ((F true).perm k v)) :
      vertexEq D (C x) (C y) k u v := by
    obtain ⟨hp,hd⟩ := (P.vertexOwner_atSplit_cross S k _ _).mp hEq
    let w := N.perm k v
    have hLeft := printedSort_preserves_local_window_parent S P k false (B false) (hFixed false) gap k
      (by exact le_add_right (le_refl _)) u
    have hRight := printedSort_preserves_local_window_parent S P k true (B true) (hFixed true) gap k
      (by exact le_add_right (le_refl _)) w
    have hPar : (scheduleNode S k).parentSlot u=(scheduleNode S k).parentSlot w :=
      hLeft.symm.trans (hp.trans hRight)
    let par := (scheduleNode S k).parentSlot u
    let d := (Local par).slots false |>.symm ⟨u,rfl⟩
    let e := (Local par).slots true |>.symm ⟨w,hPar.symm⟩
    have oldDigit (b : Bool) (i : ℕ) (pa : (scheduleNode S k).physicalParent)
        (ha : (scheduleNode S k).parentSlot i=pa) :
        P.splitDigitRaw S k b ((B b).perm k i)=((Local pa).slots b).symm ⟨i,ha⟩ := by
      subst pa
      unfold PairWindowSpec.splitDigitRaw B
      rw [printedSortFromLocalEnumeration_reads S P k b _ k i,hRLocal b]
      let cast : (P.childAt k k b).Digit ≃
          SplitChildDigit (printedPhysicalSplitPrivate D x y k b) :=
        Equiv.cast (congrArg PairChildSpec.Digit (hChild b))
      let crt := (Local ((scheduleNode S k).parentSlot i)).slots b
      change cast ((cast.trans crt).symm ⟨i,rfl⟩)=crt.symm ⟨i,rfl⟩
      exact cast.apply_symm_apply _
    have hl : P.splitDigitRaw S k false ((F false).perm k u)=d := oldDigit false u par rfl
    have hr : P.splitDigitRaw S k true ((F true).perm k v)=e := oldDigit true w par hPar.symm
    rw [hl,hr] at hd
    have truth := ((Local par).key_iff d e).mpr hd
    change vertexEq D (C x) (C y) k _ ((N.perm k).symm _) at truth
    simpa [d,e,w] using truth
  have row (r : Rank a) (i j : ℕ)
      (hEq : P.vertexOwner S k r false i=P.vertexOwner S k r true j) : z false r i=z true r j := by
    obtain ⟨u,rfl⟩ := ((F false).perm r).surjective i
    obtain ⟨v,rfl⟩ := ((F true).perm r).surjective j
    by_cases hh : r.1≤k.1
    · apply matchedRawSlots_same_entry_after_sorted_prefix L hc (C x) (C y) k r hh M
        (F false) (F true) hTogether u v
      by_cases hr : r.1<k.1
      · have hIdx : (F false).perm r u=(F true).perm r v :=
          PrintedVertexOwner.prefix.inj (by simpa [PairWindowSpec.vertexOwner,hr] using hEq)
        exact (M.matchesValue r hr u v).mpr (((F true).perm r).injective (hIdx.symm.trans (hTogether r hr u)))
      · have hR : r=k := Subtype.ext (le_antisymm hh (le_of_not_gt hr))
        subst r
        exact semantic u v hEq
    · have hL : k.1<r.1 := lt_of_not_ge hh
      have hNe : r≠k := fun h=>ne_of_gt hL (congrArg Subtype.val h)
      simp [PairWindowSpec.vertexOwner,not_lt_of_ge hL.le,hNe] at hEq
  refine ⟨?_,semantic⟩
  intro r b c i j he
  cases b <;> cases c
  · obtain rfl := P.vertexOwner_injectiveOnSide S k r false he
    rfl
  · exact row r i j he
  · exact (row r j i he.symm).symm
  · obtain rfl := P.vertexOwner_injectiveOnSide S k r true he
    rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitSort_rows_and_values

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedOccurrenceBit_after_sort {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (i j : ℕ) :
    occurrenceReadRaw P S k (fun b=>(F b).map (z b)) (.bit b s r hs i j)=
      (Eq.mp (congrArg Shape.Entry h) (z b r ((F b).perm r |>.symm i)) : ℕ→Bool) ((F b).perm s |>.symm j) := by
  rw [occurrenceReadRaw_bit P S k _ b r ⟨s,hlt⟩ hs i j p h]
  let u := ((F b).perm r).symm i
  have e : (F b).perm r u=i := ((F b).perm r).apply_symm_apply i
  have hh := (F b).cast_map_entry r (.successor ⟨s,hlt⟩ hs p) h (z b) u
  rw [e] at hh
  rw [hh]
  rfl

set_option maxHeartbeats 2000000 in
theorem printedSortedFirstClassAlias {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (P : PairWindowSpec) (k r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1)
    (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (x y : Diagram (printedDiagramSpec S)) (hPast : Prefix (printedDiagramSpec S) k.1 x y)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (hCross : ∀ i j, P.vertexOwner S k k false i=P.vertexOwner S k k true j→
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) k ((F false).perm k |>.symm i) ((F true).perm k |>.symm j))
    (hKey : ∀ b c i j, P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j→
      printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
        printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j))
    (b c : Bool) (i j u v : ℕ)
    (hu : P.splitCommonRaw S k b u) (hv : P.splitCommonRaw S k c v)
    (hClass : P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j)
    (hLower : P.vertexOwner S k k b u=P.vertexOwner S k k c v) :
    let z := fun b=>(F b).map (if b then printedConcreteMasterCorpus S hc tag E Q T y else printedConcreteMasterCorpus S hc tag E Q T x)
    occurrenceReadRaw P S k z (.bit b k r hr.symm i u)=
      occurrenceReadRaw P S k z (.bit c k r hr.symm j v) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z₀ := fun (b : Bool)=>if b then C y else C x
  let rd := renderedPrintedOutput S hc E
  let idx (b : Bool) (s : Rank a) (n : ℕ) := ((F b).perm s).symm n
  let pre := (printedCorpusRankInterface_of_trials S hc tag E Q T hT k x y hPast).readback
  let key := printedOriginalFirstKey S hc E r k hr.symm hlt p h x y
  have hE : key b (idx b r i)=key c (idx c r j) := hKey b c i j hClass
  have sep (u v : ℕ) (hLow : P.vertexOwner S k k false u=P.vertexOwner S k k true v) :
      (rd x k (idx false k u)).label=(rd y k (idx true k v)).label ∧
      List.Forall₂ (AlphabetNameEq D x y) (rd x k (idx false k u)).word (rd y k (idx true k v)).word :=
    pre _ _ (hCross u v hLow)
  have wordL (u : ℕ) (hu : P.splitCommonRaw S k false u) :
      ∀ e∈(rd x k (idx false k u)).word,e∈PrintedSharedNamesLeft D x y k := by
    obtain ⟨v,hv⟩ := P.splitCommon_has_other_slot S k false u hu
    intro e he
    obtain ⟨f,_,hf⟩ := printedForall₂_exists_left (sep u v hv).2 e he
    exact ⟨f,hf⟩
  have wordR (v : ℕ) (hv : P.splitCommonRaw S k true v) :
      ∀ e∈(rd y k (idx true k v)).word,e∈PrintedSharedNamesLeft D y x k := by
    obtain ⟨u,hu⟩ := P.splitCommon_has_other_slot S k true v hv
    intro e he
    obtain ⟨f,_,hf⟩ := printedForall₂_exists_left
      (printedPairedFiniteWord_symm D L hc x y (sep u v hu.symm).2) e he
    exact ⟨f,hf⟩
  change occurrenceReadRaw P S k (fun b=>(F b).map (z₀ b)) (.bit b k r hr.symm i u)=
    occurrenceReadRaw P S k (fun b=>(F b).map (z₀ b)) (.bit c k r hr.symm j v)
  rw [printedOccurrenceBit_after_sort S P k r k hr.symm hlt p h F z₀ b i u,
      printedOccurrenceBit_after_sort S P k r k hr.symm hlt p h F z₀ c j v]
  cases b <;> cases c
  · have huv := P.vertexOwner_injectiveOnSide S k k false hLower
    subst v
    exact printedPhysicalClassCommon_same_side_edge S hc tag E Q T r k hr.symm hlt p h x y _ _ _
      hE (wordL u hu)
  · have hh := sep u v hLower
    exact printedPhysicalClassCommon_cross_edge S hc tag E Q T r k hr.symm hlt p h x y _ _ _ _
      hE hh.1 hh.2
  · have hh := sep v u hLower.symm
    exact (printedPhysicalClassCommon_cross_edge S hc tag E Q T r k hr.symm hlt p h x y _ _ _ _
      hE.symm hh.1 hh.2).symm
  · have huv := P.vertexOwner_injectiveOnSide S k k true hLower
    subst v
    have he' : printedSharedClassKeyLeft S hc E r k hr.symm hlt p h y x (idx true r i)=
        printedSharedClassKeyLeft S hc E r k hr.symm hlt p h y x (idx true r j) := by
      apply (printedPairedFiniteWord_swap D L hc x y k).surjective.injective_comp_right
      exact hE
    exact printedPhysicalClassCommon_same_side_edge S hc tag E Q T r k hr.symm hlt p h y x _ _ _
      he' (wordR u hu)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOccurrenceBit_after_sort
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortedFirstClassAlias

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1700000 in
theorem printedPhysicalFirstSort_owner_values {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (k r : Rank a)
    (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (x y : Diagram (printedDiagramSpec S)) (gap : PrintedWidthTwo (L:=L) a)
    (N : RawReindexing (printedDiagramSpec S))
    (hDiff : printedPhysicalSplitPrivate (printedDiagramSpec S) x y k false=true ∨
      printedPhysicalSplitPrivate (printedDiagramSpec S) x y k true=true)
    (occurs : SplitClassKind→Prop) (hTwo : occurs .twoSided)
    (Local : ∀ par, PrintedPhysicalFirstLocal S hc E r k hr.symm hlt p h x y N par occurs) :
    let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate (printedDiagramSpec S) x y k,hDiff,occurs,hTwo⟩
    ∀ R : ∀ b, PrintedChartLocalEnumeration S P k b,
      (∀ b q, q.1<k.1→R b q=printedLocalEnumeration_default S P k b q) →
      (∀ b par, R b r par =
        (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr b))).trans
          ((Local par).slots b)) →
      let F := printedCorpusSortPair S P k N R
      ∀ b c i j, P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j →
        printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
          printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j) := by
  let D := printedDiagramSpec S
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
  dsimp only
  intro R hDefault hLocal b c i j hEq
  let B := fun b=>printedSortFromLocalEnumeration S P k b (R b)
  let F := printedCorpusSortPair S P k N R
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ :=
    printedSortFromLocalEnumeration_fixes_before S P k b (R b) (hDefault b) r hr
  have old (b : Bool) (i : ℕ) :
      printedUnnormalizeIndex N r b ((B b).perm r |>.symm i) = ((F b).perm r |>.symm i) := by
    cases b <;> rfl
  change printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
    printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j)
  rw [←old b i,←old c j]
  obtain ⟨i₀,rfl⟩ := ((B b).perm r).surjective i
  obtain ⟨j₀,rfl⟩ := ((B c).perm r).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hp b (i : ℕ) :
      (actualPairRankPosition S P k r b ((B b).perm r i)).1=(scheduleNode S r).parentSlot i :=
    printedSort_preserves_local_window_parent S P k b (B b) (hFixed b) gap r
      (windowFirst_le_second k r hr) i
  have hp' : (scheduleNode S r).parentSlot i₀=(scheduleNode S r).parentSlot j₀ := by
    have he := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst hEq)
    exact (hp b i₀).symm.trans (he.trans (hp c j₀))
  let par := (scheduleNode S r).parentSlot i₀
  let u := ((Local par).slots b).symm ⟨i₀,rfl⟩
  let v := ((Local par).slots c).symm ⟨j₀,hp'.symm⟩
  have oldDigit (b : Bool) (i₀ : ℕ) (pa : (scheduleNode S r).physicalParent)
      (ha : (scheduleNode S r).parentSlot i₀=pa) :
      P.classDigitRaw S k r hr b ((B b).perm r i₀)=((Local pa).slots b).symm ⟨i₀,ha⟩ := by
    subst pa
    unfold PairWindowSpec.classDigitRaw B
    rw [printedSortFromLocalEnumeration_reads S P k b _ r i₀,hLocal b]
    let cast : (P.childAt k r b).Digit ≃
        FirstSuccessorChildDigit occurs (fun e=> !(printedPhysicalSplitPrivate D x y k e)) b :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr b))
    let crt := (Local ((scheduleNode S r).parentSlot i₀)).slots b
    change cast ((cast.trans crt).symm ⟨i₀,rfl⟩)=crt.symm ⟨i₀,rfl⟩
    exact cast.apply_symm_apply _
  have hOwner : firstSuccessorClassOwner u=firstSuccessorClassOwner v := by
    have he := congrArg Prod.snd hEq
    change firstSuccessorClassOwner (P.classDigitRaw S k r hr b ((B b).perm r i₀))=
      firstSuccessorClassOwner (P.classDigitRaw S k r hr c ((B c).perm r j₀)) at he
    rw [oldDigit b i₀ par rfl,oldDigit c j₀ par hp'.symm] at he
    exact he
  have he := ((Local par).key_iff b c u v).mpr hOwner
  simpa [u,v] using he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalFirstSort_owner_values

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSharedClass_keyEq_implies_word_Bprime_on_singleton {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hAll : ∀ q : PrintedAlphabetName (printedDiagramSpec S) s,
      q∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s)
    (he : printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
      printedSharedClassKeyRight S hc E r s hs hlt p h x y j) :
    ∀ e∈(renderedPrintedOutput S hc E x r i).word,
      e∈PrintedNextSharedNamesLeft (printedDiagramSpec S) r s hs hlt p h x y := by
  let D := printedDiagramSpec S
  let A := printedLiteralSuccessorFields_at S hc E r s p x i
  let B := printedLiteralSuccessorFields_at S hc E r s p y j
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let H := PrintedSharedLetterTestEq D r s hs hlt p h x y
  have hC : PrintedSharedFieldsCorrespond D r s hs hlt p h x y A B :=
    (printedSharedClass_left_eq_right_iff S hc E r s hs hlt p h x y i j).mp he
  have hWord : (renderedPrintedOutput S hc E x r i).word =
      A.2.2.1++A.2.2.2.1++A.2.2.2.2.flatMap (fun t=>(.marker mark t.1 : PrintedAlphabetName D r)::t.2.2) := by
    rw [renderedPrintedOutput_exact_successor_fields S hc E r s hs hlt p h mark x i]
    simp [A,printedRenderLiteralSuccessor,List.append_assoc]
  rw [hWord]
  intro e he
  rcases List.mem_append.mp he with hp|ht
  · rcases List.mem_append.mp hp with hp|hm
    · obtain ⟨f,_,hf⟩ := printedForall₂_exists_left hC.2.2.1 e hp
      exact ⟨f,hf⟩
    · obtain ⟨f,_,hf⟩ := printedForall₂_exists_left hC.2.2.2.1 e hm
      exact ⟨f,hf⟩
  · obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp ht
    rcases List.mem_cons.mp hu with rfl|hu
    · exact printedImmediateMarker_in_next_shared D L hc r s hs hlt p h x y t.1 (hAll _)
    · have ht' : t∈A.2.2.2.2.filter (fun t=>decide (t.1∈PrintedSharedNamesLeft D x y s)) :=
        List.mem_filter.mpr ⟨ht,decide_eq_true (hAll _)⟩
      obtain ⟨q,_,hq⟩ := printedForall₂_exists_left hC.2.2.2.2 t ht'
      obtain ⟨f,_,hf⟩ := printedForall₂_exists_left hq.2.2 e hu
      exact ⟨f,hf⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_keyEq_implies_word_Bprime_on_singleton

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedFirstClass_reference_parent_pair {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hPast : Prefix (printedDiagramSpec S) s.1 x y)
    (hParentEarlier : ∀ q, p=some q→q.rank.1.1<s.1)
    (M : PrefixMatching (printedDiagramSpec S) s.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y)) :
    ∃ q₀, PrintedPairedCatalogueParent S hc E r s hs hlt p h x y 0 q₀ := by
  let D := printedDiagramSpec S
  cases p with
  | none => exact ⟨0,rfl,.nil⟩
  | some q =>
    have hLt : q.rank.1.1<s.1 := hParentEarlier q rfl
    let right := M.perm q.rank.1 hLt 0
    refine ⟨right,?_⟩
    apply printedPairedCatalogueParent_of_common_records S hc E r s hs hlt (some q) h x y 0 right
    intro t ht
    cases ht
    have hp : Prefix D q.rank.1.1 x y := fun u hu=>hPast u (hu.trans hLt)
    exact ⟨hLt.le,(printedCorpusRankInterface_of_trials S hc tag E Q T hT q.rank.1 x y hp).readback _ _
      ((M.matchesValue q.rank.1 hLt 0 right).mpr rfl)⟩

set_option maxHeartbeats 3200000 in
theorem printedConcreteCorpus_pair_compatible_at_penultimate_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k t : Rank a) (ht : t.1=k.1+1)
    (hLast : ∀ r : Rank a,r.1≤t.1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      P.privatePart=printedPhysicalSplitPrivate D x y k ∧
      P.PhysicalPairCompatible S k (fun b=>(F b).map (if b then C y else C x)) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨M,N,hPre,hN⟩ :=
    printedConcreteMasterCorpus_normalize_prior_indexwise S hc tag E Q T hT x y k hP
  obtain ⟨p,hlt,h⟩ := shape_at_successor ht.symm (D.shape t)
  have hParentEarlier (q : ParentSpec t) (hq : p=some q) : q.rank.1.1<k.1 := by
    have hp : parentSpec (D.shape t)=some q := by rw [h,hq]; rfl
    rw [(printedDiagramAddressData S).nodeParent t] at hp
    exact printedParent_below_window S gap k t (windowFirst_le_second k t ht) q hp
  obtain ⟨q₀,hRef⟩ := printedFirstClass_reference_parent_pair S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M
  let occurs := PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm hlt p h x y 0 q₀)
  have hTwo : occurs .twoSided := printedPhysicalClassKind_twoSided S hc E t k ht.symm hlt p h x y 0 q₀ hRef
  have hDistinct := printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDistinct,occurs,hTwo⟩
  let Split := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  let First (par : (scheduleNode S t).physicalParent) :=
    printedPhysicalFirstLocal_exact S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M N hN par 0 q₀ hRef
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b := fun r par=>
    if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b)
    else if e : r=t then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b)
    else printedLocalEnumeration_default S P k b r par
  have hRt : k.1<t.1 := by rw [ht]; exact lt_add_one _
  have hTK : t≠k := fun he=>ne_of_gt hRt (congrArg Subtype.val he)
  have hDefault (b : Bool) (r : Rank a) (hr : r.1<k.1) : R b r=printedLocalEnumeration_default S P k b r := by
    funext par
    simp [R,show r≠k from fun he=>ne_of_lt hr (congrArg Subtype.val he),
      show r≠t from fun he=>ne_of_lt (hr.trans hRt) (congrArg Subtype.val he)]
  have hSplit (b : Bool) (par : (scheduleNode S k).physicalParent) :
      R b k par=(Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b) := by
    simp [R]
  have hFirst (b : Bool) (par : (scheduleNode S t).physicalParent) :
      R b t par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b) := by
    simp [R,hTK]
  let F := printedCorpusSortPair S P k N R
  let z := fun (b : Bool)=>(F b).map (if b then C y else C x)
  obtain ⟨hRows,hSemantic⟩ := printedPhysicalSplitSort_rows_and_values S hc tag E Q T gap k x y M N hN
    hDistinct occurs hTwo Split R hDefault hSplit
  have hKey := printedPhysicalFirstSort_owner_values S hc E k t ht hlt p h x y gap N hDistinct occurs hTwo
    First R hDefault hFirst
  have hCross (u v : ℕ) (hL : P.vertexOwner S k k false u=P.vertexOwner S k k true v) :
      vertexEq D (C x) (C y) k ((F false).perm k |>.symm u) ((F true).perm k |>.symm v) := by
    apply hSemantic
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine ⟨P,F,rfl,?_⟩
  apply P.physicalPairCompatible_of_sorted_aliases S k z hRows
  · intro r hr b c i j u v hu hv hC hL
    have he : r=t := Subtype.ext (hr.trans ht.symm)
    subst r
    exact printedSortedFirstClassAlias S hc tag E Q T hT P k t ht hlt p h x y hP F hCross hKey b c i j u v hu hv hC hL
  · intro r q hr hq heq
    have hFalse : t.1<r.1 := by rw [ht,hr,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
    exact False.elim ((not_lt_of_ge (hLast r)) hFalse)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteCorpus_pair_compatible_at_penultimate_split

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedSideNextShared {a : Ordinal.{u}} (D : DiagramSpec a)
    (t k : Rank a) (hs : k.1+1=t.1) (hlt : k.1<t.1) (p : Option (ParentSpec t))
    (h : D.shape t=.successor ⟨k,hlt⟩ hs p) (x y : Diagram D) (b : Bool) :
    Set (PrintedAlphabetName D t) :=
  if b then PrintedNextSharedNamesLeft D t k hs hlt p h y x else PrintedNextSharedNamesLeft D t k hs hlt p h x y

set_option maxHeartbeats 1800000 in
theorem printedSortedExtraClassAlias {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (P : PairWindowSpec) (k t r : Rank a) (ht : t.1=k.1+1) (hr : r.1=k.1+2)
    (htl : k.1<t.1) (hrl : t.1<r.1) (hs : t.1+1=r.1)
    (pt : Option (ParentSpec t)) (pr : Option (ParentSpec r))
    (h₁ : (printedDiagramSpec S).shape t=.successor ⟨k,htl⟩ ht.symm pt)
    (h₂ : (printedDiagramSpec S).shape r=.successor ⟨t,hrl⟩ hs pr)
    (x y : Diagram (printedDiagramSpec S))
    (hPrivate : P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (hKey1 : ∀ b c i j, P.firstClassKey S k t ht b i=P.firstClassKey S k t ht c j→
      printedOriginalFirstKey S hc E t k ht.symm htl pt h₁ x y b ((F b).perm t |>.symm i)=
        printedOriginalFirstKey S hc E t k ht.symm htl pt h₁ x y c ((F c).perm t |>.symm j))
    (b : Bool) (i j u v : ℕ) (hb : P.extra b=true)
    (hTwo : (P.classDigitRaw S k t ht b u).1.1=.twoSided)
    (hLow : P.vertexOwner S k t b u=P.vertexOwner S k t b v)
    (hExtra : P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j→
      printedOneSideClassKey S hc E r t hs hrl pr h₂ (if b then y else x)
        (printedSideNextShared (printedDiagramSpec S) t k ht.symm htl pt h₁ x y b) ((F b).perm r |>.symm i)=
      printedOneSideClassKey S hc E r t hs hrl pr h₂ (if b then y else x)
        (printedSideNextShared (printedDiagramSpec S) t k ht.symm htl pt h₁ x y b) ((F b).perm r |>.symm j))
    (hKey2 : P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j) :
    let z := fun b=>(F b).map (if b then printedConcreteMasterCorpus S hc tag E Q T y else printedConcreteMasterCorpus S hc tag E Q T x)
    occurrenceReadRaw P S k z (.bit b t r hs i u)=
      occurrenceReadRaw P S k z (.bit b t r hs j v) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z₀ := fun (b : Bool)=>if b then C y else C x
  have hUV := P.vertexOwner_injectiveOnSide S k t b hLow
  subst v
  obtain ⟨v,hv⟩ := P.twoSidedClass_has_other_slot S k t ht b u hTwo
  have key1 := hKey1 b (!b) u v hv
  have hb' := (P.extra_exact b).mp hb
  have hAll : ∀ e : PrintedAlphabetName D k,
      e∈PrintedSharedNamesLeft D (if b then y else x) (if b then x else y) k := by
    intro e
    by_contra hn
    have hn' := hb'.1
    rw [hPrivate] at hn'
    cases b
    · exact (of_decide_eq_false hn') ⟨e,hn⟩
    · exact (of_decide_eq_false hn') ⟨e,hn⟩
  have hWord : ∀ e∈(renderedPrintedOutput S hc E (if b then y else x) t ((F b).perm t |>.symm u)).word,
      e∈printedSideNextShared D t k ht.symm htl pt h₁ x y b := by
    cases b
    · exact printedSharedClass_keyEq_implies_word_Bprime_on_singleton S hc E t k ht.symm htl pt h₁
        x y _ _ hAll key1
    · have hEq : printedSharedClassKeyLeft S hc E t k ht.symm htl pt h₁ y x ((F true).perm t |>.symm u)=
          printedSharedClassKeyRight S hc E t k ht.symm htl pt h₁ y x ((F false).perm t |>.symm v) := by
        apply (printedPairedFiniteWord_swap D L hc x y k).surjective.injective_comp_right
        exact key1
      exact printedSharedClass_keyEq_implies_word_Bprime_on_singleton S hc E t k ht.symm htl pt h₁
        y x _ _ hAll hEq
  change occurrenceReadRaw P S k (fun b=>(F b).map (z₀ b)) (.bit b t r hs i u)=
    occurrenceReadRaw P S k (fun b=>(F b).map (z₀ b)) (.bit b t r hs j u)
  rw [printedOccurrenceBit_after_sort S P k r t hs hrl pr h₂ F z₀ b i u,
      printedOccurrenceBit_after_sort S P k r t hs hrl pr h₂ F z₀ b j u]
  have hBit := printedPhysicalExtraCommon_edge S hc tag E Q T r t hs hrl pr h₂ (if b then y else x) _ _ _
    (printedSideNextShared D t k ht.symm htl pt h₁ x y b) (hExtra hKey2) hWord
  cases b <;> exact hBit

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortedExtraClassAlias

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSideNextShared_proper_of_extra {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (t k : Rank a) (ht : t.1=k.1+1) (hlt : k.1<t.1) (pt : Option (ParentSpec t))
    (h : (printedDiagramSpec S).shape t=.successor ⟨k,hlt⟩ ht.symm pt)
    (x y : Diagram (printedDiagramSpec S)) (l₀ c₀ : ℕ)
    (hRef : PrintedPairedCatalogueParent S hc E t k ht.symm hlt pt h x y l₀ c₀)
    (P : PairWindowSpec)
    (hPrivate : P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k)
    (hOccurs : P.occurs=PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm hlt pt h x y l₀ c₀))
    (b : Bool) (hb : P.extra b=true) :
    ∃ e : PrintedAlphabetName (printedDiagramSpec S) t,
      e∉printedSideNextShared (printedDiagramSpec S) t k ht.symm hlt pt h x y b := by
  let D := printedDiagramSpec S
  have ha := (P.extra_exact b).mp hb
  have hOne := ha.1
  have hKind := ha.2
  rw [hPrivate] at hOne
  rw [hOccurs] at hKind
  cases b
  · have hAll (e : PrintedAlphabetName D k) : e∈PrintedSharedNamesLeft D x y k := by
      by_contra hn
      exact (of_decide_eq_false hOne) ⟨e,hn⟩
    exact (printedSharedClass_singleton_oneSided_at_parent_iff S hc E t k ht.symm hlt pt h x y l₀ c₀ hRef hAll).mp
      ((printedPhysicalClassKind_leftOnly_iff S hc E t k ht.symm hlt pt h x y l₀ c₀).mp hKind)
  · have hAll (e : PrintedAlphabetName D k) : e∈PrintedSharedNamesLeft D y x k := by
      by_contra hn
      exact (of_decide_eq_false hOne) ⟨e,hn⟩
    obtain ⟨j,hj,hNo⟩ := (printedPhysicalClassKind_rightOnly_iff S hc E t k ht.symm hlt pt h x y l₀ c₀).mp hKind
    refine (printedSharedClass_singleton_oneSided_at_parent_iff S hc E t k ht.symm hlt pt h y x c₀ l₀
      (printedPairedCatalogueParent_symm S hc E t k ht.symm hlt pt h x y l₀ c₀ hRef) hAll).mp ⟨j,hj,?_⟩
    rintro ⟨i,hi,hEq⟩
    exact hNo ⟨i,hi,congrArg (fun f=>f ∘ printedPairedFiniteWord_swap D L hc x y k) hEq.symm⟩

def printedPhysicalExtraLocal_from_palette {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (gap : PrintedWidthTwo (L:=L) a)
    (k t r : Rank a) (ht : t.1=k.1+1) (hr : r.1=k.1+2)
    (htl : k.1<t.1) (hrl : t.1<r.1) (hs : t.1+1=r.1)
    (pt : Option (ParentSpec t)) (pr : Option (ParentSpec r))
    (h₁ : (printedDiagramSpec S).shape t=.successor ⟨k,htl⟩ ht.symm pt)
    (h₂ : (printedDiagramSpec S).shape r=.successor ⟨t,hrl⟩ hs pr)
    (x y : Diagram (printedDiagramSpec S)) (l₀ c₀ : ℕ)
    (hRef : PrintedPairedCatalogueParent S hc E t k ht.symm htl pt h₁ x y l₀ c₀)
    (P : PairWindowSpec)
    (hPrivate : P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k)
    (hOccurs : P.occurs=PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm htl pt h₁ x y l₀ c₀))
    (M : PrefixMatching (printedDiagramSpec S) k.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (N : RawReindexing (printedDiagramSpec S))
    (hN : ∀ q (hq : q.1<k.1) i, N.perm q (M.perm q hq i)=i)
    (b : Bool) (hb : P.extra b=true) (par : (scheduleNode S r).physicalParent) :
    PrintedPhysicalExtraLocal S hc E r t hs hrl pr h₂ (if b then y else x)
      (printedSideNextShared (printedDiagramSpec S) t k ht.symm htl pt h₁ x y b) N b par := by
  let D := printedDiagramSpec S
  let v := (scheduleNode S r).physicalParentCode par
  let X := if b then y else x
  let H := printedSideNextShared D t k ht.symm htl pt h₁ x y b
  have hSome : ∃ e : PrintedAlphabetName D t, e∉H :=
    printedSideNextShared_proper_of_extra S hc E t k ht htl pt h₁ x y l₀ c₀ hRef P hPrivate hOccurs b hb
  have hParentEarlier (q : ParentSpec r) (hq : pr=some q) : q.rank.1.1<k.1 := by
    have hEq : parentSpec (D.shape r)=some q := by rw [h₂,hq]; rfl
    rw [(printedDiagramAddressData S).nodeParent r] at hEq
    exact printedParent_below_window S gap k r hr.le q hEq
  let get (q : Option (ParentSpec r)) (e : pr=q) : ℕ :=
    match q with
    | none => v
    | some q => M.perm q.rank.1 (hParentEarlier q e) v
  let w := if b then get pr rfl else v
  have hBefore (hb : b=false) : w=v := by simp [w,hb]
  have hAfter (hb : b=true) : printedMotionParent N pr w=v := by
    subst b
    change printedMotionParent N pr (get pr rfl)=v
    cases pr
    · rfl
    · apply hN
  have hSat : ∀ {u v}, AlphabetNameEq D X X u v→v∈H→u∈H := by
    intro u v huv hv
    cases b
    · exact printedNextSharedNamesLeft_semantic D L hc t k ht.symm htl pt h₁ x y huv hv
    · exact printedNextSharedNamesLeft_semantic D L hc t k ht.symm htl pt h₁ y x huv hv
  exact printedPhysicalExtraLocal_exact S hc E r t hs hrl pr h₂ X H hSat hSome N b par w hBefore hAfter

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSideNextShared_proper_of_extra
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalExtraLocal_from_palette

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1700000 in
theorem printedPhysicalExtraSort_owner_values {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (k r s : Rank a)
    (hr : r.1=k.1+2) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (gap : PrintedWidthTwo (L:=L) a)
    (N : RawReindexing (printedDiagramSpec S)) (P : PairWindowSpec)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (b : Bool) (hb : P.extra b=true)
    (Local : ∀ par, PrintedPhysicalExtraLocal S hc E r s hs hlt p h x H N b par)
    (R : ∀ c, PrintedChartLocalEnumeration S P k c)
    (hDefault : ∀ c q, q.1<k.1→R c q=printedLocalEnumeration_default S P k c q)
    (hLocal : ∀ par, R b r par=
      (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))).trans ((Local par).slots)) :
    let F := printedCorpusSortPair S P k N R
    ∀ i j, P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j →
      printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm i)=
        printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm j) := by
  let D := printedDiagramSpec S
  let B := fun b=>printedSortFromLocalEnumeration S P k b (R b)
  let F := printedCorpusSortPair S P k N R
  dsimp only
  intro i j hEq
  have hFixed (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ :=
    printedSortFromLocalEnumeration_fixes_before S P k b (R b) (hDefault b) r hr
  have old (i : ℕ) :
      printedUnnormalizeIndex N r b ((B b).perm r |>.symm i) = ((F b).perm r |>.symm i) := by
    cases b <;> rfl
  change printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm i)=
    printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm j)
  rw [←old i,←old j]
  obtain ⟨i₀,rfl⟩ := ((B b).perm r).surjective i
  obtain ⟨j₀,rfl⟩ := ((B b).perm r).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hp (i : ℕ) :
      (actualPairRankPosition S P k r b ((B b).perm r i)).1=(scheduleNode S r).parentSlot i :=
    printedSort_preserves_local_window_parent S P k b (B b) hFixed gap r hr.le i
  have hp' : (scheduleNode S r).parentSlot i₀=(scheduleNode S r).parentSlot j₀ := by
    have he := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst hEq)
    exact (hp i₀).symm.trans (he.trans (hp j₀))
  let par := (scheduleNode S r).parentSlot i₀
  let u := (Local par).slots.symm ⟨i₀,rfl⟩
  let v := (Local par).slots.symm ⟨j₀,hp'.symm⟩
  have oldDigit (i₀ : ℕ) (pa : (scheduleNode S r).physicalParent)
      (ha : (scheduleNode S r).parentSlot i₀=pa) :
      P.extraDigitRaw S k r hr b hb ((B b).perm r i₀)=(Local pa).slots.symm ⟨i₀,ha⟩ := by
    subst pa
    unfold PairWindowSpec.extraDigitRaw B
    rw [printedSortFromLocalEnumeration_reads S P k b _ r i₀,hLocal]
    let cast : (P.childAt k r b).Digit ≃ ℕ×ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))
    let crt := (Local ((scheduleNode S r).parentSlot i₀)).slots
    change cast ((cast.trans crt).symm ⟨i₀,rfl⟩)=crt.symm ⟨i₀,rfl⟩
    exact cast.apply_symm_apply _
  have hOwner : u.1=v.1 := by
    have he := congrArg Prod.snd hEq
    change (P.extraDigitRaw S k r hr b hb ((B b).perm r i₀)).1=
      (P.extraDigitRaw S k r hr b hb ((B b).perm r j₀)).1 at he
    rw [oldDigit i₀ par rfl,oldDigit j₀ par hp'.symm] at he
    exact he
  have he := ((Local par).key_iff u v).mpr hOwner
  simpa [u,v] using he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalExtraSort_owner_values

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 3200000 in
theorem printedConcreteCorpus_pair_compatible_with_successor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k t : Rank a) (ht : t.1=k.1+1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      P.privatePart=printedPhysicalSplitPrivate D x y k ∧
      P.PhysicalPairCompatible S k (fun b=>(F b).map (if b then C y else C x)) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨M,N,hPre,hN⟩ :=
    printedConcreteMasterCorpus_normalize_prior_indexwise S hc tag E Q T hT x y k hP
  obtain ⟨p,hlt,h⟩ := shape_at_successor ht.symm (D.shape t)
  have hParentEarlier (q : ParentSpec t) (hq : p=some q) : q.rank.1.1<k.1 := by
    have hp : parentSpec (D.shape t)=some q := by rw [h,hq]; rfl
    rw [(printedDiagramAddressData S).nodeParent t] at hp
    exact printedParent_below_window S gap k t (windowFirst_le_second k t ht) q hp
  obtain ⟨q₀,hRef⟩ := printedFirstClass_reference_parent_pair S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M
  let occurs := PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm hlt p h x y 0 q₀)
  have hTwo : occurs .twoSided := printedPhysicalClassKind_twoSided S hc E t k ht.symm hlt p h x y 0 q₀ hRef
  have hDistinct := printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDistinct,occurs,hTwo⟩
  let Split := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  let First (par : (scheduleNode S t).physicalParent) :=
    printedPhysicalFirstLocal_exact S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M N hN par 0 q₀ hRef
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  have hNext (r : Rank a) (hr : r.1=k.1+2) : t.1+1=r.1 := by
    rw [ht,hr,add_assoc,one_add_one_eq_two]
  let shape (r : Rank a) (hr : r.1=k.1+2) := shape_at_successor (hNext r hr) (D.shape r)
  let NextParent (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose
  let NextLt (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose_spec.choose
  let NextShape (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose_spec.choose_spec
  let Extra (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
      (par : (scheduleNode S r).physicalParent) :=
    printedPhysicalExtraLocal_from_palette S hc tag E Q T gap k t r ht hr hlt (NextLt r hr) (hNext r hr)
      p (NextParent r hr) h (NextShape r hr) x y 0 q₀ hRef P rfl rfl M N hN b hb par
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b := fun r par=>
    if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b)
    else if e : r=t then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b)
    else if e : r.1=k.1+2 ∧ P.extra b=true then
      (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r e.1 b e.2))).trans
        ((Extra r e.1 b e.2 par).slots)
    else printedLocalEnumeration_default S P k b r par
  have hRt : k.1<t.1 := by rw [ht]; exact lt_add_one _
  have hTK : t≠k := fun he=>ne_of_gt hRt (congrArg Subtype.val he)
  have hDefault (b : Bool) (r : Rank a) (hr : r.1<k.1) : R b r=printedLocalEnumeration_default S P k b r := by
    funext par
    have hNo : r.1≠k.1+2 := ne_of_lt (hr.trans (by
      have ht' : t.1<k.1+2 := by rw [ht,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
      exact hRt.trans ht'))
    simp [R,show r≠k from fun he=>ne_of_lt hr (congrArg Subtype.val he),
      show r≠t from fun he=>ne_of_lt (hr.trans hRt) (congrArg Subtype.val he),hNo]
  have hSplit (b : Bool) (par : (scheduleNode S k).physicalParent) :
      R b k par=(Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b) := by
    simp [R]
  have hFirst (b : Bool) (par : (scheduleNode S t).physicalParent) :
      R b t par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b) := by
    simp [R,hTK]
  have hExtra (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
      (par : (scheduleNode S r).physicalParent) :
      R b r par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))).trans
        ((Extra r hr b hb par).slots) := by
    have hp : t.1<r.1 := by rw [←hNext r hr]; exact lt_add_one _
    have hrk : r≠k := fun he=>ne_of_gt (hRt.trans hp) (congrArg Subtype.val he)
    have hrt : r≠t := fun he=>ne_of_gt hp (congrArg Subtype.val he)
    simp [R,hrk,hrt,hr,hb]
  let F := printedCorpusSortPair S P k N R
  let z := fun (b : Bool)=>(F b).map (if b then C y else C x)
  obtain ⟨hRows,hSemantic⟩ := printedPhysicalSplitSort_rows_and_values S hc tag E Q T gap k x y M N hN
    hDistinct occurs hTwo Split R hDefault hSplit
  have hKey := printedPhysicalFirstSort_owner_values S hc E k t ht hlt p h x y gap N hDistinct occurs hTwo
    First R hDefault hFirst
  have hCross (u v : ℕ) (hL : P.vertexOwner S k k false u=P.vertexOwner S k k true v) :
      vertexEq D (C x) (C y) k ((F false).perm k |>.symm u) ((F true).perm k |>.symm v) := by
    apply hSemantic
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine ⟨P,F,rfl,?_⟩
  apply P.physicalPairCompatible_of_sorted_aliases S k z hRows
  · intro r hr b c i j u v hu hv hC hL
    have he : r=t := Subtype.ext (hr.trans ht.symm)
    subst r
    exact printedSortedFirstClassAlias S hc tag E Q T hT P k t ht hlt p h x y hP F hCross hKey b c i j u v hu hv hC hL
  · intro r q hr hq heq b i j u v hb hTwoU hTwoV hC hL
    have hqt : q=t := Subtype.ext (hq.trans ht.symm)
    subst q
    have hK := printedPhysicalExtraSort_owner_values S hc E k r t hr (hNext r hr) (NextLt r hr)
      (NextParent r hr) (NextShape r hr) (if b then y else x) gap N P
      (printedSideNextShared D t k ht.symm hlt p h x y b) b hb (Extra r hr b hb) R hDefault (hExtra r hr b hb)
    exact printedSortedExtraClassAlias S hc tag E Q T P k t r ht hr hlt (NextLt r hr) (hNext r hr)
      p (NextParent r hr) h (NextShape r hr) x y rfl F hKey b i j u v hb hTwoU hL (hK i j) hC

theorem printedConcreteCorpus_pair_compatible_at_any_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      P.privatePart=printedPhysicalSplitPrivate D x y k ∧
      P.PhysicalPairCompatible S k (fun b=>(F b).map (if b then C y else C x)) := by
  by_cases hNext : k.1+1<a
  · exact printedConcreteCorpus_pair_compatible_with_successor S hc tag E Q T hT gap k
      ⟨k.1+1,hNext⟩ rfl x y hP hDiff
  · have hTop (r : Rank a) : r.1≤k.1 := by
      by_contra hh
      have hr := lt_of_not_ge hh
      have hLe : k.1+1≤r.1 := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt hr
      exact hNext (hLe.trans_lt r.2)
    exact printedConcreteCorpus_pair_compatible_at_terminal_split S hc tag E Q T hT gap k hTop x y hP hDiff

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteCorpus_pair_compatible_with_successor
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteCorpus_pair_compatible_at_any_split
