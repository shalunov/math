import IUPrintedActualMiddleInfrastructureStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false

def SplitClassKind.op : SplitClassKind→SplitClassKind
  | .leftOnly=>.rightOnly
  | .rightOnly=>.leftOnly
  | .twoSided=>.twoSided

@[simp] theorem SplitClassKind.op_op (κ : SplitClassKind) : κ.op.op=κ := by cases κ <;> rfl

@[simp] theorem SplitClassKind.op_incident (κ : SplitClassKind) (s : Bool) :
    κ.op.incident (!s)=κ.incident s := by cases κ <;> cases s <;> rfl

def PairWindowSpec.reverseSides (P : PairWindowSpec) : PairWindowSpec where
  privatePart s := P.privatePart (!s)
  distinct := P.distinct.symm
  occurs κ := P.occurs κ.op
  twoSided := P.twoSided

@[simp] theorem PairWindowSpec.reverseSides_privatePart (P : PairWindowSpec) (s : Bool) :
    P.reverseSides.privatePart (!s)=P.privatePart s := by cases s <;> rfl

@[simp] theorem PairWindowSpec.reverseSides_extra (P : PairWindowSpec) (s : Bool) :
    P.reverseSides.extra (!s)=P.extra s := by cases s <;> rfl

def PairWindowSpec.reverseSidesClass (P : PairWindowSpec) (s : Bool) :
    ActiveClassKind P.occurs s ≃ ActiveClassKind P.reverseSides.occurs (!s) where
  toFun x := ⟨x.1.op,by simpa [PairWindowSpec.reverseSides] using x.2.1,
    by simpa using x.2.2⟩
  invFun x := ⟨x.1.op,x.2.1,by
    have e := SplitClassKind.op_incident x.1 (!s)
    rw [Bool.not_not] at e
    exact e.trans x.2.2⟩
  left_inv x := Subtype.ext x.1.op_op
  right_inv x := Subtype.ext x.1.op_op

def PairWindowSpec.reverseSidesMember (P : PairWindowSpec) (s : Bool)
    (κ : ActiveClassKind P.occurs s) :
    printedMemberOnSide κ.1 (fun e=> !(P.privatePart e)) s ≃
    printedMemberOnSide (P.reverseSidesClass s κ).1 (fun e=> !(P.reverseSides.privatePart e)) (!s) :=
  Equiv.cast (by
    change printedMemberOnSide κ.1 (fun e=> !(P.privatePart e)) s =
      printedMemberOnSide κ.1.op (fun e=> !(P.reverseSides.privatePart e)) (!s)
    simp [printedMemberOnSide])

def PairWindowSpec.reverseSidesFirstDigit (P : PairWindowSpec) (s : Bool) :
    FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) s ≃
      FirstSuccessorChildDigit P.reverseSides.occurs (fun e=> !(P.reverseSides.privatePart e)) (!s) :=
  Equiv.sigmaCongr (P.reverseSidesClass s) fun κ =>
    Equiv.prodCongr (Equiv.refl ℕ) (P.reverseSidesMember s κ)

@[simp] theorem PairWindowSpec.reverseSidesFirstDigit_class (P : PairWindowSpec) (s : Bool)
    (z : FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) s) :
    firstSuccessorClassOwner (P.reverseSidesFirstDigit s z) =
      ((firstSuccessorClassOwner z).1.op,(firstSuccessorClassOwner z).2) := rfl

namespace PairWindowSpec
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def reverseSidesDigit (P : PairWindowSpec) (k r : Rank a) (s : Bool) :
    (P.childAt k r s).Digit ≃ (P.reverseSides.childAt k r (!s)).Digit := by
  by_cases h : r.1=k.1
  · let eL : (P.childAt k r s).Digit=SplitChildDigit (P.privatePart s) := by
      simp [PairWindowSpec.childAt,h,PairChildSpec.Digit]
    let eR : (P.reverseSides.childAt k r (!s)).Digit=SplitChildDigit (P.privatePart s) := by
      simp [PairWindowSpec.childAt,h,PairChildSpec.Digit]
    exact (Equiv.cast eL).trans (Equiv.cast eR.symm)
  · by_cases h' : r.1=k.1+1
    · let eL : (P.childAt k r s).Digit=
          FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) s := by
        simp [PairWindowSpec.childAt,h',PairChildSpec.Digit]
      let eR : (P.reverseSides.childAt k r (!s)).Digit=
          FirstSuccessorChildDigit P.reverseSides.occurs
            (fun e=> !(P.reverseSides.privatePart e)) (!s) := by
        simp [PairWindowSpec.childAt,h',PairChildSpec.Digit]
      exact (Equiv.cast eL).trans ((P.reverseSidesFirstDigit s).trans (Equiv.cast eR.symm))
    · exact Equiv.cast (by simp [PairWindowSpec.childAt,h,h'])

def reverseSidesRawDigit (P : PairWindowSpec) (k r : Rank a) (s : Bool) : ℕ≃ℕ :=
  (P.childAt k r s).numbering.trans
    ((P.reverseSidesDigit k r s).trans (P.reverseSides.childAt k r (!s)).numbering.symm)

def reverseSidesChild (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (n : ℕ) (_ : Word n) : ℕ≃ℕ :=
  if h : IsSuccLimit r.1 then P.reverseSidesRawDigit k (scheduleLadder L r h n).1 s
  else Equiv.refl _

def reverseSidesReindex (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) :
    RawReindexing (printedDiagramSpec S) :=
  freePrintedReindexing (S:=S) (fun r=>P.reverseSidesChild (L:=L) k r s)
    (fun r=>P.reverseSidesRawDigit k r s)

theorem reverseSidesReindex_slot (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (s : Bool) (i : ℕ) :
    (scheduleNode S r).slot ((P.reverseSidesReindex S k s).perm r i)=
      P.reverseSidesRawDigit k r s ((scheduleNode S r).slot i) := by
  change (scheduleNode S r).slot (freeWarpIndex (S:=S) (fun q=>P.reverseSidesChild (L:=L) k q s)
    (fun q=>P.reverseSidesRawDigit k q s) r i) = _
  by_cases h : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := h
    rw [freeWarpIndex_occurrence _ _ o]
    rcases o with ⟨q,hq,n,hn⟩
    have e : (scheduleLadder L q hq n).1=r := Subtype.ext hn
    subst r
    have hSw : P.reverseSidesChild (L:=L) k q s =
        (fun m (_ : Word m)=>P.reverseSidesRawDigit k (scheduleLadder L q hq m).1 s) := by
      funext m x
      simp [reverseSidesChild,hq]
    cases n
    · rw [scheduleNode_limitZero S q hq]
      simp only [NodeChart.slot,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [hSw,wordWarp_levelwise]
      rfl
    · rename_i n
      obtain ⟨_,hn⟩ := scheduleNode_limitLater S q hq n
      rw [hn]
      simp only [NodeChart.slot,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [hSw,wordWarp_levelwise]
      rfl
  · rw [freeWarpIndex,dite_eq_right h]
    have hr : scheduleNode S r=.plain := by simp [scheduleNode,h]
    rw [hr]
    rfl

theorem reverseSidesReindex_child (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (s : Bool) (i : ℕ) :
    (actualPairRankPosition S P.reverseSides k r (!s) ((P.reverseSidesReindex S k s).perm r i)).2=
      P.reverseSidesDigit k r s (actualPairRankPosition S P k r s i).2 := by
  unfold actualPairRankPosition
  rw [NodeChart.pairPosition_slot,NodeChart.pairPosition_slot,P.reverseSidesReindex_slot]
  simp [reverseSidesRawDigit]

theorem reverseSidesRawDigit_below (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (h : r.1<k.1) : P.reverseSidesRawDigit k r s = Equiv.refl ℕ := by
  have h₀ : r.1≠k.1 := h.ne
  have h₁ : r.1≠k.1+1 := (h.trans (lt_add_one _)).ne
  have hL := P.childAt_belowSplit k r s h
  have hR := P.reverseSides.childAt_belowSplit k r (!s) h
  have aux (A B : PairChildSpec) (ha : A = .plain) (hb : B = .plain)
      (he : A.Digit = B.Digit) :
      A.numbering.trans ((Equiv.cast he).trans B.numbering.symm) = Equiv.refl ℕ := by
    subst A B
    have he0 : he=rfl := Subsingleton.elim _ _
    rw [he0]
    simp
  unfold reverseSidesRawDigit reverseSidesDigit
  rw [dite_eq_right h₀,dite_eq_right h₁]
  exact aux _ _ hL hR _

theorem reverseSidesReindex_below (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (s : Bool) (h : r.1<k.1) :
    (P.reverseSidesReindex S k s).perm r = Equiv.refl ℕ := by
  change freeWarpIndex (S:=S) (fun q=>P.reverseSidesChild (L:=L) k q s)
    (fun q=>P.reverseSidesRawDigit k q s) r=_
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o]
    ext i
    unfold freeLadderWarpIndex
    simp only [Equiv.trans_apply,Equiv.refl_apply]
    apply (S.words o.limit o.index).symm.injective
    simp only [Equiv.symm_apply_apply]
    funext j
    change wordWarp (fun m w=>P.reverseSidesChild (L:=L) k o.limit s m w)
      (o.index+1) ((S.words o.limit o.index).symm i) j = ((S.words o.limit o.index).symm i) j
    have ht : ∀ m (w : Word m),
        P.reverseSidesChild (L:=L) k o.limit s m w =
          P.reverseSidesRawDigit k (scheduleLadder L o.limit o.isLimit m).1 s := by
      intro m w
      simp [reverseSidesChild,o.isLimit]
    simp only [ht,wordWarp_levelwise]
    have hj : (scheduleLadder L o.limit o.isLimit j.1).1.1≤r.1 := by
      rw [←o.atRank]
      exact (L.increasing o.limit.1 o.isLimit).monotone (Nat.le_of_lt_succ j.2)
    rw [P.reverseSidesRawDigit_below k _ s (hj.trans_lt h)]
    rfl
  · rw [freeWarpIndex,dite_eq_right he,P.reverseSidesRawDigit_below k r s h]

theorem reverseSidesReindex_boundaryParent (P : PairWindowSpec)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (s : Bool) (hr : r.1≤k.1+2) (i : ℕ) :
    (actualPairRankPosition S P.reverseSides k r (!s) ((P.reverseSidesReindex S k s).perm r i)).1=
      (actualPairRankPosition S P k r s i).1 := by
  cases hp : (scheduleNode S r).parent with
  | none =>
    unfold actualPairRankPosition
    generalize hN : scheduleNode S r=N at hp ⊢
    cases N with
    | plain | first=>rfl
    | later=>simp [NodeChart.parent] at hp
  | some p=>
    have hP : parentSpec ((printedDiagramSpec S).shape r)=some p :=
      ((printedDiagramAddressData S).nodeParent r).trans hp
    have hk := printedParent_below_window S gap k r hr p hp
    apply (scheduleNode S r).physicalParentCode.injective
    rw [actualPairRankPosition_parent S P.reverseSides k r (!s) p hP,
        actualPairRankPosition_parent S P k r s p hP]
    change p.parent (freeWarpIndex (S:=S) (fun q=>P.reverseSidesChild (L:=L) k q s)
      (fun q=>P.reverseSidesRawDigit k q s) r i) = _
    rw [freeWarpIndex_parent _ _ r p hP]
    change (P.reverseSidesReindex S k s).perm p.rank.1 (p.parent i)=_
    rw [P.reverseSidesReindex_below S k p.rank.1 s hk]
    rfl

theorem transport_twice {A B C : Type} (e : A=B) (h : B=C) (j : A=C) (x : A) :
    Equiv.cast h (Equiv.cast e x)=Equiv.cast j x := by
  subst B C
  rfl

theorem transport_thrice {A B C D : Type} (e : A=B) (h : B=C) (j : C=D) (b : A=D) (x : A) :
    Equiv.cast j (Equiv.cast h (Equiv.cast e x))=Equiv.cast b x := by
  subst B C D
  rfl

theorem transport_symm {B C : Type} (e : B=C) (h : C=B) (x : B) :
    Equiv.cast h (Equiv.cast e x)=x := by
  subst C
  rfl

theorem reverseSidesSplitDigit_val (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) (i : ℕ) :
    (P.reverseSides.splitDigitRaw S k (!s) ((P.reverseSidesReindex S k s).perm k i)).1=
      (P.splitDigitRaw S k s i).1 := by
  unfold splitDigitRaw
  rw [P.reverseSidesReindex_child S k k s i]
  unfold reverseSidesDigit
  rw [dite_eq_left rfl]
  cases s <;> simp only [Equiv.trans_apply] <;>
    exact congrArg Subtype.val (transport_thrice _ _ _ _ _)

theorem reverseSidesClassDigit_read (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (s : Bool) (i : ℕ) :
    P.reverseSides.classDigitRaw S k r h (!s) ((P.reverseSidesReindex S k s).perm r i)=
      P.reverseSidesFirstDigit s (P.classDigitRaw S k r h s i) := by
  unfold classDigitRaw
  rw [P.reverseSidesReindex_child S k r s i]
  have hn : r.1≠k.1 := (h.symm ▸ lt_add_one k.1).ne'
  unfold reverseSidesDigit
  rw [dite_eq_right hn,dite_eq_left h]
  change Equiv.cast _ (Equiv.cast _ (P.reverseSidesFirstDigit s (Equiv.cast _ _))) = _
  exact transport_symm _ _ _

theorem reverseSidesExtraDigit_read (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+2) (s : Bool) (he : P.extra s=true) (i : ℕ) :
    P.reverseSides.extraDigitRaw S k r h (!s) ((P.reverseSides_extra s).trans he)
      ((P.reverseSidesReindex S k s).perm r i)=P.extraDigitRaw S k r h s he i := by
  unfold extraDigitRaw
  rw [P.reverseSidesReindex_child S k r s i]
  have hs : k.1+1<r.1 := by rw [h,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
  have hn : r.1≠k.1 := ((lt_add_one k.1).trans hs).ne'
  have hm : r.1≠k.1+1 := hs.ne'
  unfold reverseSidesDigit
  rw [dite_eq_right hn,dite_eq_right hm]
  exact transport_twice _ _ _ _

def reverseVertexOwner (H : Bool→ℕ≃ℕ) : PrintedVertexOwner→PrintedVertexOwner
  | .prefix i=>.prefix i
  | .sharedSplit p i=>.sharedSplit p i
  | .side s i=>.side (!s) (H s i)

theorem reverseVertexOwner_inj (H : Bool→ℕ≃ℕ) : Injective (reverseVertexOwner H) := by
  intro x y h
  cases x <;> cases y <;> simp_all [reverseVertexOwner]
  obtain ⟨rfl,h⟩ := h
  exact (H _).injective h

theorem reverseSidesReindex_vertexOwner (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (s : Bool) (i : ℕ) :
    P.reverseSides.vertexOwner S k r (!s) ((P.reverseSidesReindex S k s).perm r i) =
      reverseVertexOwner (fun t=>(P.reverseSidesReindex S k t).perm r) (P.vertexOwner S k r s i) := by
  by_cases hr : r.1<k.1
  · simp [PairWindowSpec.vertexOwner,hr,P.reverseSidesReindex_below S k r s hr,reverseVertexOwner]
  by_cases hk : r=k
  · subst r
    have hk' : k.1≤k.1+2 := by
      rw [← one_add_one_eq_two,←add_assoc]
      exact ((lt_add_one _).trans (lt_add_one _)).le
    simp only [vertexOwner,hr,ite_false,ite_true,P.reverseSidesSplitDigit_val,
      P.reverseSidesReindex_boundaryParent S gap k k s hk']
    cases (P.splitDigitRaw S k s i).1 <;> rfl
  · simp [PairWindowSpec.vertexOwner,hr,hk,reverseVertexOwner]

def reverseFirstKey (c : PrintedFirstClassKey) : PrintedFirstClassKey :=
   (c.1,c.2.1.op,c.2.2)

theorem reverseFirstKey_inj : Injective reverseFirstKey := by
  intro x y h
  have hh := congrArg reverseFirstKey h
  simpa [reverseFirstKey] using hh

theorem reverseSidesReindex_firstKey (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (h : r.1=k.1+1) (s : Bool) (i : ℕ) :
    P.reverseSides.firstClassKey S k r h (!s) ((P.reverseSidesReindex S k s).perm r i) =
      reverseFirstKey (P.firstClassKey S k r h s i) := by
  simp [PairWindowSpec.firstClassKey,reverseFirstKey,P.reverseSidesClassDigit_read S k r h s i,
    P.reverseSidesReindex_boundaryParent S gap k r s (windowFirst_le_second k r h) i]

theorem reverseSidesReindex_extraKey (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (h : r.1=k.1+2) (s : Bool)
    (he : P.extra s=true) (i : ℕ) :
    P.reverseSides.extraClassKey S k r h (!s) ((P.reverseSides_extra s).trans he)
      ((P.reverseSidesReindex S k s).perm r i) = P.extraClassKey S k r h s he i := by
  simp [PairWindowSpec.extraClassKey,P.reverseSidesExtraDigit_read S k r h s he i,
    P.reverseSidesReindex_boundaryParent S gap k r s h.le i]

theorem reverseSidesReindex_twoSided (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (s : Bool) (i : ℕ) :
    (P.reverseSides.classDigitRaw S k r h (!s) ((P.reverseSidesReindex S k s).perm r i)).1.1=.twoSided ↔
      (P.classDigitRaw S k r h s i).1.1=.twoSided := by
  rw [P.reverseSidesClassDigit_read S k r h s i]
  change (P.classDigitRaw S k r h s i).1.1.op=.twoSided ↔ _
  cases (P.classDigitRaw S k r h s i).1.1 <;> decide

def reverseBitOwner (H J : Bool→ℕ≃ℕ) : PrintedPairBitOwner→PrintedPairBitOwner
  | .ordinary b c=>.ordinary (reverseVertexOwner H b) (reverseVertexOwner J c)
  | .classCommon b c=>.classCommon (reverseFirstKey b) (reverseVertexOwner J c)
  | .extraCommon s b c=>.extraCommon (!s) b (reverseVertexOwner J c)

theorem reverseBitOwner_inj (H J : Bool→ℕ≃ℕ) : Injective (reverseBitOwner H J) := by
  intro x y h
  cases x <;> cases y <;>
    simp_all [reverseBitOwner,(reverseVertexOwner_inj H).eq_iff,(reverseVertexOwner_inj J).eq_iff,
      reverseFirstKey_inj.eq_iff]

theorem reverseSidesReindex_bitOwner (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q r : Rank a) (m : PrintedPairEdgeMode k q r)
    (s : Bool) (i j : ℕ) :
    P.reverseSides.bitOwner S k q r m (!s) ((P.reverseSidesReindex S k s).perm r i)
      ((P.reverseSidesReindex S k s).perm q j) =
      reverseBitOwner (fun t=>(P.reverseSidesReindex S k t).perm r)
        (fun t=>(P.reverseSidesReindex S k t).perm q) (P.bitOwner S k q r m s i j) := by
  cases m with
  | ordinary=>simp [PairWindowSpec.bitOwner,reverseBitOwner,P.reverseSidesReindex_vertexOwner S gap]
  | first hr hq=>
    subst q
    have hC :
        P.reverseSides.splitCommonRaw S k (!s) ((P.reverseSidesReindex S k s).perm k j) ↔
        P.splitCommonRaw S k s j := by
      simp only [PairWindowSpec.splitCommonRaw,P.reverseSidesSplitDigit_val]
    by_cases hh : P.splitCommonRaw S k s j <;>
      simp [PairWindowSpec.bitOwner,hC,hh,reverseBitOwner,
        P.reverseSidesReindex_vertexOwner S gap,P.reverseSidesReindex_firstKey S gap]
  | extra hr hq=>
    have hC :
        P.reverseSides.extra (!s)=true ∧
          (P.reverseSides.classDigitRaw S k q hq (!s) ((P.reverseSidesReindex S k s).perm q j)).1.1=.twoSided ↔
        P.extra s=true ∧ (P.classDigitRaw S k q hq s j).1.1=.twoSided := by
      simp only [P.reverseSides_extra,P.reverseSidesReindex_twoSided]
    by_cases hh : P.extra s=true ∧ (P.classDigitRaw S k q hq s j).1.1=.twoSided
    · have hp := hC.mpr hh
      simp only [PairWindowSpec.bitOwner,dite_eq_left hh,dite_eq_left hp,reverseBitOwner,
        P.reverseSidesReindex_vertexOwner S gap]
      rw [P.reverseSidesReindex_extraKey S gap k r hr s hh.1]
    · have hp := hC.not.mpr hh
      simp only [PairWindowSpec.bitOwner,dite_eq_right hh,dite_eq_right hp,reverseBitOwner,
        P.reverseSidesReindex_vertexOwner S gap]

end PairWindowSpec

def PrintedPairOccurrence.reverseSides {a : Ordinal.{u}} : Equiv.Perm (PrintedPairOccurrence a) where
  toFun
    | .base s r h i=>.base (!s) r h i
    | .path s r h i=>.path (!s) r h i
    | .bit s q r h i j=>.bit (!s) q r h i j
  invFun
    | .base s r h i=>.base (!s) r h i
    | .path s r h i=>.path (!s) r h i
    | .bit s q r h i j=>.bit (!s) q r h i j
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

namespace PairWindowSpec
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def reverseSidesOccurrence (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    Equiv.Perm (PrintedPairOccurrence a) :=
   (PrintedPairOccurrence.reindex (fun s=>(P.reverseSidesReindex S k s).perm)).trans
     PrintedPairOccurrence.reverseSides

theorem reverseSidesOccurrence_owners (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) (x y : PrintedPairOccurrence a) :
    P.reverseSides.occurrenceOwner S k (P.reverseSidesOccurrence S k x)=
      P.reverseSides.occurrenceOwner S k (P.reverseSidesOccurrence S k y) ↔
        P.occurrenceOwner S k x=P.occurrenceOwner S k y := by
  cases x <;> cases y <;> simp only [reverseSidesOccurrence,PrintedPairOccurrence.reindex,
    PrintedPairOccurrence.reverseSides,Equiv.trans_apply,Equiv.coe_fn_mk,occurrenceOwner,reduceCtorEq,
    PrintedPairOwner.base.injEq,PrintedPairOwner.path.injEq,PrintedPairOwner.bit.injEq]
  · rename_i r _ _ _ r' _ _
    by_cases h : r=r'
    · subst r'
      simp [P.reverseSidesReindex_vertexOwner S gap, (reverseVertexOwner_inj _).eq_iff]
    · simp [h]
  · rename_i r _ _ _ r' _ _
    by_cases h : r=r'
    · subst r'
      simp [P.reverseSidesReindex_vertexOwner S gap, (reverseVertexOwner_inj _).eq_iff]
    · simp [h]
  · rename_i q r hr _ _ _ q' r' hr' _ _
    by_cases h : r=r'
    · subst r'
      have hq := occurrencePredUnique hr hr'
      subst q'
      simp [P.reverseSidesReindex_bitOwner S gap, (reverseBitOwner_inj _ _).eq_iff]
    · simp [h]

theorem normalizedOccurrenceRead_swap {P Q : PairWindowSpec} (S : PrintedSchedule L a)
    (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S)) (x : PrintedPairOccurrence a) :
    Q.normalizedOccurrenceRead S k (fun s=>z (!s)) (PrintedPairOccurrence.reverseSides x)=
      P.normalizedOccurrenceRead S k z x := by
  cases x <;> simp only [PrintedPairOccurrence.reverseSides,Equiv.coe_fn_mk,
    PairWindowSpec.normalizedOccurrenceRead,PairWindowSpec.occurrenceOwner,PrintedPairOwner.fill,
    occurrenceReadRaw,Bool.not_not]

theorem reverseSidesOccurrence_read (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (x : PrintedPairOccurrence a) :
    P.reverseSides.normalizedOccurrenceRead S k
        (fun s=>(P.reverseSidesReindex S k (!s)).map (z (!s))) (P.reverseSidesOccurrence S k x)=
      actualPairOccurrenceWarp S (P.reverseSidesReindex S k) x (P.normalizedOccurrenceRead S k z x) := by
  unfold reverseSidesOccurrence
  rw [Equiv.trans_apply,normalizedOccurrenceRead_swap (P:=P) (Q:=P.reverseSides) S k
    (fun s=>(P.reverseSidesReindex S k s).map (z s))]
  exact P.normalizedOccurrenceRead_reindex S k z (P.reverseSidesReindex S k) x

theorem reverseSidesRaw_compatible (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S)) :
    P.reverseSides.PhysicalPairCompatible S k
      (fun s=>(P.reverseSidesReindex S k (!s)).map (z (!s)))↔
      P.PhysicalPairCompatible S k z := by
  have hPre (r : Rank a) (hr : r.1<k.1) :
      (P.reverseSidesReindex S k false).perm r=(P.reverseSidesReindex S k true).perm r := by
    rw [P.reverseSidesReindex_below S k r false hr,P.reverseSidesReindex_below S k r true hr]
  rw [physicalPairCompatible_normalized,physicalPairCompatible_normalized]
  constructor
  · intro h x y he
    have h' := h (P.reverseSidesOccurrence S k x) (P.reverseSidesOccurrence S k y)
      ((P.reverseSidesOccurrence_owners S gap k x y).mpr he)
    rw [P.reverseSidesOccurrence_read S k z x,P.reverseSidesOccurrence_read S k z y,
      P.actualPairOccurrenceWarp_constant S k (P.reverseSidesReindex S k) hPre x y he] at h'
    exact (actualPairOccurrenceWarp S (P.reverseSidesReindex S k) y).injective h'
  · intro h x y he
    obtain ⟨x,rfl⟩ := (P.reverseSidesOccurrence S k).surjective x
    obtain ⟨y,rfl⟩ := (P.reverseSidesOccurrence S k).surjective y
    have he' := (P.reverseSidesOccurrence_owners S gap k x y).mp he
    rw [P.reverseSidesOccurrence_read S k z x,P.reverseSidesOccurrence_read S k z y,
      P.actualPairOccurrenceWarp_constant S k (P.reverseSidesReindex S k) hPre x y he',h x y he']

def printedSideSwap : Equiv.Perm Bool :=
  ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

def reverseSidesAmbient (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    (Bool→Diagram (printedDiagramSpec S)) ≃ₜ (Bool→Diagram (printedDiagramSpec S)) :=
  (Homeomorph.piCongrRight (fun s=>(P.reverseSidesReindex S k s).homeomorph)).trans
    (Homeomorph.piCongrLeft (Y:=fun _=>Diagram (printedDiagramSpec S)) printedSideSwap)

theorem reverseSidesAmbient_apply (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (s : Bool) :
    P.reverseSidesAmbient S k z s=(P.reverseSidesReindex S k (!s)).map (z (!s)) := by
  have e : printedSideSwap (!s)=s := Bool.not_not s
  unfold reverseSidesAmbient
  rw [Homeomorph.trans_apply]
  conv_lhs => rw [←e,Homeomorph.piCongrLeft_apply_apply]
  rfl

def reverseSidesChart (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) :
    P.ExactPairChart S k ≃ₜ P.reverseSides.ExactPairChart S k :=
  (P.chartRawHomeomorph S k).trans
    (((P.reverseSidesAmbient S k).subtype
      (fun z=>by
        rw [show P.reverseSidesAmbient S k z=(fun s=>(P.reverseSidesReindex S k (!s)).map (z (!s)))
          from funext (P.reverseSidesAmbient_apply S k z)]
        exact (P.reverseSidesRaw_compatible S gap k z).symm)).trans
      (P.reverseSides.chartRawHomeomorph S k).symm)

theorem reverseSidesChart_read (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) (z : P.ExactPairChart S k) (s : Bool) :
    P.reverseSides.exactChartDiagram S k s (P.reverseSidesChart S gap k z) =
      (P.reverseSidesReindex S k (!s)).map (P.exactChartDiagram S k (!s) z) := by
  let z' : {z // P.reverseSides.PhysicalPairCompatible S k z} :=
    ⟨P.reverseSidesAmbient S k (fun s=>P.exactChartDiagram S k s z),by
      rw [show P.reverseSidesAmbient S k (fun s=>P.exactChartDiagram S k s z)=
        (fun s=>(P.reverseSidesReindex S k (!s)).map (P.exactChartDiagram S k (!s) z)) from
        funext (P.reverseSidesAmbient_apply S k _)]
      exact (P.reverseSidesRaw_compatible S gap k _).mpr (P.rawPairCompatible_of_chart S k z)⟩
  change P.reverseSides.exactChartDiagram S k s ((P.reverseSides.chartRawHomeomorph S k).symm z')=_
  exact (congrArg (fun w : {z // P.reverseSides.PhysicalPairCompatible S k z}=>w.1 s)
      ((P.reverseSides.chartRawHomeomorph S k).apply_symm_apply z')).trans
    (P.reverseSidesAmbient_apply S k _ s)

theorem reverseSides_residualAgreement (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (E : Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : Equivalence E) (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y→E x y)
    (hA : {d | E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)}∈residual _) :
    {d | E (P.reverseSides.exactChartDiagram S k false d)
      (P.reverseSides.exactChartDiagram S k true d)}∈residual _ := by
  let W := P.reverseSidesChart S gap k
  have h := (tendsto_residual_of_isOpenMap W.symm.continuous W.symm.isOpenMap).eventually hA
  apply h.mono
  intro d hd
  change E (P.exactChartDiagram S k false (W.symm d)) (P.exactChartDiagram S k true (W.symm d)) at hd
  have hL := hExt ((P.reverseSidesReindex S k true).prefixRelated
    (P.exactChartDiagram S k true (W.symm d)) a)
  have hR := hExt ((P.reverseSidesReindex S k false).prefixRelated
    (P.exactChartDiagram S k false (W.symm d)) a)
  have e := hE.trans (hE.symm hL) (hE.trans (hE.symm hd) hR)
  have eL := P.reverseSidesChart_read S gap k (W.symm d) false
  have eR := P.reverseSidesChart_read S gap k (W.symm d) true
  change P.reverseSides.exactChartDiagram S k false (W (W.symm d)) =
    (P.reverseSidesReindex S k true).map (P.exactChartDiagram S k true (W.symm d)) at eL
  change P.reverseSides.exactChartDiagram S k true (W (W.symm d)) =
    (P.reverseSidesReindex S k false).map (P.exactChartDiagram S k false (W.symm d)) at eR
  rw [W.apply_symm_apply] at eL eR
  rwa [eL,eR]

end PairWindowSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.reverseSidesFirstDigit_class
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.reverseSidesReindex_child
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.reverseSidesReindex_bitOwner
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.reverseSidesRaw_compatible
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.reverseSides_residualAgreement
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def ReindexesAllResidualTests (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) : Prop :=
  ∀ (A : Set (U.leftPair.ExactPairChart S k))
    (B : Set (U.rightPair.ExactPairChart S k))
    (C : Set (IndependentPairData (printedDiagramSpec S) k.1)),
    A∈residual _→B∈residual _→C∈residual _→
      ∃ p : U.ActualAmalgam S k, ∃ d∈A, ∃ f∈B, ∃ h∈C,
      ∃ l r e : Bool→RawReindexing (printedDiagramSpec S),
      (∀ s, (l s).map (U.leftPair.exactChartDiagram S k s p.1.1)=
        U.leftPair.exactChartDiagram S k s d) ∧
      (∀ s, (r s).map (U.rightPair.exactChartDiagram S k s p.1.2)=
        U.rightPair.exactChartDiagram S k s f) ∧
      (e false).map (IndependentPairData.left (independentEndpointView p))=h.left ∧
      (e true).map (IndependentPairData.right (independentEndpointView p))=h.right

theorem noDoubleResidualAgreement (hc : Countable (Iio a))
    (hTests : U.ReindexesAllResidualTests S k)
    (E : Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y},Prefix (printedDiagramSpec S) a x y→E x y)
    (hEarly : ¬ ∃ C : Set (Diagram (printedDiagramSpec S)), C∈residual _ ∧
      ∀ x∈C,∀ y∈C,Prefix (printedDiagramSpec S) k.1 x y→E x y)
    (hBP : BaireMeasurableSet {h : IndependentPairData (printedDiagramSpec S) k.1 | E h.left h.right})
    (hA : {d | E (U.leftPair.exactChartDiagram S k false d)
      (U.leftPair.exactChartDiagram S k true d)}∈residual _)
    (hB : {d | E (U.rightPair.exactChartDiagram S k false d)
      (U.rightPair.exactChartDiagram S k true d)}∈residual _) : False := by
  have hC := independentGenericDisagreement_baire hc S k.1 E hE hExt hEarly hBP
  obtain ⟨p,d,hd,f,hf,m,hm,l,r,e,hl,hr,he0,he1⟩ := hTests _ _ _ hA hB hC
  apply noReindexedAmalgamConflict p E hE (fun _ _ x=>hExt x) l r e
  · rwa [hl false,hl true]
  · rwa [hr false,hr true]
  · rwa [he0,he1]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.noDoubleResidualAgreement
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PairWindowSpec.exactChart_disagreement_from_actual_amalgams
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)] (hc : Countable (Iio a))
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (hActual : ∀ U : CommonMiddleWindow,U.ReindexesAllResidualTests S k)
    (E : Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y→E x y)
    (hEarly : ¬ ∃ C : Set (Diagram (printedDiagramSpec S)), C∈residual _ ∧
      ∀ x∈C,∀ y∈C,Prefix (printedDiagramSpec S) k.1 x y→E x y)
    (hB : ∀ (X : Type (u+1)) [TopologicalSpace X] [PolishSpace X]
      (l r : X→Diagram (printedDiagramSpec S)), Continuous l→Continuous r→
      BaireMeasurableSet {d | E (l d) (r d)}) :
    {d | ¬ E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)}∈residual _ := by
  rcases P.exactChart_agreementDichotomy S gap k E hE hExt hB with hA | hN
  · exfalso
    have hRev := P.reverseSides_residualAgreement S gap k E hE hExt hA
    letI : PolishSpace (RawPrefix (printedDiagramSpec S) k.1) := rawPrefixPolish _ _
    letI : PolishSpace (RawSuffix (printedDiagramSpec S) k.1) := rawSuffixPolish _ _
    letI : PolishSpace (IndependentPairData (printedDiagramSpec S) k.1) :=
      inferInstanceAs (PolishSpace (RawPrefix _ _ × RawSuffix _ _ × RawSuffix _ _))
    have hBP : BaireMeasurableSet {h : IndependentPairData (printedDiagramSpec S) k.1 | E h.left h.right} :=
      hB _ _ _ (IndependentPairData.left_continuous _ _) (IndependentPairData.right_continuous _ _)
    rcases P.distinct with hp | hp
    · let U : CommonMiddleWindow := ⟨P.reverseSides,P,hp,hp⟩
      exact CommonMiddleWindow.noDoubleResidualAgreement hc (hActual U) E hE hExt hEarly hBP hRev hA
    · let U : CommonMiddleWindow := ⟨P,P.reverseSides,hp,hp⟩
      exact CommonMiddleWindow.noDoubleResidualAgreement hc (hActual U) E hE hExt hEarly hBP hA hRev
  · exact hN

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.exactChart_disagreement_from_actual_amalgams