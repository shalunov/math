import IUPrintedPairedReachableExecutionStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Read the actual typed finite match between two raw slots.
An impossible color/kind crossing gives no local record. An
infinite-side class member contributes TWO records, not one:
the prior class equality and the member inside that class. -/
def printedLocalPairFacts {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r : Rank a) (b : Bool) (p : ℕ)
    (u v : (P.childAt k r b).Digit) : List (PrintedLocalMatchCell a×ℕ×ℕ) :=
  if h₀ : r.1<k.1 then
    let E : (P.childAt k r b).Digit ≃ ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r b h₀))
    [(.prefixCell r p,E u,E v)]
  else if h₁ : r=k then
    let e : (P.childAt k r b).Digit ≃ SplitChildDigit (P.privatePart b) :=
      Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r b=.split (P.privatePart b) by
        subst r; simp [PairWindowSpec.childAt]))
    match (e u).1,(e v).1 with
    | .inl i,.inl j => [(.shared p,i,j)]
    | .inr i,.inr j => [(.privateCell b p,i,j)]
    | _,_ => []
  else if h₂ : r.1=k.1+1 then
    let e := printedChildAtFirst P k r b h₂
    let x := e u
    let y := e v
    if hs : (!(P.privatePart b))=true then [(.firstClass p x.1.1,x.2.1,y.2.1)]
    else
      let raw₁ := classMemberRaw x.1.1 (fun t=> !(P.privatePart t)) b x.1.2.2 (Bool.eq_false_of_not_eq_true hs)
      let raw₂ := classMemberRaw y.1.1 (fun t=> !(P.privatePart t)) b y.1.2.2 (Bool.eq_false_of_not_eq_true hs)
      [(.firstClass p x.1.1,x.2.1,y.2.1),(.firstMember b p x.1.1 x.2.1,raw₁.symm x.2.2,raw₂.symm y.2.2)]
  else if h₃ : r.1=k.1+2 ∧ P.extra b=true then
    let e := printedChildAtExtra P k r b h₃.1 h₃.2
    [(.extraClass b p,(e u).1,(e v).1),(.extraMember b p (e u).1,(e u).2,(e v).2)]
  else
    let e := printedChildAtPlain P k r b h₁ h₂ h₃
    [(.ordinary b r p,e u,e v)]

def printedLocalPairCompatible {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r : Rank a) (b : Bool)
    (u v : (P.childAt k r b).Digit) : Prop :=
  if h₁ : r=k then
    let e : (P.childAt k r b).Digit ≃ SplitChildDigit (P.privatePart b) :=
      Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r b=.split (P.privatePart b) by
        subst r; simp [PairWindowSpec.childAt]))
    (∃ i,(e u).1=.inl i) ↔ (∃ i,(e v).1=.inl i)
  else if h₂ : r.1=k.1+1 then
    let e := printedChildAtFirst P k r b h₂
    (e u).1=(e v).1
  else True

/-- Data-free well-formed child pairing follows from the literal
split and two-sided-kind tests of a legal motion. -/
theorem PairWindowSpec.PhysicalPairMotion.localPairCompatible {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (r : Rank a) (b : Bool) (i : ℕ) :
    printedLocalPairCompatible P k r b
      (actualPairRankPosition S P k r b i).2
      (actualPairRankPosition S P k r b ((M.side b).perm r i)).2 := by
  unfold printedLocalPairCompatible
  by_cases h₁ : r=k
  · subst r
    rw [dite_eq_left rfl]
    exact (M.split b i).symm
  rw [dite_eq_right h₁]
  by_cases h₂ : r.1=k.1+1
  · rw [dite_eq_left h₂]
    let e := printedChildAtFirst P k r b h₂
    let x := e (actualPairRankPosition S P k r b i).2
    let y := e (actualPairRankPosition S P k r b ((M.side b).perm r i)).2
    change x.1=y.1
    apply Subtype.ext
    have h := M.twoSided r h₂ b i
    change y.1.1=.twoSided ↔ x.1.1=.twoSided at h
    have hx : x.1.1.incident b=true := x.1.2.2
    have hy : y.1.1.incident b=true := y.1.2.2
    generalize (x.1.1) = X at h hx ⊢
    generalize (y.1.1) = Y at h hy ⊢
    cases b <;> cases X <;> cases Y <;> simp_all [SplitClassKind.incident]
  · rw [dite_eq_right h₂]
    trivial

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.localPairCompatible



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.PhysicalPairMotion.firstKind_preserved {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k r : Rank a}
    (M : P.PhysicalPairMotion S k) (hr : r.1=k.1+1) (b : Bool) (i : ℕ) :
    (P.classDigitRaw S k r hr b ((M.side b).perm r i)).1.1=
      (P.classDigitRaw S k r hr b i).1.1 := by
  have h := M.localPairCompatible r b i
  unfold printedLocalPairCompatible at h
  have hn : r≠k := fun e=> (lt_add_one k.1).ne ((congrArg Subtype.val e).symm.trans hr)
  rw [dite_eq_right hn,dite_eq_left hr] at h
  exact (congrArg Subtype.val h).symm

/-- A typewise first-class record is a partial bijection on
its class digits. Equality is read at the actual old and new
parent, including comparisons across the two sides. -/
theorem PairWindowSpec.PhysicalPairMotion.firstDigitClass_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k r : Rank a}
    (M : P.PhysicalPairMotion S k) (gap : PrintedWidthTwo (L:=L) a)
    (hr : r.1=k.1+1) (b d : Bool) (i j : ℕ)
    (hp : pairRawParentKey P S k r b i=pairRawParentKey P S k r d j)
    (hk : (P.classDigitRaw S k r hr b i).1.1=(P.classDigitRaw S k r hr d j).1.1) :
    (P.classDigitRaw S k r hr b ((M.side b).perm r i)).2.1=
      (P.classDigitRaw S k r hr d ((M.side d).perm r j)).2.1 ↔
    (P.classDigitRaw S k r hr b i).2.1=(P.classDigitRaw S k r hr d j).2.1 := by
  have hd (p : ParentSpec r) (h : (scheduleNode S r).parent=some p) : p.rank.1.1<k.1 :=
    printedParent_below_window S gap k r (windowFirst_le_second k r hr) p h
  have hp' : pairRawParentKey P S k r b ((M.side b).perm r i)=
      pairRawParentKey P S k r d ((M.side d).perm r j) :=
    (P.raw_motion_parentKey_iff S k r M.side M.sharedPrefix hd b d i j).2 hp
  have hk' : (P.classDigitRaw S k r hr b ((M.side b).perm r i)).1.1=
      (P.classDigitRaw S k r hr d ((M.side d).perm r j)).1.1 :=
    (M.firstKind_preserved hr b i).trans (hk.trans (M.firstKind_preserved hr d j).symm)
  have hCut (s t : ℕ) (H : pairRawParentKey P S k r b s=pairRawParentKey P S k r d t)
      (K : (P.classDigitRaw S k r hr b s).1.1=(P.classDigitRaw S k r hr d t).1.1) :
      P.firstClassKey S k r hr b s=P.firstClassKey S k r hr d t ↔
        (P.classDigitRaw S k r hr b s).2.1=(P.classDigitRaw S k r hr d t).2.1 := by
    change ((pairRawParentKey P S k r b s,(P.classDigitRaw S k r hr b s).1.1,
      (P.classDigitRaw S k r hr b s).2.1) =
      (pairRawParentKey P S k r d t,(P.classDigitRaw S k r hr d t).1.1,
        (P.classDigitRaw S k r hr d t).2.1)) ↔ _
    simp only [Prod.mk.injEq,H,K,true_and]
  exact (hCut _ _ hp' hk').symm.trans ((M.first r hr b d i j).trans (hCut _ _ hp hk))

/-- The extra-class read does not contain a member number. Two
equal old parent slots have equal actual new parents. -/
theorem PairWindowSpec.PhysicalPairMotion.extraDigitClass_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k r : Rank a}
    (M : P.PhysicalPairMotion S k) (gap : PrintedWidthTwo (L:=L) a)
    (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (i j : ℕ)
    (hp : pairRawParentKey P S k r b i=pairRawParentKey P S k r b j) :
    (P.extraDigitRaw S k r hr b hb ((M.side b).perm r i)).1=
      (P.extraDigitRaw S k r hr b hb ((M.side b).perm r j)).1 ↔
    (P.extraDigitRaw S k r hr b hb i).1=(P.extraDigitRaw S k r hr b hb j).1 := by
  have hd (p : ParentSpec r) (h : (scheduleNode S r).parent=some p) : p.rank.1.1<k.1 :=
    printedParent_below_window S gap k r hr.le p h
  have hp' : pairRawParentKey P S k r b ((M.side b).perm r i)=
      pairRawParentKey P S k r b ((M.side b).perm r j) :=
    (P.raw_motion_parentKey_iff S k r M.side M.sharedPrefix hd b b i j).2 hp
  have hCut (s t : ℕ) (H : pairRawParentKey P S k r b s=pairRawParentKey P S k r b t) :
      P.extraClassKey S k r hr b hb s=P.extraClassKey S k r hr b hb t ↔
        (P.extraDigitRaw S k r hr b hb s).1=(P.extraDigitRaw S k r hr b hb t).1 := by
    change ((pairRawParentKey P S k r b s,(P.extraDigitRaw S k r hr b hb s).1)=
      (pairRawParentKey P S k r b t,(P.extraDigitRaw S k r hr b hb t).1)) ↔ _
    simp only [Prod.mk.injEq,H,true_and]
  exact (hCut _ _ hp').symm.trans ((M.extra r hr b hb i j).trans (hCut _ _ hp))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.firstDigitClass_iff
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.extraDigitClass_iff



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.PhysicalPairMotion.sameSide_parentKey_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k r : Rank a} (M : P.PhysicalPairMotion S k) (b : Bool) (i j : ℕ) :
    pairRawParentKey P S k r b ((M.side b).perm r i)=pairRawParentKey P S k r b ((M.side b).perm r j) ↔
      pairRawParentKey P S k r b i=pairRawParentKey P S k r b j := by
  cases hp : (scheduleNode S r).parent with
  | none =>
    unfold pairRawParentKey
    simp only [actualPairRankPosition,NodeChart.pairPosition_parentSlot]
    exact ⟨fun _ => printedNodePhysicalParent_none _ hp i j,
      fun _ => printedNodePhysicalParent_none _ hp _ _⟩
  | some p =>
    have hs := ((printedDiagramAddressData S).nodeParent r).trans hp
    unfold pairRawParentKey
    rw [actualPairRankPosition_parent S P k r b p hs,actualPairRankPosition_parent S P k r b p hs,
      actualPairRankPosition_parent S P k r b p hs,actualPairRankPosition_parent S P k r b p hs,
      (M.side b).parent r p hs,(M.side b).parent r p hs,Equiv.apply_eq_iff_eq]

/-- At the same physical parent, equality of the whole local
child digit is precisely equality of actual roster positions. -/
theorem printed_fullChildCoordinate_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (b : Bool) (i j : ℕ)
    (hp : pairRawParentKey P S k r b i=pairRawParentKey P S k r b j) :
    (actualPairRankPosition S P k r b i).2=(actualPairRankPosition S P k r b j).2 ↔ i=j := by
  constructor
  · intro h
    apply (actualPairRankPosition S P k r b).injective
    exact Prod.ext ((scheduleNode S r).physicalParentCode.injective hp) h
  · rintro rfl
    rfl

theorem PairWindowSpec.PhysicalPairMotion.sameSide_fullChildDigit_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k r : Rank a} (M : P.PhysicalPairMotion S k) (b : Bool) (i j : ℕ)
    (hp : pairRawParentKey P S k r b i=pairRawParentKey P S k r b j) :
    (actualPairRankPosition S P k r b ((M.side b).perm r i)).2=
      (actualPairRankPosition S P k r b ((M.side b).perm r j)).2 ↔
    (actualPairRankPosition S P k r b i).2=(actualPairRankPosition S P k r b j).2 := by
  have hm := M.sameSide_parentKey_iff (r:=r) b i j
  rw [printed_fullChildCoordinate_iff S P k r b _ _ (hm.2 hp),
    printed_fullChildCoordinate_iff S P k r b _ _ hp, Equiv.apply_eq_iff_eq]

theorem printed_plainChild_slot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (b : Bool) (i : ℕ)
    (h : P.childAt k r b=.plain) :
    (PairChildSpec.plain.numbering).symm
      ((Equiv.cast (congrArg PairChildSpec.Digit h) : (P.childAt k r b).Digit ≃ ℕ)
        (actualPairRankPosition S P k r b i).2)=(scheduleNode S r).slot i := by
  unfold actualPairRankPosition
  rw [NodeChart.pairPosition_slot]
  let hAux (C : PairChildSpec) (e : C=.plain) (i : ℕ) :
      (PairChildSpec.plain.numbering).symm
        ((Equiv.cast (congrArg PairChildSpec.Digit e) : C.Digit ≃ ℕ) (C.numbering i))=i := by
    subst C
    exact (PairChildSpec.plain.numbering).symm_apply_apply i
  exact hAux _ h _

/-- Below the split both sides move the same actual raw index.
Consequently the prefix-child digits agree across either side
if and only if the transported prefix-child digits agree. -/
theorem PairWindowSpec.PhysicalPairMotion.prefixChildSlot_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k r : Rank a} (M : P.PhysicalPairMotion S k) (b d : Bool) (i j : ℕ)
    (hr : r.1<k.1) (hp : pairRawParentKey P S k r b i=pairRawParentKey P S k r d j) :
    (scheduleNode S r).slot ((M.side b).perm r i)=(scheduleNode S r).slot ((M.side d).perm r j) ↔
      (scheduleNode S r).slot i=(scheduleNode S r).slot j := by
  have side (s : Bool) : (M.side s).perm r=(M.side false).perm r := by
    cases s
    · rfl
    · exact (M.sharedPrefix r hr).symm
  rw [side b,side d]
  have hp' : pairRawParentKey P S k r false i=pairRawParentKey P S k r false j := by
    unfold pairRawParentKey at hp ⊢
    simpa only [actualPairRankPosition,NodeChart.pairPosition_parentSlot] using hp
  let e : (P.childAt k r false).Digit ≃ ℕ :=
    (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r false hr))).trans
      PairChildSpec.plain.numbering.symm
  have hRead (i : ℕ) : e (actualPairRankPosition S P k r false i).2=(scheduleNode S r).slot i :=
    printed_plainChild_slot S P k r false i (P.childAt_belowSplit k r false hr)
  rw [←hRead ((M.side false).perm r i),←hRead ((M.side false).perm r j),
    ←hRead i,←hRead j,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq]
  exact M.sameSide_fullChildDigit_iff false i j hp'

/-- A shared split-child comparison is a true physical vertex
owner comparison, even when the raw enumerated indices differ. -/
theorem PairWindowSpec.PhysicalPairMotion.sharedSplitChild_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} (M : P.PhysicalPairMotion S k) (gap : PrintedWidthTwo (L:=L) a)
    (b d : Bool) (i j : ℕ)
    (hp : pairRawParentKey P S k k b i=pairRawParentKey P S k k d j)
    (hi : P.splitCommonRaw S k b i) (hj : P.splitCommonRaw S k d j) :
    (P.splitDigitRaw S k b ((M.side b).perm k i)).1=(P.splitDigitRaw S k d ((M.side d).perm k j)).1 ↔
    (P.splitDigitRaw S k b i).1=(P.splitDigitRaw S k d j).1 := by
  have hL (p : ParentSpec k) (h : (scheduleNode S k).parent=some p) : p.rank.1.1<k.1 :=
    printedParent_below_window S gap k k (le_self_add (a:=k.1) (b:=2)) p h
  have hp' : pairRawParentKey P S k k b ((M.side b).perm k i)=pairRawParentKey P S k k d ((M.side d).perm k j) :=
    (P.raw_motion_parentKey_iff S k k M.side M.sharedPrefix hL b d i j).2 hp
  have hCut (x y : ℕ) (hParent : pairRawParentKey P S k k b x=pairRawParentKey P S k k d y)
      (hx : P.splitCommonRaw S k b x) (hy : P.splitCommonRaw S k d y) :
      P.vertexOwner S k k b x=P.vertexOwner S k k d y ↔
      (P.splitDigitRaw S k b x).1=(P.splitDigitRaw S k d y).1 := by
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    unfold PairWindowSpec.vertexOwner
    simp only [lt_irrefl,ite_false,ite_true,hm,hn,PrintedVertexOwner.sharedSplit.injEq,Sum.inl.injEq]
    change (pairRawParentKey P S k k b x=pairRawParentKey P S k k d y ∧ m=n) ↔ m=n
    simp [hParent]
  exact (hCut _ _ hp' ((M.split b i).2 hi) ((M.split d j).2 hj)).symm.trans
    ((M.vertex k b d i j).trans (hCut _ _ hp hi hj))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.prefixChildSlot_iff
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.sharedSplitChild_iff



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedFirstMemberRead (P : PairWindowSpec) (b : Bool) (hb : (!(P.privatePart b))=false)
    (x : FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) b) : ℕ :=
  (classMemberRaw x.1.1 (fun e=> !(P.privatePart e)) b x.1.2.2 hb).symm x.2.2

theorem printedFirstMemberRead_eq_iff (P : PairWindowSpec) (b : Bool) (hb : (!(P.privatePart b))=false)
    (x y : FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) b)
    (hKind : x.1.1=y.1.1) (hClass : x.2.1=y.2.1) :
    printedFirstMemberRead P b hb x=printedFirstMemberRead P b hb y ↔ x=y := by
  obtain ⟨K,i,m⟩ := x
  obtain ⟨K',j,n⟩ := y
  have h : K=K' := Subtype.ext hKind
  subst K'
  change i=j at hClass
  subst j
  constructor
  · intro eq
    have eq' : m=n := (classMemberRaw K.1 (fun e=> !(P.privatePart e)) b K.2.2 hb).symm.injective eq
    cases eq'
    rfl
  · exact congrArg (printedFirstMemberRead P b hb)

theorem PairWindowSpec.PhysicalPairMotion.firstMemberRead_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k r : Rank a} (M : P.PhysicalPairMotion S k) (b : Bool) (i j : ℕ)
    (hr : r.1=k.1+1) (hb : (!(P.privatePart b))=false)
    (hKey : P.firstClassKey S k r hr b i=P.firstClassKey S k r hr b j) :
    printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b ((M.side b).perm r i))=
      printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b ((M.side b).perm r j)) ↔
    printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b i)=
      printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b j) := by
  have hKey' := (M.first r hr b b i j).2 hKey
  have hCut (i j : ℕ) (h : P.firstClassKey S k r hr b i=P.firstClassKey S k r hr b j) :
      printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b i)=
        printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b j) ↔
        (actualPairRankPosition S P k r b i).2=(actualPairRankPosition S P k r b j).2 := by
    have hKind := congrArg (fun x : PrintedFirstClassKey=>x.2.1) h
    have hClass := congrArg (fun x : PrintedFirstClassKey=>x.2.2) h
    rw [printedFirstMemberRead_eq_iff _ _ _ _ _ hKind hClass]
    exact (printedChildAtFirst P k r b hr).apply_eq_iff_eq
  exact (hCut _ _ hKey').trans
    ((M.sameSide_fullChildDigit_iff b i j (congrArg Prod.fst hKey)).trans (hCut _ _ hKey).symm)

theorem PairWindowSpec.PhysicalPairMotion.extraMemberRead_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k r : Rank a} (M : P.PhysicalPairMotion S k) (b : Bool) (i j : ℕ)
    (hr : r.1=k.1+2) (hb : P.extra b=true)
    (hKey : P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j) :
    (P.extraDigitRaw S k r hr b hb ((M.side b).perm r i)).2=
      (P.extraDigitRaw S k r hr b hb ((M.side b).perm r j)).2 ↔
    (P.extraDigitRaw S k r hr b hb i).2=(P.extraDigitRaw S k r hr b hb j).2 := by
  have hKey' := (M.extra r hr b hb i j).2 hKey
  have hCut (i j : ℕ) (h : P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j) :
      (P.extraDigitRaw S k r hr b hb i).2=(P.extraDigitRaw S k r hr b hb j).2 ↔
        (actualPairRankPosition S P k r b i).2=(actualPairRankPosition S P k r b j).2 := by
    have hClass := congrArg Prod.snd h
    rw [←((printedChildAtExtra P k r b hr hb).apply_eq_iff_eq)]
    change (P.extraDigitRaw S k r hr b hb i).2=(P.extraDigitRaw S k r hr b hb j).2 ↔
      P.extraDigitRaw S k r hr b hb i=P.extraDigitRaw S k r hr b hb j
    exact ⟨Prod.ext hClass,congrArg Prod.snd⟩
  exact (hCut _ _ hKey').trans
    ((M.sameSide_fullChildDigit_iff b i j (congrArg Prod.fst hKey)).trans (hCut _ _ hKey).symm)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.firstMemberRead_iff
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.extraMemberRead_iff



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000

/-- A description of all observed integer pairs in each one
actual receiver cell of a legal paired motion. The ordinary
digits use the arbitrary printed numbering, not an assumed
identity enumeration. -/
def PrintedLocalMatchCell.observedPairs {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) : PrintedLocalMatchCell a→Set (ℕ×ℕ)
  | .prefixCell r p => {x | ∃ b i, r.1<k.1 ∧
      pairRawParentKey P S k r b i=p ∧
      x=(PairChildSpec.plain.numbering ((scheduleNode S r).slot i),
        PairChildSpec.plain.numbering ((scheduleNode S r).slot ((M.side b).perm r i)))}
  | .shared p => {x | ∃ b i,pairRawParentKey P S k k b i=p ∧
      (P.splitDigitRaw S k b i).1=.inl x.1 ∧
      (P.splitDigitRaw S k b ((M.side b).perm k i)).1=.inl x.2}
  | .privateCell b p => {x | ∃ i,pairRawParentKey P S k k b i=p ∧
      (P.splitDigitRaw S k b i).1=.inr x.1 ∧
      (P.splitDigitRaw S k b ((M.side b).perm k i)).1=.inr x.2}
  | .firstClass p K => {x | ∃ (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (i : ℕ),
      P.firstClassKey S k r hr b i=(p,K,x.1) ∧
      (P.classDigitRaw S k r hr b ((M.side b).perm r i)).2.1=x.2}
  | .firstMember b p K l => {x | ∃ (r : Rank a) (hr : r.1=k.1+1) (hb : (!(P.privatePart b))=false) (i : ℕ),
      P.firstClassKey S k r hr b i=(p,K,l) ∧
      printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b i)=x.1 ∧
      printedFirstMemberRead P b hb (P.classDigitRaw S k r hr b ((M.side b).perm r i))=x.2}
  | .extraClass b p => {x | ∃ (r : Rank a) (hr : r.1=k.1+2) (hb : P.extra b=true) (i : ℕ),
      P.extraClassKey S k r hr b hb i=(p,x.1) ∧
      (P.extraDigitRaw S k r hr b hb ((M.side b).perm r i)).1=x.2}
  | .extraMember b p l => {x | ∃ (r : Rank a) (hr : r.1=k.1+2) (hb : P.extra b=true) (i : ℕ),
      P.extraClassKey S k r hr b hb i=(p,l) ∧
      (P.extraDigitRaw S k r hr b hb i).2=x.1 ∧
      (P.extraDigitRaw S k r hr b hb ((M.side b).perm r i)).2=x.2}
  | .ordinary b r p => {x | ∃ i,pairRawParentKey P S k r b i=p ∧
      x=(PairChildSpec.plain.numbering ((scheduleNode S r).slot i),
        PairChildSpec.plain.numbering ((scheduleNode S r).slot ((M.side b).perm r i)))}

theorem PairWindowSpec.PhysicalPairMotion.privateSplitChild_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} (M : P.PhysicalPairMotion S k) (b : Bool) (i j : ℕ)
    (hp : pairRawParentKey P S k k b i=pairRawParentKey P S k k b j) :
    (P.splitDigitRaw S k b ((M.side b).perm k i)).1=(P.splitDigitRaw S k b ((M.side b).perm k j)).1 ↔
    (P.splitDigitRaw S k b i).1=(P.splitDigitRaw S k b j).1 := by
  have hp' := (M.sameSide_parentKey_iff (r:=k) b i j).2 hp
  have hCut (x y : ℕ) (h : pairRawParentKey P S k k b x=pairRawParentKey P S k k b y) :
      (P.splitDigitRaw S k b x).1=(P.splitDigitRaw S k b y).1 ↔ x=y :=
    ⟨P.sameSide_splitPositionExt S k b ((scheduleNode S k).physicalParentCode.injective h),
      fun e=>congrArg (fun z=>(P.splitDigitRaw S k b z).1) e⟩
  exact (hCut _ _ hp').trans (((M.side b).perm k).injective.eq_iff.trans (hCut _ _ hp).symm)

theorem PairWindowSpec.PhysicalPairMotion.ordinaryChildSlot_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k r : Rank a} (M : P.PhysicalPairMotion S k) (b : Bool) (i j : ℕ)
    (hp : pairRawParentKey P S k r b i=pairRawParentKey P S k r b j) :
    (scheduleNode S r).slot ((M.side b).perm r i)=(scheduleNode S r).slot ((M.side b).perm r j) ↔
      (scheduleNode S r).slot i=(scheduleNode S r).slot j := by
  have hp' := (M.sameSide_parentKey_iff (r:=r) b i j).2 hp
  have hCut (x y : ℕ) (h : pairRawParentKey P S k r b x=pairRawParentKey P S k r b y) :
      (scheduleNode S r).slot x=(scheduleNode S r).slot y ↔ x=y := by
    have h' : printedNodePhysicalParent (scheduleNode S r) x=printedNodePhysicalParent (scheduleNode S r) y := by
      simpa only [pairRawParentKey,actualPairRankPosition,NodeChart.pairPosition_parentSlot,printedNodePhysicalParent] using h
    exact ⟨printedNode_inj_parent_and_slot _ x y h',
      fun e=>congrArg (scheduleNode S r).slot e⟩
  exact (hCut _ _ hp').trans (((M.side b).perm r).injective.eq_iff.trans (hCut _ _ hp).symm)

/-- Both finite-table uniqueness laws hold on all observations,
not only observations lying in a selected finite chart cylinder. -/
theorem PrintedLocalMatchCell.observedPairs_eq_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (gap : PrintedWidthTwo (L:=L) a)
    (c : PrintedLocalMatchCell a) (x y : ℕ×ℕ)
    (hx : x∈c.observedPairs M) (hy : y∈c.observedPairs M) :
    x.1=y.1 ↔ x.2=y.2 := by
  have hN (s t : ℕ) : PairChildSpec.plain.numbering s=PairChildSpec.plain.numbering t ↔ s=t :=
    (PairChildSpec.plain.numbering).injective.eq_iff
  cases c with
  | prefixCell r p =>
    obtain ⟨b,i,hr,hp,rfl⟩ := hx
    obtain ⟨d,j,_,hq,rfl⟩ := hy
    change PairChildSpec.plain.numbering ((scheduleNode S r).slot i)=
        PairChildSpec.plain.numbering ((scheduleNode S r).slot j) ↔
      PairChildSpec.plain.numbering ((scheduleNode S r).slot ((M.side b).perm r i))=
        PairChildSpec.plain.numbering ((scheduleNode S r).slot ((M.side d).perm r j))
    rw [hN,hN]
    exact (M.prefixChildSlot_iff b d i j hr (hp.trans hq.symm)).symm
  | shared p =>
    obtain ⟨b,i,hp,hi,Hi⟩ := hx
    obtain ⟨d,j,hq,hj,Hj⟩ := hy
    have hh := M.sharedSplitChild_iff gap b d i j (hp.trans hq.symm) ⟨x.1,hi⟩ ⟨y.1,hj⟩
    rw [hi,hj,Hi,Hj,Sum.inl.injEq,Sum.inl.injEq] at hh
    exact hh.symm
  | privateCell b p =>
    obtain ⟨i,hp,hi,Hi⟩ := hx
    obtain ⟨j,hq,hj,Hj⟩ := hy
    have hh := M.privateSplitChild_iff b i j (hp.trans hq.symm)
    rw [hi,hj,Hi,Hj,Sum.inr.injEq,Sum.inr.injEq] at hh
    exact hh.symm
  | firstClass p K =>
    obtain ⟨r,hr,b,i,hp,hx⟩ := hx
    obtain ⟨t,ht,d,j,hq,hy⟩ := hy
    have e : t=r := Subtype.ext (ht.trans hr.symm)
    subst t
    have hh := M.firstDigitClass_iff gap hr b d i j
      ((congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm)
      ((congrArg (fun x : PrintedFirstClassKey=>x.2.1) hp).trans
        (congrArg (fun x : PrintedFirstClassKey=>x.2.1) hq).symm)
    have hI : (P.classDigitRaw S k r hr b i).2.1=x.1 := congrArg (fun x : PrintedFirstClassKey=>x.2.2) hp
    have hJ : (P.classDigitRaw S k r hr d j).2.1=y.1 := congrArg (fun x : PrintedFirstClassKey=>x.2.2) hq
    simpa only [hx,hy,hI,hJ] using hh.symm
  | firstMember b p K l =>
    obtain ⟨r,hr,hb,i,hp,hi,Hi⟩ := hx
    obtain ⟨t,ht,hc,j,hq,hj,Hj⟩ := hy
    have e : t=r := Subtype.ext (ht.trans hr.symm)
    subst t
    have hh := M.firstMemberRead_iff b i j hr hb (hp.trans hq.symm)
    simpa only [hi,hj,Hi,Hj] using hh.symm
  | extraClass b p =>
    obtain ⟨r,hr,hb,i,hp,hi⟩ := hx
    obtain ⟨t,ht,hc,j,hq,hj⟩ := hy
    have e : t=r := Subtype.ext (ht.trans hr.symm)
    subst t
    have hh := M.extraDigitClass_iff gap hr b hb i j
      ((congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm)
    have hI : (P.extraDigitRaw S k r hr b hb i).1=x.1 := congrArg Prod.snd hp
    have hJ : (P.extraDigitRaw S k r hr b hb j).1=y.1 := congrArg Prod.snd hq
    simpa only [hi,hj,hI,hJ] using hh.symm
  | extraMember b p l =>
    obtain ⟨r,hr,hb,i,hp,hi,Hi⟩ := hx
    obtain ⟨t,ht,hc,j,hq,hj,Hj⟩ := hy
    have e : t=r := Subtype.ext (ht.trans hr.symm)
    subst t
    have hh := M.extraMemberRead_iff b i j hr hb (hp.trans hq.symm)
    simpa only [hi,hj,Hi,Hj] using hh.symm
  | ordinary b r p =>
    obtain ⟨i,hp,rfl⟩ := hx
    obtain ⟨j,hq,rfl⟩ := hy
    change PairChildSpec.plain.numbering ((scheduleNode S r).slot i)=
        PairChildSpec.plain.numbering ((scheduleNode S r).slot j) ↔
      PairChildSpec.plain.numbering ((scheduleNode S r).slot ((M.side b).perm r i))=
        PairChildSpec.plain.numbering ((scheduleNode S r).slot ((M.side b).perm r j))
    rw [hN,hN]
    exact (M.ordinaryChildSlot_iff b i j (hp.trans hq.symm)).symm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedLocalMatchCell.observedPairs_eq_iff



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem TypedPairFinitePackets.legalLocalGraph_of_pairFacts {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (k r : Rank a) (b : Bool) (p : ℕ)
    (u v : (P.childAt k r b).Digit) (hKind : printedLocalPairCompatible P k r b u v)
    (h : ∀ d∈printedLocalPairFacts P k r b p u v,d∈B.facts) :
    B.legalLocalGraph P k r b p u v := by
  unfold legalLocalGraph
  by_cases h₀ : r.1<k.1
  · rw [dite_eq_left h₀]
    let e : (P.childAt k r b).Digit ≃ ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r b h₀))
    have he := h ⟨.prefixCell r p,e u,e v⟩ (by rw [printedLocalPairFacts,dite_eq_left h₀]; exact List.mem_cons_self)
    exact he
  rw [dite_eq_right h₀]
  by_cases h₁ : r=k
  · subst r
    rw [dite_eq_left rfl]
    unfold printedLocalPairCompatible at hKind
    rw [dite_eq_left rfl] at hKind
    let e := printedChildAtSplit P k b
    change (∃ i,(e u).1=.inl i) ↔ (∃ i,(e v).1=.inl i) at hKind
    change finiteTypedSplitGraph (B.commonSplit p) (B.privateSplit b p) (e u) (e v)
    unfold finiteTypedSplitGraph
    cases hU : (e u).1 <;> cases hV : (e v).1
    · rename_i i j
      apply h ⟨.shared p,i,j⟩
      rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_left rfl]
      change _ ∈ (match (e u).1,(e v).1 with
        | .inl i,.inl j=>[(PrintedLocalMatchCell.shared (a:=a) p,i,j)]
        | .inr i,.inr j=>[(PrintedLocalMatchCell.privateCell (a:=a) b p,i,j)]
        | _,_=>[])
      rw [hU,hV]
      exact List.mem_cons_self
    · obtain ⟨j,hj⟩ := hKind.1 ⟨_,hU⟩
      exact (Sum.inr_ne_inl (hV.symm.trans hj)).elim
    · obtain ⟨i,hi⟩ := hKind.2 ⟨_,hV⟩
      exact (Sum.inr_ne_inl (hU.symm.trans hi)).elim
    · rename_i i j
      apply h ⟨.privateCell b p,i,j⟩
      rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_left rfl]
      change _ ∈ (match (e u).1,(e v).1 with
        | .inl i,.inl j=>[(PrintedLocalMatchCell.shared (a:=a) p,i,j)]
        | .inr i,.inr j=>[(PrintedLocalMatchCell.privateCell (a:=a) b p,i,j)]
        | _,_=>[])
      rw [hU,hV]
      exact List.mem_cons_self
  rw [dite_eq_right h₁]
  by_cases h₂ : r.1=k.1+1
  · rw [dite_eq_left h₂]
    let e := printedChildAtFirst P k r b h₂
    let sig := fun b=> !(P.privatePart b)
    unfold printedLocalPairCompatible at hKind
    rw [dite_eq_right h₁,dite_eq_left h₂] at hKind
    change (e u).1=(e v).1 at hKind
    change (∃ t : ActiveClassKind P.occurs b,∃ i j : ℕ,(i,j)∈(B.firstClasses p t.1).graph ∧
      ((∃ hs : sig b=true,∃ m : printedMemberOnSide t.1 sig b,e u=⟨t,i,m⟩ ∧ e v=⟨t,j,m⟩) ∨
      ∃ hs : sig b=false,∃ l m : ℕ,(l,m)∈(B.firstMembers b p t.1 i).graph ∧
        e u=⟨t,i,classMemberRaw t.1 sig b t.2.2 hs l⟩ ∧
        e v=⟨t,j,classMemberRaw t.1 sig b t.2.2 hs m⟩))
    generalize hU : e u=x
    generalize hV : e v=y
    rw [hU,hV] at hKind
    obtain ⟨K,i,l⟩ := x
    obtain ⟨K',j,m⟩ := y
    change K=K' at hKind
    subst K'
    have hList : printedLocalPairFacts P k r b p u v=
        if hs : sig b=true then [(PrintedLocalMatchCell.firstClass p K.1,i,j)]
        else [(PrintedLocalMatchCell.firstClass p K.1,i,j),
          (PrintedLocalMatchCell.firstMember b p K.1 i,
            (classMemberRaw K.1 sig b K.2.2 (Bool.eq_false_of_not_eq_true hs)).symm l,
            (classMemberRaw K.1 sig b K.2.2 (Bool.eq_false_of_not_eq_true hs)).symm m)] := by
      rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂]
      change (if hs : sig b=true then [(PrintedLocalMatchCell.firstClass (a:=a) p (e u).1.1,(e u).2.1,(e v).2.1)]
        else [(PrintedLocalMatchCell.firstClass (a:=a) p (e u).1.1,(e u).2.1,(e v).2.1),
          (PrintedLocalMatchCell.firstMember (a:=a) b p (e u).1.1 (e u).2.1,
            (classMemberRaw (e u).1.1 sig b (e u).1.2.2 (Bool.eq_false_of_not_eq_true hs)).symm (e u).2.2,
            (classMemberRaw (e v).1.1 sig b (e v).1.2.2 (Bool.eq_false_of_not_eq_true hs)).symm (e v).2.2)])=_
      rw [hU,hV]
    have hc : (i,j)∈(B.firstClasses p K.1).graph := by
      apply h ⟨.firstClass p K.1,i,j⟩
      rw [hList]
      split_ifs <;> exact List.mem_cons_self
    refine ⟨K,i,j,hc,?_⟩
    by_cases hs : sig b=true
    · let : Unique (printedMemberOnSide K.1 sig b) :=
        printedMemberOnSide_singleton K.1 sig b K.2.2 hs
      exact Or.inl ⟨hs,l,rfl,by rw [Subsingleton.elim m l]⟩
    · let hf := Bool.eq_false_of_not_eq_true hs
      let E := classMemberRaw K.1 sig b K.2.2 hf
      let x := E.symm l
      let y := E.symm m
      have hm : (x,y)∈(B.firstMembers b p K.1 i).graph := by
        apply h ⟨.firstMember b p K.1 i,x,y⟩
        rw [hList,dite_eq_right hs]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      refine Or.inr ⟨hf,x,y,hm,?_,?_⟩
      · change (⟨K,i,l⟩ : FirstSuccessorChildDigit P.occurs sig b)=⟨K,i,E x⟩
        rw [E.apply_symm_apply l]
      · change (⟨K,j,m⟩ : FirstSuccessorChildDigit P.occurs sig b)=⟨K,j,E y⟩
        rw [E.apply_symm_apply m]
  rw [dite_eq_right h₂]
  by_cases h₃ : r.1=k.1+2 ∧ P.extra b=true
  · rw [dite_eq_left h₃]
    let e := printedChildAtExtra P k r b h₃.1 h₃.2
    change ((e u).1,(e v).1)∈(B.extraClasses b p).graph ∧
      ((e u).2,(e v).2)∈(B.extraMembers b p (e u).1).graph
    have eList : printedLocalPairFacts P k r b p u v=
        [(.extraClass b p,(e u).1,(e v).1),(.extraMember b p (e u).1,(e u).2,(e v).2)] := by
      rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃]
    rw [eList] at h
    exact ⟨h _ List.mem_cons_self,h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rw [dite_eq_right h₃]
    let e := printedChildAtPlain P k r b h₁ h₂ h₃
    have eList : printedLocalPairFacts P k r b p u v=[(.ordinary b r p,e u,e v)] := by
      rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃]
    rw [eList] at h
    exact h _ List.mem_cons_self

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.legalLocalGraph_of_pairFacts



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

/-- The finite record table is the graph, not just a set of
constraints for an assumed completion. Build one typed partial
packet, with no other facts, using the two local uniqueness
laws and inserting one fresh pair at a time. -/
theorem TypedPairFinitePackets.exists_ofFiniteFacts {a : Ordinal.{u}}
    (R : Finset (PrintedLocalMatchCell a × ℕ × ℕ))
    (hF : ∀ c i j j',(c,i,j)∈R→(c,i,j')∈R→j=j')
    (hB : ∀ c i i' j,(c,i,j)∈R→(c,i',j)∈R→i=i') :
    ∃ B : TypedPairFinitePackets a, B.facts=(R : Set _) := by
  induction R using Finset.induction_on with
  | empty =>
    let Z : FiniteIndexMatching := ⟨∅,fun _ _ _ e _=>False.elim (Finset.notMem_empty _ e),
      fun _ _ _ e _=>False.elim (Finset.notMem_empty _ e)⟩
    let B : TypedPairFinitePackets a := TypedPairFinitePackets.ofCells (fun _=>Z)
    refine ⟨B,?_⟩
    ext ⟨c,i,j⟩
    simp [TypedPairFinitePackets.facts,B,Z,TypedPairFinitePackets.ofCells_read]
  | insert e R hR ih =>
    obtain ⟨c,i,j⟩ := e
    have hR' : (c,i,j)∉R := hR
    obtain ⟨B,hEq⟩ := ih
      (fun c i j j' h h'=>hF c i j j' (Finset.mem_insert_of_mem h) (Finset.mem_insert_of_mem h'))
      (fun c i i' j h h'=>hB c i i' j (Finset.mem_insert_of_mem h) (Finset.mem_insert_of_mem h'))
    have hi : i∉(B.cell c).domain := by
      intro h
      obtain ⟨⟨s,t⟩,hG,e⟩ := Finset.mem_image.mp h
      change s=i at e
      subst s
      have hG' : (c,i,t)∈B.facts := hG
      rw [hEq] at hG'
      have eq := hF c i j t (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hG')
      exact hR' (eq.symm ▸ hG')
    have hj : j∉(B.cell c).range := by
      intro h
      obtain ⟨⟨s,t⟩,hG,e⟩ := Finset.mem_image.mp h
      change t=j at e
      subst t
      have hG' : (c,s,j)∈B.facts := hG
      rw [hEq] at hG'
      have eq := hB c i s j (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hG')
      exact hR' (eq.symm ▸ hG')
    refine ⟨B.insertFresh c i j hi hj,?_⟩
    rw [TypedPairFinitePackets.facts_insertFresh,hEq,Finset.coe_insert]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.exists_ofFiniteFacts



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

def printedMotionRequestedFacts {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (R : Finset (PrintedRawPairSource (a:=a))) :
    Finset (PrintedLocalMatchCell a×ℕ×ℕ) :=
  (R.toList.flatMap fun d=>
    printedLocalPairFacts P k d.rank d.side (pairRawParentKey P S k d.rank d.side d.index)
      (actualPairRankPosition S P k d.rank d.side d.index).2
      (actualPairRankPosition S P k d.rank d.side ((M.side d.side).perm d.rank d.index)).2).toFinset

/-- Build a finite typed packet from physically decoded finite
observations of a legal arbitrary motion. The only input besides
ancestor closure is the two uniqueness laws on each local cell;
neither an ambient typed motion nor a global extension is
assumed. -/
theorem printedFinitePacket_interpolates_motion {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (R : Finset (PrintedRawPairSource (a:=a)))
    (anc : ∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈R)
    (leftU : ∀ c i j j',(c,i,j)∈printedMotionRequestedFacts M R→(c,i,j')∈printedMotionRequestedFacts M R→j=j')
    (rightU : ∀ c i i' j,(c,i,j)∈printedMotionRequestedFacts M R→(c,i',j)∈printedMotionRequestedFacts M R→i=i') :
    ∃ B : PrintedFiniteTypedPacket (a:=a),
      ∀ d∈R,B.1.stableVertex P S k d.rank d.side d.index ((M.side d.side).perm d.rank d.index) := by
  let T := printedMotionRequestedFacts M R
  obtain ⟨B,hBT⟩ := TypedPairFinitePackets.exists_ofFiniteFacts T leftU rightU
  have hFin : B.facts.Finite := by rw [hBT]; exact T.finite_toSet
  have hLocal (d : PrintedRawPairSource (a:=a)) (hd : d∈R) :
      B.legalLocalGraph P k d.rank d.side (pairRawParentKey P S k d.rank d.side d.index)
        (actualPairRankPosition S P k d.rank d.side d.index).2
        (actualPairRankPosition S P k d.rank d.side ((M.side d.side).perm d.rank d.index)).2 := by
    apply B.legalLocalGraph_of_pairFacts P k d.rank d.side _ _ _
      (M.localPairCompatible d.rank d.side d.index)
    intro f hf
    rw [hBT]
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨d,Finset.mem_toList.mpr hd,hf⟩)
  let A := fun b r i j=> ((⟨b,r,i⟩ : PrintedRawPairSource (a:=a))∈R) ∧ j=(M.side b).perm r i
  have hA : ∀ b r i j, A b r i j→
      ∀ p : ParentSpec r,(scheduleNode S r).parent=some p→A b p.rank.1 (p.parent i) (p.parent j) := by
    rintro b r i j ⟨hi,rfl⟩ p hp
    exact ⟨anc _ hi p hp,(M.side b).parent r p (((printedDiagramAddressData S).nodeParent r).trans hp) i⟩
  refine ⟨⟨B,hFin⟩,?_⟩
  intro d hd D hD
  have ht : ∀ b r i j,A b r i j →
      D.childPerm P k r b (pairRawParentKey P S k r b i) (actualPairRankPosition S P k r b i).2=
        (actualPairRankPosition S P k r b j).2 := by
    rintro b r i j ⟨hi,rfl⟩
    exact D.legalLocalGraph_matches _ _ _ _ _ _ _
      (TypedPairFinitePackets.legalLocalGraph_mono hD _ _ _ _ _ _ _ (hLocal ⟨b,r,i⟩ hi))
  exact D.installedReindex_matches_rosters P S k A hA ht d.side d.rank d.index _ ⟨hd,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedFinitePacket_interpolates_motion



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000

/-- Every decoded local fact from a physical movement lies in
its actual cell view, with the exact digit numbering used by
that movement. -/
theorem PrintedLocalMatchCell.mem_observedPairs_of_decoded {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (r : Rank a) (b : Bool) (i : ℕ)
    (f : PrintedLocalMatchCell a×ℕ×ℕ)
    (H : f∈printedLocalPairFacts P k r b (pairRawParentKey P S k r b i)
      (actualPairRankPosition S P k r b i).2
      (actualPairRankPosition S P k r b ((M.side b).perm r i)).2) :
    f.2∈f.1.observedPairs M := by
  let j := (M.side b).perm r i
  let p := pairRawParentKey P S k r b i
  let u := (actualPairRankPosition S P k r b i).2
  let v := (actualPairRankPosition S P k r b j).2
  change f∈printedLocalPairFacts P k r b p u v at H
  have norm (s : ℕ) (h : P.childAt k r b=.plain) :
      (Equiv.cast (congrArg PairChildSpec.Digit h) : (P.childAt k r b).Digit ≃ ℕ)
        (actualPairRankPosition S P k r b s).2=
        PairChildSpec.plain.numbering ((scheduleNode S r).slot s) := by
    apply PairChildSpec.plain.numbering.symm.injective
    rw [Equiv.symm_apply_apply]
    exact printed_plainChild_slot S P k r b s h
  by_cases h₀ : r.1<k.1
  · rw [printedLocalPairFacts,dite_eq_left h₀] at H
    obtain rfl := List.mem_singleton.mp H
    exact ⟨b,i,h₀,rfl,Prod.ext (norm i (P.childAt_belowSplit k r b h₀)) (norm j (P.childAt_belowSplit k r b h₀))⟩
  by_cases h₁ : r=k
  · subst r
    rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_left rfl] at H
    change f ∈ (match (P.splitDigitRaw S k b i).1,(P.splitDigitRaw S k b j).1 with
      | .inl x,.inl y=>[(PrintedLocalMatchCell.shared (a:=a) p,x,y)]
      | .inr x,.inr y=>[(PrintedLocalMatchCell.privateCell (a:=a) b p,x,y)]
      | _,_=>[]) at H
    cases hU : (P.splitDigitRaw S k b i).1 <;> cases hV : (P.splitDigitRaw S k b j).1
    · rw [hU,hV] at H
      obtain rfl := List.mem_singleton.mp H
      exact ⟨b,i,rfl,hU,hV⟩
    · rw [hU,hV] at H
      exact (List.not_mem_nil H).elim
    · rw [hU,hV] at H
      exact (List.not_mem_nil H).elim
    · rw [hU,hV] at H
      obtain rfl := List.mem_singleton.mp H
      exact ⟨i,rfl,hU,hV⟩
  by_cases h₂ : r.1=k.1+1
  · rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂] at H
    let x := P.classDigitRaw S k r h₂ b i
    let y := P.classDigitRaw S k r h₂ b j
    let fc : PrintedLocalMatchCell a×ℕ×ℕ := (.firstClass p x.1.1,x.2.1,y.2.1)
    change f∈(if hs : (!(P.privatePart b))=true then [fc]
      else [fc,(.firstMember b p x.1.1 x.2.1,
        printedFirstMemberRead P b (Bool.eq_false_of_not_eq_true hs) x,
        printedFirstMemberRead P b (Bool.eq_false_of_not_eq_true hs) y)]) at H
    have found (e : f=fc) : f.2∈f.1.observedPairs M := by
      subst f
      exact ⟨r,h₂,b,i,rfl,rfl⟩
    by_cases hs : (!(P.privatePart b))=true
    · rw [dite_eq_left hs] at H
      exact found (List.mem_singleton.mp H)
    · rw [dite_eq_right hs] at H
      rcases List.mem_cons.mp H with e|e
      · exact found e
      · obtain rfl := List.mem_singleton.mp e
        exact ⟨r,h₂,Bool.eq_false_of_not_eq_true hs,i,rfl,rfl,rfl⟩
  by_cases h₃ : r.1=k.1+2 ∧ P.extra b=true
  · rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃] at H
    let x := P.extraDigitRaw S k r h₃.1 b h₃.2 i
    let y := P.extraDigitRaw S k r h₃.1 b h₃.2 j
    change f∈[(.extraClass b p,x.1,y.1),(.extraMember b p x.1,x.2,y.2)] at H
    rcases List.mem_cons.mp H with e|e
    · subst f
      exact ⟨r,h₃.1,h₃.2,i,rfl,rfl⟩
    · obtain rfl := List.mem_singleton.mp e
      exact ⟨r,h₃.1,h₃.2,i,rfl,rfl,rfl⟩
  · rw [printedLocalPairFacts,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃] at H
    let h : P.childAt k r b=.plain := by
      have hn : r.1≠k.1 := fun e=>h₁ (Subtype.ext e)
      simp [PairWindowSpec.childAt,hn,h₂,h₃]
    obtain rfl := List.mem_singleton.mp H
    exact ⟨i,rfl,Prod.ext (norm i h) (norm j h)⟩

theorem printedMotionRequestedFacts_observed {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (R : Finset (PrintedRawPairSource (a:=a)))
    (f : PrintedLocalMatchCell a×ℕ×ℕ) (h : f∈printedMotionRequestedFacts M R) :
    f.2∈f.1.observedPairs M := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  exact PrintedLocalMatchCell.mem_observedPairs_of_decoded M d.rank d.side d.index f hd

/-- Every finite list of queries on an arbitrary actual legal
motion can be replayed by a finite typed packet, not only
queries sampled from installed packet motions. -/
theorem printedFinitePacket_interpolates_legalMotion {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (gap : PrintedWidthTwo (L:=L) a)
    (R : Finset (PrintedRawPairSource (a:=a)))
    (anc : ∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈R) :
    ∃ B : PrintedFiniteTypedPacket (a:=a),
      ∀ d∈R,B.1.stableVertex P S k d.rank d.side d.index ((M.side d.side).perm d.rank d.index) := by
  apply printedFinitePacket_interpolates_motion M R anc
  · intro c i j j' h h'
    apply (PrintedLocalMatchCell.observedPairs_eq_iff M gap c (i,j) (i,j') _ _).1 rfl
    · exact printedMotionRequestedFacts_observed M R ⟨c,i,j⟩ h
    · exact printedMotionRequestedFacts_observed M R ⟨c,i,j'⟩ h'
  · intro c i i' j h h'
    apply (PrintedLocalMatchCell.observedPairs_eq_iff M gap c (i,j) (i',j) _ _).2 rfl
    · exact printedMotionRequestedFacts_observed M R ⟨c,i,j⟩ h
    · exact printedMotionRequestedFacts_observed M R ⟨c,i',j⟩ h'

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedFinitePacket_interpolates_legalMotion
