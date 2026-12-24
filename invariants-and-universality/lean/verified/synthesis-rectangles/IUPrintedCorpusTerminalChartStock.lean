import IUPrintedCorpusAllPrefixStock
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Denumerable

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
noncomputable section
inductive SplitClassKind
  | leftOnly | rightOnly | twoSided
  deriving DecidableEq

def SplitClassKind.incident (kind : SplitClassKind) (right : Bool) : Bool :=
  match kind with
  | .leftOnly => !right
  | .rightOnly => right
  | .twoSided => true

def printedMemberOnSide (kind : SplitClassKind) (singleton : Bool → Bool) (right : Bool) : Type :=
  if kind.incident right then
    if singleton right then Unit else ℕ
  else Empty

abbrev PrintedSplitMember (kind : SplitClassKind) (singleton : Bool → Bool) :=
  Σ side : Bool, printedMemberOnSide kind singleton side

def PrintedSplitMember.representative (kind : SplitClassKind) (singleton : Bool → Bool) :
    PrintedSplitMember kind singleton := by
  have left (h : kind.incident false = true) : PrintedSplitMember kind singleton := by
    refine ⟨false,?_⟩
    by_cases hs : singleton false = true
    · simpa [printedMemberOnSide,h,hs] using ()
    · simpa [printedMemberOnSide,h,hs] using (0 : ℕ)
  have right (h : kind.incident true = true) : PrintedSplitMember kind singleton := by
    refine ⟨true,?_⟩
    by_cases hs : singleton true = true
    · simpa [printedMemberOnSide,h,hs] using ()
    · simpa [printedMemberOnSide,h,hs] using (0 : ℕ)
  cases kind with
  | leftOnly => exact left rfl
  | rightOnly => exact right rfl
  | twoSided => exact left rfl

@[instance_reducible] def printedMemberOnSide_singleton (kind : SplitClassKind) (singleton : Bool → Bool)
    (side : Bool) (hKind : kind.incident side = true) (hSide : singleton side = true) :
    Unique (printedMemberOnSide kind singleton side) := by
  have he : printedMemberOnSide kind singleton side = Unit := by
    simp [printedMemberOnSide,hKind,hSide]
  exact he ▸ (inferInstance : Unique Unit)

theorem printedMemberOnSide_infinite (kind : SplitClassKind) (singleton : Bool → Bool)
    (side : Bool) (hKind : kind.incident side = true) (hSide : singleton side = false) :
    Infinite (printedMemberOnSide kind singleton side) := by
  have he : printedMemberOnSide kind singleton side = ℕ := by
    simp [printedMemberOnSide,hKind,hSide]
  exact he ▸ (inferInstance : Infinite ℕ)

def PrintedSplitMember.onesidedSingleton (singleton : Bool → Bool) (side : Bool)
    (hSide : singleton side = true) :
    PrintedSplitMember .twoSided singleton := by
  letI := printedMemberOnSide_singleton .twoSided singleton side rfl hSide
  exact ⟨side,default⟩


end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

abbrev SplitChildDigit (privatePart : Bool) :=
  {q : ℕ ⊕ ℕ // match q with
    | .inl _ => True
    | .inr _ => privatePart = true}

abbrev ActiveClassKind (occurs : SplitClassKind → Prop) (side : Bool) :=
  {kind : SplitClassKind // occurs kind ∧ kind.incident side = true}

abbrev FirstSuccessorChildDigit (occurs : SplitClassKind → Prop)
    (singleton : Bool → Bool) (side : Bool) :=
  Σ kind : ActiveClassKind occurs side, ℕ × printedMemberOnSide kind.1 singleton side

/-- The exact four legal local child rosters. The labels are attached
beneath an actual parent when addressed, or a dummy root otherwise.
The two-sided kind cannot disappear from the first-successor chart. -/
inductive PairChildSpec
  | plain
  | split (privatePart : Bool)
  | classes (occurs : SplitClassKind → Prop) (twoSided : occurs .twoSided)
      (singleton : Bool → Bool) (side : Bool)
  | extra

def PairChildSpec.Digit : PairChildSpec → Type
  | .plain => ℕ
  | .split b => SplitChildDigit b
  | .classes occurs _ singleton side => FirstSuccessorChildDigit occurs singleton side
  | .extra => ℕ × ℕ

theorem printedClassKind_countable : Countable SplitClassKind := by
  let tag : SplitClassKind → ℕ
    | .leftOnly => 0
    | .rightOnly => 1
    | .twoSided => 2
  exact Function.Injective.countable (f:=tag) (by
    intro x y h
    cases x <;> cases y <;> simp_all [tag])

theorem printedMemberOnSide_countable (kind : SplitClassKind) (singleton : Bool → Bool)
    (side : Bool) : Countable (printedMemberOnSide kind singleton side) := by
  unfold printedMemberOnSide
  split_ifs
  · exact inferInstanceAs (Countable Unit)
  · exact inferInstanceAs (Countable ℕ)
  · exact inferInstanceAs (Countable Empty)

instance PairChildSpec.digit_countable (shape : PairChildSpec) : Countable shape.Digit := by
  cases shape with
  | plain => exact inferInstanceAs (Countable ℕ)
  | split b => exact inferInstanceAs (Countable (SplitChildDigit b))
  | classes occurs h singleton side =>
    have : Countable SplitClassKind := printedClassKind_countable
    let (k : ActiveClassKind occurs side) : Countable (printedMemberOnSide k.1 singleton side) :=
      printedMemberOnSide_countable k.1 singleton side
    exact inferInstanceAs (Countable (FirstSuccessorChildDigit occurs singleton side))
  | extra => exact inferInstanceAs (Countable (ℕ × ℕ))

theorem PairChildSpec.digit_infinite (shape : PairChildSpec) : Infinite shape.Digit := by
  cases shape with
  | plain => exact inferInstanceAs (Infinite ℕ)
  | split b =>
    let f (i : ℕ) : SplitChildDigit b := ⟨Sum.inl i,trivial⟩
    exact Infinite.of_injective f (fun _ _ h => Sum.inl.inj (congrArg Subtype.val h))
  | classes occurs h singleton side =>
    let kind : ActiveClassKind occurs side := ⟨.twoSided,h,rfl⟩
    have mem : Nonempty (printedMemberOnSide kind.1 singleton side) := by
      change Nonempty (printedMemberOnSide .twoSided singleton side)
      simp only [printedMemberOnSide,SplitClassKind.incident,ite_true]
      split
      · exact ⟨()⟩
      · exact ⟨0⟩
    let f (i : ℕ) : FirstSuccessorChildDigit occurs singleton side :=
      ⟨kind,i,Classical.choice mem⟩
    exact Infinite.of_injective f (fun _ _ he => congrArg
      (fun q : FirstSuccessorChildDigit occurs singleton side => q.2.1) he)
  | extra => exact inferInstanceAs (Infinite (ℕ × ℕ))

/-- A raw natural child digit ranges over all and only the actual
children. A singleton member slot is not padded to countably many. -/
def PairChildSpec.numbering (shape : PairChildSpec) : ℕ ≃ shape.Digit := by
  have : Infinite shape.Digit := shape.digit_infinite
  letI : Encodable shape.Digit := Encodable.ofCountable _
  letI : Denumerable shape.Digit := Denumerable.ofEncodableOfInfinite _
  exact (Denumerable.eqv shape.Digit).symm

/-- Distinct private parts never identify across the two sides;
only two readings of the common child can have one physical slot. -/
def splitChildOwner (side : Bool) {privatePart : Bool}
    (q : SplitChildDigit privatePart) : ℕ ⊕ (Bool × ℕ) :=
  q.1.elim Sum.inl (fun i => .inr (side,i))

theorem splitChildOwner_injective (side privatePart : Bool) :
    Injective (splitChildOwner side (privatePart:=privatePart)) := by
  intro x y h
  apply Subtype.ext
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  cases x <;> cases y <;> simp_all [splitChildOwner]

theorem splitChildOwner_shared {b c : Bool} (x : SplitChildDigit b) (y : SplitChildDigit c) :
    splitChildOwner false x = splitChildOwner true y ↔
      ∃ n, x.1 = .inl n ∧ y.1 = .inl n := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  cases x <;> cases y <;> simp [splitChildOwner,eq_comm]

def firstSuccessorClassOwner {o : SplitClassKind → Prop} {singleton : Bool → Bool}
    {side : Bool} (q : FirstSuccessorChildDigit o singleton side) : SplitClassKind × ℕ :=
  (q.1.1,q.2.1)

theorem firstSuccessorClassOwner_cross {o : SplitClassKind → Prop}
    {singleton : Bool → Bool} (x : FirstSuccessorChildDigit o singleton false)
    (y : FirstSuccessorChildDigit o singleton true) :
    firstSuccessorClassOwner x = firstSuccessorClassOwner y ↔
      x.1.1 = .twoSided ∧ y.1.1 = .twoSided ∧ x.2.1 = y.2.1 := by
  constructor
  · intro h
    have hk : x.1.1 = y.1.1 := congrArg Prod.fst h
    have hx := x.1.2.2
    have hy := y.1.2.2
    have both (kind : SplitClassKind) (h₀ : kind.incident false = true)
        (h₁ : kind.incident true = true) : kind = .twoSided := by
      cases kind <;> simp_all [SplitClassKind.incident]
    have he := both x.1.1 hx (hk.symm ▸ hy)
    exact ⟨he,hk.symm.trans he,congrArg Prod.snd h⟩
  · rintro ⟨hx,hy,hi⟩
    exact Prod.ext (hx.trans hy.symm) hi

theorem firstSuccessorClassOwner_singleton {o : SplitClassKind → Prop}
    {singleton : Bool → Bool} {side : Bool} (hs : singleton side = true) :
    Injective (firstSuccessorClassOwner (o:=o) (singleton:=singleton) (side:=side)) := by
  intro x y h
  rcases x with ⟨k,n,m⟩
  rcases y with ⟨k',n',m'⟩
  have he : k = k' := Subtype.ext (congrArg Prod.fst h)
  subst k'
  have hn : n = n' := congrArg Prod.snd h
  subst n'
  let _ := printedMemberOnSide_singleton k.1 singleton side k.2.2 hs
  exact congrArg (fun t : printedMemberOnSide k.1 singleton side =>
    (⟨k,n,t⟩ : FirstSuccessorChildDigit o singleton side)) (Subsingleton.elim _ _)

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The actual roster shape at each rank in one fixed printed pair
specification. Extra classes can occur only on a singleton side.
The caller still must derive the occurring kinds from the physical
pair at its first difference. -/
structure PairWindowSpec where
  privatePart : Bool → Bool
  distinct : privatePart false = true ∨ privatePart true = true
  occurs : SplitClassKind → Prop
  twoSided : occurs .twoSided

def PairWindowSpec.extra (P : PairWindowSpec) (side : Bool) : Bool :=
  decide (P.privatePart side = false ∧ P.occurs (if side then .rightOnly else .leftOnly))

theorem PairWindowSpec.extra_exact (P : PairWindowSpec) (side : Bool) :
    P.extra side = true ↔
      P.privatePart side = false ∧ P.occurs (if side then .rightOnly else .leftOnly) := by
  simp [PairWindowSpec.extra]

theorem SplitClassKind.tag_cases (kind : SplitClassKind) :
    kind = .leftOnly ∨ kind = .rightOnly ∨ kind = .twoSided := by
  cases kind <;> simp

/-- Scheduling all pair kinds introduces only finitely many
additional chart choices per possible first difference. -/
instance pairWindowSpec_countable : Countable PairWindowSpec := by
  let f (P : PairWindowSpec) : (Bool → Bool) × Bool × Bool :=
    (P.privatePart,decide (P.occurs .leftOnly),decide (P.occurs .rightOnly))
  apply Function.Injective.countable (f:=f)
  intro P Q h
  have hp : P.privatePart = Q.privatePart := congrArg Prod.fst h
  have hl : (P.occurs .leftOnly ↔ Q.occurs .leftOnly) := by
    have he := congrArg (fun p : (Bool → Bool) × Bool × Bool => p.2.1) h
    change decide (P.occurs .leftOnly) = decide (Q.occurs .leftOnly) at he
    calc
      P.occurs .leftOnly ↔ decide (P.occurs .leftOnly) = true := by simp
      _ ↔ decide (Q.occurs .leftOnly) = true := by rw [he]
      _ ↔ Q.occurs .leftOnly := by simp
  have hr : (P.occurs .rightOnly ↔ Q.occurs .rightOnly) := by
    have he := congrArg (fun p : (Bool → Bool) × Bool × Bool => p.2.2) h
    change decide (P.occurs .rightOnly) = decide (Q.occurs .rightOnly) at he
    calc
      P.occurs .rightOnly ↔ decide (P.occurs .rightOnly) = true := by simp
      _ ↔ decide (Q.occurs .rightOnly) = true := by rw [he]
      _ ↔ Q.occurs .rightOnly := by simp
  have ho : P.occurs = Q.occurs := by
    funext kind
    apply propext
    cases kind with
    | leftOnly => exact hl
    | rightOnly => exact hr
    | twoSided => exact ⟨fun _ => Q.twoSided,fun _ => P.twoSided⟩
  cases P
  cases Q
  cases hp
  cases ho
  rfl

def PairWindowSpec.childAt {a : Ordinal.{u}} (P : PairWindowSpec) (k r : Rank a)
    (side : Bool) : PairChildSpec :=
  if r.1 = k.1 then .split (P.privatePart side)
  else if r.1 = k.1+1 then .classes P.occurs P.twoSided (fun e => !(P.privatePart e)) side
  else if r.1 = k.1+2 ∧ P.extra side = true then .extra else .plain

/-- An actual root-to-rung address encoded with the split/class digits
at their scheduled ordinal positions. Other levels still have raw
natural child slots; this does not conflate a raw path with its
branch value. -/
abbrev ActualPairAddressWord {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r : Rank a) (hr : IsSuccLimit r.1) (side : Bool) (n : ℕ) :=
  ∀ i : Fin (n+1), (P.childAt k (scheduleLadder L r hr i.1).1 side).Digit

def actualPairAddressDecode {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : IsSuccLimit r.1)
    (side : Bool) (n : ℕ) : ℕ ≃ ActualPairAddressWord (L:=L) P k r hr side n :=
  (S.words r n).symm.trans (Equiv.piCongrRight
    (fun i : Fin (n+1) => (P.childAt k (scheduleLadder L r hr i.1).1 side).numbering))

def actualPairAddressInit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {k r : Rank a} {hr : IsSuccLimit r.1} {side : Bool} {n : ℕ}
    (x : ActualPairAddressWord (L:=L) P k r hr side (n+1)) :
    ActualPairAddressWord (L:=L) P k r hr side n :=
  fun i => x i.castSucc

theorem actualPairAddressDecode_parent_rung {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : IsSuccLimit r.1)
    (side : Bool) (n : ℕ) :
    ∃ p : ParentSpec (scheduleLadder L r hr (n+1)).1,
      p.rank.1 = (scheduleLadder L r hr n).1 ∧
      parentSpec ((printedDiagramSpec S).shape (scheduleLadder L r hr (n+1)).1) = some p ∧
      ∀ i, actualPairAddressDecode S P k r hr side n (p.parent i) =
        actualPairAddressInit (actualPairAddressDecode S P k r hr side (n+1) i) := by
  obtain ⟨he,hn⟩ := scheduleNode_limitLater S r hr n
  let p : ParentSpec (scheduleLadder L r hr (n+1)).1 :=
    ⟨⟨(scheduleLadder L r hr n).1,he⟩,fun i =>
      S.words r n (Fin.init ((S.words r (n+1)).symm i))⟩
  refine ⟨p,rfl,?_,?_⟩
  · rw [(printedDiagramAddressData S).nodeParent]
    change (scheduleNode S (scheduleLadder L r hr (n+1)).1).parent = some p
    rw [hn]
    rfl
  · intro i
    funext j
    simp [actualPairAddressDecode,actualPairAddressInit,p,Fin.init]

theorem actualPairAddressDecode_first_noParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) :
    parentSpec ((printedDiagramSpec S).shape (scheduleLadder L r hr 0).1) = none := by
  rw [(printedDiagramAddressData S).nodeParent]
  change (scheduleNode S (scheduleLadder L r hr 0).1).parent = none
  rw [scheduleNode_limitZero S r hr]
  rfl

/-- For a physical parent the free final digit still traverses the
whole prescribed local child roster. No countably infinite copy is
assigned to a forced singleton member. -/
theorem actualPairAddressDecode_child_digit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : IsSuccLimit r.1)
    (side : Bool) (n : ℕ) (w : Word n) (j : ℕ) :
    actualPairAddressDecode S P k r hr side n (S.words r n (Fin.snoc w j)) (Fin.last n) =
      (P.childAt k (scheduleLadder L r hr n).1 side).numbering j := by
  simp [actualPairAddressDecode]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function
open scoped Classical
noncomputable section

/-- The actual two adjacent pair types of the same middle tower.
The middle has private vertices in BOTH, not just in either one. -/
structure CommonMiddleWindow where
  leftPair : PairWindowSpec
  rightPair : PairWindowSpec
  leftMiddlePrivate : leftPair.privatePart true = true
  rightMiddlePrivate : rightPair.privatePart false = true

abbrev MiddleSharedSplit := ℕ ⊕ (ℕ ⊕ ℕ)

def middleSwapShared : MiddleSharedSplit ≃ MiddleSharedSplit where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro (i | i | j) <;> rfl
  right_inv := by rintro (i | i | j) <;> rfl

def splitPrivateFullEquiv : (ℕ ⊕ ℕ) ≃ SplitChildDigit true where
  toFun q := ⟨q,by cases q <;> trivial⟩
  invFun q := q.1
  left_inv _ := rfl
  right_inv _ := rfl

def middleLeftSplitView : MiddleSharedSplit ≃ SplitChildDigit true :=
  (Equiv.sumCongr (Equiv.refl ℕ) Equiv.natSumNatEquivNat).trans splitPrivateFullEquiv

def middleRightSplitView : MiddleSharedSplit ≃ SplitChildDigit true :=
  middleSwapShared.trans middleLeftSplitView

theorem middleLeftSplitView_isCommon (q : MiddleSharedSplit) (i : ℕ) :
    (middleLeftSplitView q).1 = .inl i ↔ q = .inl i := by
  rcases q with i' | i' | j <;> simp [middleLeftSplitView,splitPrivateFullEquiv]

theorem middleRightSplitView_isCommon (q : MiddleSharedSplit) (i : ℕ) :
    (middleRightSplitView q).1 = .inl i ↔ q = .inr (.inl i) := by
  change (middleLeftSplitView (middleSwapShared q)).1 = .inl i ↔ q = .inr (.inl i)
  rw [middleLeftSplitView_isCommon]
  constructor
  · intro h
    apply middleSwapShared.injective
    exact h
  · rintro rfl
    rfl

theorem middleSplitView_disjointCommon (q : MiddleSharedSplit) (i j : ℕ) :
    ¬ ((middleLeftSplitView q).1 = .inl i ∧ (middleRightSplitView q).1 = .inl j) := by
  rw [middleLeftSplitView_isCommon,middleRightSplitView_isCommon]
  rintro ⟨rfl,h⟩
  cases h

abbrev MiddleClassId (P : PairWindowSpec) (side : Bool) :=
  ActiveClassKind P.occurs side × ℕ

instance MiddleClassId_countable (P : PairWindowSpec) (side : Bool) :
    Countable (MiddleClassId P side) := by
  have : Countable SplitClassKind := printedClassKind_countable
  exact inferInstanceAs (Countable (ActiveClassKind P.occurs side × ℕ))

theorem MiddleClassId_infinite (P : PairWindowSpec) (side : Bool) : Infinite (MiddleClassId P side) :=
  Infinite.of_injective (fun n : ℕ => (⟨.twoSided,P.twoSided,rfl⟩,n) : ℕ → MiddleClassId P side)
    (fun _ _ h => congrArg Prod.snd h)

def middleOtherClassAndCopyCode (P : PairWindowSpec) (side : Bool) :
    (MiddleClassId P side × ℕ) ≃ ℕ := by
  have : Infinite (MiddleClassId P side) := MiddleClassId_infinite P side
  letI : Encodable (MiddleClassId P side × ℕ) := Encodable.ofCountable _
  letI : Denumerable (MiddleClassId P side × ℕ) := Denumerable.ofEncodableOfInfinite _
  exact Denumerable.eqv _

def middleClassMemberEquiv (P : PairWindowSpec) (side : Bool)
    (privateProof : P.privatePart side = true) (k : ActiveClassKind P.occurs side) :
    ℕ ≃ printedMemberOnSide k.1 (fun e => !(P.privatePart e)) side :=
  Equiv.cast (by simp [printedMemberOnSide,k.2.2,privateProof])

abbrev CommonMiddleWindow.FirstSuccessor (U : CommonMiddleWindow) :=
  MiddleClassId U.leftPair true × MiddleClassId U.rightPair false × ℕ

/-- Q₁ × Q₂ × ω is one physical roster. Left view: Q₁ labels
classes, while Q₂ and the copy index exhaust every member of its
middle side. Right view: switch which class coordinate is read. -/
def CommonMiddleWindow.leftMemberView (U : CommonMiddleWindow) :
    U.FirstSuccessor ≃ FirstSuccessorChildDigit U.leftPair.occurs
        (fun e => !(U.leftPair.privatePart e)) true where
  toFun p :=
    ⟨p.1.1,p.1.2,middleClassMemberEquiv U.leftPair true U.leftMiddlePrivate p.1.1
      (middleOtherClassAndCopyCode U.rightPair false p.2)⟩
  invFun q :=
    ((q.1,q.2.1),(middleOtherClassAndCopyCode U.rightPair false).symm
      ((middleClassMemberEquiv U.leftPair true U.leftMiddlePrivate q.1).symm q.2.2))
  left_inv := by rintro ⟨⟨k,n⟩,q⟩; simp
  right_inv := by rintro ⟨k,n,q⟩; simp

def CommonMiddleWindow.rightMemberView (U : CommonMiddleWindow) :
    U.FirstSuccessor ≃ FirstSuccessorChildDigit U.rightPair.occurs
        (fun e => !(U.rightPair.privatePart e)) false where
  toFun p :=
    ⟨p.2.1.1,p.2.1.2,middleClassMemberEquiv U.rightPair false U.rightMiddlePrivate p.2.1.1
      (middleOtherClassAndCopyCode U.leftPair true (p.1,p.2.2))⟩
  invFun q :=
    let p := (middleOtherClassAndCopyCode U.leftPair true).symm
      ((middleClassMemberEquiv U.rightPair false U.rightMiddlePrivate q.1).symm q.2.2)
    (p.1,(q.1,q.2.1),p.2)
  left_inv := by rintro ⟨p,⟨k,n⟩,j⟩; simp
  right_inv := by rintro ⟨k,n,q⟩; simp

theorem CommonMiddleWindow.leftMemberView_class (U : CommonMiddleWindow)
    (p : U.FirstSuccessor) :
    firstSuccessorClassOwner (U.leftMemberView p) = (p.1.1.1,p.1.2) := rfl

theorem CommonMiddleWindow.rightMemberView_class (U : CommonMiddleWindow)
    (p : U.FirstSuccessor) :
    firstSuccessorClassOwner (U.rightMemberView p) = (p.2.1.1.1,p.2.1.2) := rfl

/-- No chart data gets identified by the two views except their
specified classes. In particular, in either view one can hold its
class and vary the opposite class independently of the copy. -/
theorem CommonMiddleWindow.independentClassCoordinates (U : CommonMiddleWindow)
    (c₁ : MiddleClassId U.leftPair true) (c₂ : MiddleClassId U.rightPair false) (j : ℕ) :
    ∃ p : U.FirstSuccessor,
      p.1 = c₁ ∧ p.2.1 = c₂ ∧ p.2.2 = j ∧
      firstSuccessorClassOwner (U.leftMemberView p) = (c₁.1.1,c₁.2) ∧
      firstSuccessorClassOwner (U.rightMemberView p) = (c₂.1.1,c₂.2) :=
  ⟨(c₁,c₂,j),rfl,rfl,rfl,rfl,rfl⟩

def CommonMiddleWindow.leftMembersUnderParent (U : CommonMiddleWindow) (Parent : Type*) :
    (Parent × U.FirstSuccessor) ≃
      Parent × FirstSuccessorChildDigit U.leftPair.occurs (fun e => !(U.leftPair.privatePart e)) true :=
  Equiv.prodCongr (Equiv.refl Parent) U.leftMemberView

def CommonMiddleWindow.rightMembersUnderParent (U : CommonMiddleWindow) (Parent : Type*) :
    (Parent × U.FirstSuccessor) ≃
      Parent × FirstSuccessorChildDigit U.rightPair.occurs (fun e => !(U.rightPair.privatePart e)) false :=
  Equiv.prodCongr (Equiv.refl Parent) U.rightMemberView

theorem CommonMiddleWindow.views_keep_physical_parent (U : CommonMiddleWindow) (Parent : Type*)
    (p : Parent × U.FirstSuccessor) :
    (U.leftMembersUnderParent Parent p).1 = p.1 ∧
    (U.rightMembersUnderParent Parent p).1 = p.1 := ⟨rfl,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem CommonMiddleWindow.no_extra_on_middle_left (U : CommonMiddleWindow) :
    U.leftPair.extra true = false := by simp [PairWindowSpec.extra,U.leftMiddlePrivate]

theorem CommonMiddleWindow.no_extra_on_middle_right (U : CommonMiddleWindow) :
    U.rightPair.extra false = false := by simp [PairWindowSpec.extra,U.rightMiddlePrivate]

/-- Changes of numbering in the ONE physical middle. At the split
read the two common banks in the two orientations; at the next
rank switch class projection; at all other ranks the child digit
is unchanged. The extra classes are not properties of the middle. -/
def CommonMiddleWindow.switchDigit {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (k r : Rank a) :
    (U.leftPair.childAt k r true).Digit ≃ (U.rightPair.childAt k r false).Digit := by
  by_cases h : r.1 = k.1
  · let eL : (U.leftPair.childAt k r true).Digit = SplitChildDigit true := by
      simp [PairWindowSpec.childAt,h,PairChildSpec.Digit,U.leftMiddlePrivate]
    let eR : (U.rightPair.childAt k r false).Digit = SplitChildDigit true := by
      simp [PairWindowSpec.childAt,h,PairChildSpec.Digit,U.rightMiddlePrivate]
    exact (Equiv.cast eL).trans (middleLeftSplitView.symm.trans
      (middleRightSplitView.trans (Equiv.cast eR.symm)))
  · by_cases h' : r.1 = k.1+1
    · let eL : (U.leftPair.childAt k r true).Digit =
          FirstSuccessorChildDigit U.leftPair.occurs (fun e => !(U.leftPair.privatePart e)) true := by
        simp [PairWindowSpec.childAt,h',PairChildSpec.Digit]
      let eR : (U.rightPair.childAt k r false).Digit =
          FirstSuccessorChildDigit U.rightPair.occurs (fun e => !(U.rightPair.privatePart e)) false := by
        simp [PairWindowSpec.childAt,h',PairChildSpec.Digit]
      exact (Equiv.cast eL).trans (U.leftMemberView.symm.trans
        (U.rightMemberView.trans (Equiv.cast eR.symm)))
    · let e : (U.leftPair.childAt k r true).Digit = (U.rightPair.childAt k r false).Digit := by
        simp [PairWindowSpec.childAt,h,h',U.no_extra_on_middle_left,U.no_extra_on_middle_right]
      exact Equiv.cast e

def CommonMiddleWindow.switchRawDigit {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (k r : Rank a) : ℕ ≃ ℕ :=
  (U.leftPair.childAt k r true).numbering.trans
    ((U.switchDigit k r).trans (U.rightPair.childAt k r false).numbering.symm)

def CommonMiddleWindow.switchChild {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (k r : Rank a) (n : ℕ) (_ : Word n) : ℕ ≃ ℕ :=
  if h : IsSuccLimit r.1 then U.switchRawDigit k (scheduleLadder L r h n).1
  else Equiv.refl _

/-- The two whole middle views, including all address and limit
coordinates, are genuinely related by a single raw reindexing.
This does not assert category preservation of the pair projections. -/
def CommonMiddleWindow.switchWholeTower {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (U : CommonMiddleWindow) (k : Rank a) :
    RawReindexing (printedDiagramSpec S) :=
  freePrintedReindexing (S:=S) (U.switchChild (L:=L) k) (U.switchRawDigit k)

theorem wordWarp_levelwise (q : ℕ → ℕ ≃ ℕ) (n : ℕ) (p : Word n) (i : Fin n) :
    wordWarp (fun m _ => q m) n p i = q i.1 (p i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    conv_lhs => rw [←Fin.snoc_init_self p,wordWarp_snoc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc,Fin.val_castSucc]
      exact ih _ j

theorem CommonMiddleWindow.switchWholeTower_rung_read {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (S : PrintedSchedule L a) (U : CommonMiddleWindow) (k r : Rank a)
    (hr : IsSuccLimit r.1) (n i : ℕ) (j : Fin (n+1)) :
    actualPairAddressDecode S U.rightPair k r hr false n
        ((U.switchWholeTower S k).perm (scheduleLadder L r hr n).1 i) j =
      U.switchDigit k (scheduleLadder L r hr j.1).1
        (actualPairAddressDecode S U.leftPair k r hr true n i j) := by
  change actualPairAddressDecode S U.rightPair k r hr false n
      (freeWarpIndex (S:=S) (U.switchChild (L:=L) k) (U.switchRawDigit k)
        (scheduleLadder L r hr n).1 i) j = _
  rw [show (scheduleLadder L r hr n).1 = ladderRank (L:=L) r hr n from rfl,
    freeWarpIndex_ladder]
  unfold freeLadderWarpIndex actualPairAddressDecode
  simp only [Equiv.trans_apply,Equiv.piCongrRight_apply,Equiv.symm_apply_apply]
  change (U.rightPair.childAt k (scheduleLadder L r hr j.1).1 false).numbering
    (wordWarp (fun m _ => U.switchChild (L:=L) k r m (fun _ => 0))
      (n+1) ((S.words r n).symm i) j) = _
  rw [wordWarp_levelwise]
  simp [CommonMiddleWindow.switchChild,hr,CommonMiddleWindow.switchRawDigit]

theorem CommonMiddleWindow.switchWholeTower_samePrefix {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (S : PrintedSchedule L a) (U : CommonMiddleWindow)
    (k : Rank a) (x : Diagram (printedDiagramSpec S)) :
    Prefix (printedDiagramSpec S) a x ((U.switchWholeTower S k).map x) :=
  (U.switchWholeTower S k).prefixRelated x a

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
noncomputable section

/-- The classes at the first successor of a split keep their action
on the common lower columns independent of a particular member.
Only the two incident kinds can occur in a middle row. -/
inductive PrintedJunctionClassKind
  | endpointOnly | middleOnly | twoSided
  deriving DecidableEq

abbrev PrintedIncidentClass := Bool × ℕ
abbrev PrintedJunctionMiddleMember := ℕ × PrintedIncidentClass × PrintedIncidentClass × ℕ
abbrev PrintedJunctionEndClass := ℕ × Bool × ℕ
abbrev PrintedJunctionEndMember := PrintedJunctionEndClass × ℕ
abbrev PrintedJunctionExtraClass := ℕ × ℕ
abbrev PrintedJunctionExtraMember := PrintedJunctionExtraClass × ℕ

def PrintedJunctionClassKind.middle (b : Bool) : PrintedJunctionClassKind :=
  if b then .twoSided else .middleOnly

def PrintedJunctionClassKind.endpoint (b : Bool) : PrintedJunctionClassKind :=
  if b then .twoSided else .endpointOnly

/-- These are independent owners, rather than occurrences of bits.
Parent indices are actual parent addresses when a layer is addressed,
and a fixed dummy otherwise. The split shares only the indicated
middle/endpoint common columns, and at the next edge shares only
two-sided singleton columns within each extra class. -/
inductive PrintedThreeTowerBit
  | common (side : Bool) (parent : ℕ) (kind : PrintedJunctionClassKind) (index col : ℕ)
  | middlePrivate (row : PrintedJunctionMiddleMember) (col : ℕ)
  | endpointPrivate (side : Bool) (row : PrintedJunctionEndMember) (col : ℕ)
  | middleAbove (row : PrintedJunctionMiddleMember) (upper : ℕ)
  | endpointAbove (side : Bool) (row : PrintedJunctionEndMember) (upper : ℕ)
  | extraCommon (side : Bool) (row : PrintedJunctionEndClass) (extra : PrintedJunctionExtraClass)
  | extraPrivate (side : Bool) (row : PrintedJunctionEndMember) (extra : PrintedJunctionExtraMember)
  | extraAbove (side : Bool) (extra : PrintedJunctionExtraMember) (upper : ℕ)
  deriving DecidableEq

def PrintedJunctionMiddleMember.classOn (row : PrintedJunctionMiddleMember) (side : Bool) :
    PrintedIncidentClass :=
  if side then row.2.2.1 else row.2.1

def PrintedThreeTowerBit.lowerMiddle (row : PrintedJunctionMiddleMember)
    (col : (Bool × ℕ) ⊕ ℕ) : PrintedThreeTowerBit :=
  match col with
  | .inl (s,c) => .common s row.1 (.middle (row.classOn s).1) (row.classOn s).2 c
  | .inr c => .middlePrivate row c

def PrintedThreeTowerBit.lowerEndpoint (side : Bool) (row : PrintedJunctionEndMember)
    (col : ℕ ⊕ ℕ) : PrintedThreeTowerBit :=
  match col with
  | .inl c => .common side row.1.1 (.endpoint row.1.2.1) row.1.2.2 c
  | .inr c => .endpointPrivate side row c

def PrintedThreeTowerBit.upperEndpoint (extraEnabled side : Bool)
    (row : PrintedJunctionEndMember) (upper : PrintedJunctionExtraMember) : PrintedThreeTowerBit :=
  if extraEnabled then
    if row.1.2.1 then .extraCommon side row.1 upper.1 else .extraPrivate side row upper
  else .endpointAbove side row (Nat.pair (Nat.pair upper.1.1 upper.1.2) upper.2)

theorem printedThreeTower_commonMiddle_endpoint (side : Bool) (p i c m : ℕ)
    (q : PrintedIncidentClass) :
    PrintedThreeTowerBit.lowerMiddle (if side then (p,q,(true,i),m) else
      (p,(true,i),q,m)) (.inl (side,c)) =
      PrintedThreeTowerBit.lowerEndpoint side ((p,true,i),0) (.inl c) := by
  cases side <;> rfl

theorem printedThreeTower_upperExtra_singleton (side : Bool) (p i : ℕ)
    (cls : PrintedJunctionExtraClass) (k l : ℕ) :
    PrintedThreeTowerBit.upperEndpoint true side ((p,true,i),0) (cls,k) =
      PrintedThreeTowerBit.upperEndpoint true side ((p,true,i),0) (cls,l) := rfl

theorem printedThreeTower_upperExtra_private (side : Bool) (p i j : ℕ) :
    Injective (PrintedThreeTowerBit.upperEndpoint true side ((p,false,i),j)) := by
  intro u v h
  simpa [PrintedThreeTowerBit.upperEndpoint] using h

def printedMiddleTrialRow (side oppositeKind : Bool) (parent : ℕ)
    (fixed : PrintedIncidentClass) (copy n : ℕ) : PrintedJunctionMiddleMember :=
  if side then (parent,(oppositeKind,n),fixed,copy)
  else (parent,fixed,(oppositeKind,n),copy)

theorem printedMiddleTrialRow_keepsClass (s k : Bool) (p : ℕ)
    (a : PrintedIncidentClass) (j n : ℕ) :
    (printedMiddleTrialRow s k p a j n).classOn s = a := by cases s <;> rfl

/-- A new middle member in an existing class tests the other common
bank, the private D-bank, and all selected vertices one rank above.
Its own common bits are never included among the free trial ports. -/
def printedMiddleMemberPort (side kind : Bool) (parent : ℕ)
    (fixed : PrintedIncidentClass) (copy n : ℕ) :
    (ℕ ⊕ ℕ ⊕ ℕ) → PrintedThreeTowerBit
  | .inl c => .common (!side) parent (.middle kind) n c
  | .inr (.inl c) => .middlePrivate (printedMiddleTrialRow side kind parent fixed copy n) c
  | .inr (.inr u) => .middleAbove (printedMiddleTrialRow side kind parent fixed copy n) u

theorem printedMiddleMemberPort_on_lower (s k : Bool) (p : ℕ)
    (a : PrintedIncidentClass) (j n c : ℕ) :
    printedMiddleMemberPort s k p a j n (.inl c) =
      PrintedThreeTowerBit.lowerMiddle (printedMiddleTrialRow s k p a j n) (.inl (!s,c)) := by
  cases s <;> rfl

def printedMiddleMemberTrialNumber (side : Bool) : PrintedThreeTowerBit → ℕ
  | .common _ _ _ n _ => n
  | .middlePrivate row _ | .middleAbove row _ => (row.classOn (!side)).2
  | _ => 0

theorem printedMiddleMemberPort_trialNumber (s k : Bool) (p : ℕ)
    (a : PrintedIncidentClass) (j n : ℕ) (port : ℕ ⊕ ℕ ⊕ ℕ) :
    printedMiddleMemberTrialNumber s (printedMiddleMemberPort s k p a j n port) = n := by
  cases s <;> rcases port with c | c | c <;> rfl

theorem printedMiddleMemberPort_injective (s k : Bool) (p : ℕ)
    (a : PrintedIncidentClass) (j n : ℕ) :
    Injective (printedMiddleMemberPort s k p a j n) := by
  intro x y h
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp_all [printedMiddleMemberPort]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- Record the kind by its two-sided flag, retaining the actual
class index. On a fixed incident side, there are only these two
possibilities, so this coding does not identify legal classes. -/
def middleIncidentCode {P : PairWindowSpec} {s : Bool} (c : MiddleClassId P s) :
    PrintedIncidentClass :=
  (decide (c.1.1 = .twoSided),c.2)

theorem middleIncidentCode_injective {P : PairWindowSpec} {s : Bool} :
    Injective (middleIncidentCode (P := P) (s := s)) := by
  rintro ⟨⟨k,hk⟩,n⟩ ⟨⟨k',hk'⟩,n'⟩ h
  have hn : n = n' := congrArg Prod.snd h
  subst n'
  have hb := congrArg Prod.fst h
  change decide (k = .twoSided) = decide (k' = .twoSided) at hb
  have h₁ := hk.2
  have h₂ := hk'.2
  cases s <;> cases k <;> cases k' <;>
    simp_all [SplitClassKind.incident]

def CommonMiddleWindow.IncidentClass (U : CommonMiddleWindow) : Bool → Type
  | false => MiddleClassId U.leftPair true
  | true => MiddleClassId U.rightPair false

def CommonMiddleWindow.classOn (U : CommonMiddleWindow) (p : U.FirstSuccessor) :
    (s : Bool) → U.IncidentClass s
  | false => p.1
  | true => p.2.1

def CommonMiddleWindow.incidentCode (U : CommonMiddleWindow) (s : Bool) :
    U.IncidentClass s → PrintedIncidentClass :=
  match s with
  | false => middleIncidentCode
  | true => middleIncidentCode

theorem CommonMiddleWindow.incidentCode_injective (U : CommonMiddleWindow) (s : Bool) :
    Injective (U.incidentCode s) := by
  cases s <;> exact middleIncidentCode_injective

def CommonMiddleWindow.twoSidedClass (U : CommonMiddleWindow) (s : Bool) :
    ℕ → U.IncidentClass s :=
  match s with
  | false => fun n => (⟨.twoSided,U.leftPair.twoSided,rfl⟩,n)
  | true => fun n => (⟨.twoSided,U.rightPair.twoSided,rfl⟩,n)

theorem CommonMiddleWindow.incidentCode_twoSided (U : CommonMiddleWindow) (s : Bool) (n : ℕ) :
    U.incidentCode s (U.twoSidedClass s n) = (true,n) := by cases s <;> rfl

def CommonMiddleWindow.bitRow (U : CommonMiddleWindow) (a : ℕ) (p : U.FirstSuccessor) :
    PrintedJunctionMiddleMember :=
  (a,U.incidentCode false p.1,U.incidentCode true p.2.1,p.2.2)

theorem CommonMiddleWindow.bitRow_classOn (U : CommonMiddleWindow) (a : ℕ)
    (p : U.FirstSuccessor) (s : Bool) :
    (U.bitRow a p).classOn s = U.incidentCode s (U.classOn p s) := by cases s <;> rfl

theorem CommonMiddleWindow.bitRow_injective (U : CommonMiddleWindow) (a : ℕ) :
    Injective (U.bitRow a) := by
  rintro ⟨l,r,i⟩ ⟨l',r',i'⟩ h
  change (a,U.incidentCode false l,U.incidentCode true r,i) =
    (a,U.incidentCode false l',U.incidentCode true r',i') at h
  have hl : l = l' := U.incidentCode_injective false (congrArg (fun x => x.2.1) h)
  have hr : r = r' := U.incidentCode_injective true (congrArg (fun x => x.2.2.1) h)
  have hi : i = i' := congrArg (fun x => x.2.2.2) h
  simp [hl,hr,hi]

/-- The actual two common banks and D have disjoint owners, even
though the complementary view reindexes its entire private bank. -/
def middlePhysicalColumn : MiddleSharedSplit ≃ (Bool × ℕ) ⊕ ℕ where
  toFun
    | .inl c => .inl (false,c)
    | .inr (.inl c) => .inl (true,c)
    | .inr (.inr c) => .inr c
  invFun
    | .inl (false,c) => .inl c
    | .inl (true,c) => .inr (.inl c)
    | .inr c => .inr (.inr c)
  left_inv := by rintro (c | c | c) <;> rfl
  right_inv := by rintro (⟨s,c⟩ | c); cases s <;> rfl; rfl

def CommonMiddleWindow.trialMember (U : CommonMiddleWindow) :
    (s : Bool) → U.IncidentClass s → ℕ → ℕ → U.FirstSuccessor
  | false, c, j, n => (c,U.twoSidedClass true n,j)
  | true, c, j, n => (U.twoSidedClass false n,c,j)

theorem CommonMiddleWindow.trialMember_class (U : CommonMiddleWindow)
    (s : Bool) (c : U.IncidentClass s) (j n : ℕ) :
    U.classOn (U.trialMember s c j n) s = c := by cases s <;> rfl

theorem CommonMiddleWindow.trialMember_opposite (U : CommonMiddleWindow)
    (s : Bool) (c : U.IncidentClass s) (j n : ℕ) :
    U.classOn (U.trialMember s c j n) (!s) = U.twoSidedClass (!s) n := by cases s <;> rfl

theorem CommonMiddleWindow.trialMember_row (U : CommonMiddleWindow)
    (s : Bool) (a : ℕ) (c : U.IncidentClass s) (j n : ℕ) :
    U.bitRow a (U.trialMember s c j n) =
      printedMiddleTrialRow s true a (U.incidentCode s c) j n := by cases s <;> rfl

theorem CommonMiddleWindow.trialMember_injective (U : CommonMiddleWindow)
    (s : Bool) (c : U.IncidentClass s) (j : ℕ) :
    Injective (U.trialMember s c j) := by
  intro n m h
  have e := congrArg (fun p => (U.incidentCode (!s) (U.classOn p (!s))).2) h
  simpa only [U.trialMember_opposite,U.incidentCode_twoSided] using e

theorem CommonMiddleWindow.lower_sameClass (U : CommonMiddleWindow)
    (s : Bool) (a i : ℕ) (p q : U.FirstSuccessor) :
    PrintedThreeTowerBit.lowerMiddle (U.bitRow a p) (.inl (s,i)) =
      PrintedThreeTowerBit.lowerMiddle (U.bitRow a q) (.inl (s,i))
      ↔ U.classOn p s = U.classOn q s := by
  have b : Injective PrintedJunctionClassKind.middle := by
    intro x y h
    cases x <;> cases y <;> simp_all [PrintedJunctionClassKind.middle]
  have ha (t : U.FirstSuccessor) : (U.bitRow a t).1 = a := rfl
  constructor
  · intro h
    simp only [PrintedThreeTowerBit.lowerMiddle,PrintedThreeTowerBit.common.injEq,
      U.bitRow_classOn, ha, and_true, true_and] at h
    exact U.incidentCode_injective s (Prod.ext (b h.1) h.2)
  · intro h
    simp only [PrintedThreeTowerBit.lowerMiddle,U.bitRow_classOn,ha,h]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- One finite target bit pattern with a fresh integer visible
on each owner is a dense open requirement. -/
private theorem physical_fixed_trial_dense_open {I F : Type*} [Finite F]
    (q : ℕ → F → I) (bits : F → Bool) (inj : ∀ n, Injective (q n))
    (idx : I → ℕ) (hidx : ∀ n x, idx (q n x) = n) (N : ℕ) :
    { d : I → Bool | ∃ n ≥ N, ∀ x, d (q n x) = bits x } ∈ residual (I → Bool) := by
  classical
  apply residual_of_dense_open
  · let S (n : ℕ) := ⋂ x : F, { d : I → Bool | d (q n x) = bits x }
    have openS (n : ℕ) : IsOpen (S n) := by
      apply isOpen_iInter_of_finite
      intro x
      change IsOpen ((fun d : I → Bool => d (q n x)) ⁻¹' ({bits x} : Set Bool))
      exact (isOpen_discrete _).preimage (continuous_apply (q n x))
    have heq : { d : I → Bool | ∃ n ≥ N, ∀ x, d (q n x) = bits x } =
        ⋃ n : {n : ℕ // N ≤ n}, S n.1 := by
      ext d
      simp [S]
    rw [heq]
    exact isOpen_iUnion fun n => openS n.1
  · rw [dense_iff_inter_open]
    rintro O hO ⟨d,hd⟩
    have hn : O ∈ 𝓝 d := hO.mem_nhds hd
    rw [nhds_pi,Filter.mem_pi'] at hn
    obtain ⟨K,A,hA,hKO⟩ := hn
    obtain ⟨B,hB⟩ := Finset.exists_nat_subset_range (K.image idx)
    let n := max B N
    have hf x : q n x ∉ K := by
      intro h
      have hh := hB (Finset.mem_image.mpr ⟨q n x,h,hidx n x⟩)
      exact (not_lt_of_ge (le_max_left B N)) (Finset.mem_range.mp hh)
    let d' (i : I) := if h : ∃ x, q n x = i then bits h.choose else d i
    refine ⟨d',hKO ?_,n,le_max_right B N,?_⟩
    · intro i hi
      have hni : ¬∃ x, q n x = i := by
        rintro ⟨x,rfl⟩
        exact hf x hi
      simpa only [d',dite_eq_right hni] using mem_of_mem_nhds (hA i)
    · intro x
      have h : ∃ y, q n y = q n x := ⟨x,rfl⟩
      rw [show d' (q n x) = bits h.choose by simp only [d',dite_eq_left h],inj n h.choose_spec]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- These are actual occurrences in an addressed common middle,
with the genuine successor roster, and no occurrence at a
nonexistent upper rank. Use a singleton Parent when unaddressed. -/
inductive LegalMiddleOccurrence (U : CommonMiddleWindow) (Parent Upper : Type*)
  | lower (a : Parent) (p : U.FirstSuccessor) (col : MiddleSharedSplit)
  | upper (a : Parent) (p : U.FirstSuccessor) (q : Upper)

def LegalMiddleOccurrence.owner {U : CommonMiddleWindow} {Parent Upper : Type*}
    (pc : Parent ↪ ℕ) (uc : Upper ↪ ℕ) :
    LegalMiddleOccurrence U Parent Upper → PrintedThreeTowerBit
  | .lower a p col => .lowerMiddle (U.bitRow (pc a) p) (middlePhysicalColumn col)
  | .upper a p q => .middleAbove (U.bitRow (pc a) p) (uc q)

abbrev LegalMiddleFreePort (Upper : Type*) := ℕ ⊕ ℕ ⊕ Upper

def legalMiddleFreePortCode {Upper : Type*} (uc : Upper ↪ ℕ) :
    LegalMiddleFreePort Upper → ℕ ⊕ ℕ ⊕ ℕ :=
  Sum.map id (Sum.map id uc)

theorem legalMiddleFreePortCode_injective {Upper : Type*} (uc : Upper ↪ ℕ) :
    Injective (legalMiddleFreePortCode uc) := by
  intro p q h
  rcases p with p | p | p <;> rcases q with q | q | q <;>
    simp_all [legalMiddleFreePortCode,uc.injective.eq_iff]

def LegalMiddleOccurrence.free {U : CommonMiddleWindow} {Parent Upper : Type*}
    (s : Bool) (a : Parent) (c : U.IncidentClass s) (j n : ℕ) :
    LegalMiddleFreePort Upper → LegalMiddleOccurrence U Parent Upper
  | .inl col => .lower a (U.trialMember s c j n)
      (middlePhysicalColumn.symm (.inl (!s,col)))
  | .inr (.inl col) => .lower a (U.trialMember s c j n) (.inr (.inr col))
  | .inr (.inr col) => .upper a (U.trialMember s c j n) col

theorem LegalMiddleOccurrence.owner_free {U : CommonMiddleWindow} {Parent Upper : Type*}
    (pc : Parent ↪ ℕ) (uc : Upper ↪ ℕ) (s : Bool) (a : Parent)
    (c : U.IncidentClass s) (j n : ℕ) (x : LegalMiddleFreePort Upper) :
    (LegalMiddleOccurrence.free s a c j n x).owner pc uc =
      printedMiddleMemberPort s true (pc a) (U.incidentCode s c) j n
        (legalMiddleFreePortCode uc x) := by
  rcases x with x | x | x
  · change (PrintedThreeTowerBit.lowerMiddle _ (middlePhysicalColumn
      (middlePhysicalColumn.symm (.inl (!s,x))))) = _
    rw [Equiv.apply_symm_apply,U.trialMember_row]
    exact (printedMiddleMemberPort_on_lower s true (pc a) (U.incidentCode s c) j n x).symm
  · change PrintedThreeTowerBit.middlePrivate (U.bitRow (pc a) (U.trialMember s c j n)) x = _
    rw [U.trialMember_row]
    rfl
  · change PrintedThreeTowerBit.middleAbove (U.bitRow (pc a) (U.trialMember s c j n)) (uc x) = _
    rw [U.trialMember_row]
    rfl

theorem LegalMiddleOccurrence.preservedCommon {U : CommonMiddleWindow}
    {Parent Upper : Type*} (pc : Parent ↪ ℕ) (uc : Upper ↪ ℕ)
    (s : Bool) (a : Parent) (c : U.IncidentClass s) (j n : ℕ)
    (old : U.FirstSuccessor) (h : U.classOn old s = c) (col : ℕ) :
    (LegalMiddleOccurrence.lower a (U.trialMember s c j n)
      (middlePhysicalColumn.symm (.inl (s,col)))).owner pc uc =
    (LegalMiddleOccurrence.lower a old
      (middlePhysicalColumn.symm (.inl (s,col)))).owner pc uc := by
  change PrintedThreeTowerBit.lowerMiddle _ (middlePhysicalColumn
    (middlePhysicalColumn.symm (.inl (s,col)))) = PrintedThreeTowerBit.lowerMiddle _
      (middlePhysicalColumn (middlePhysicalColumn.symm (.inl (s,col))))
  simp only [Equiv.apply_symm_apply,U.lower_sameClass,U.trialMember_class,h]

instance CommonMiddleWindow.incidentClassCountable (U : CommonMiddleWindow) (s : Bool) :
    Countable (U.IncidentClass s) := by
  cases s
  · exact MiddleClassId_countable U.leftPair true
  · exact MiddleClassId_countable U.rightPair false

/-- The fresh bit trial really lies in the actual physical corpus.
The ambient occurrences may include more local ranks or other
views of the same bits. Only their precise owner identification
is used; no pair projection is assumed open. -/
theorem residual_legalMiddleMember {U : CommonMiddleWindow} {Parent Upper I : Type*}
    (pc : Parent ↪ ℕ) (uc : Upper ↪ ℕ) (owner : I → PrintedThreeTowerBit)
    (loc : LegalMiddleOccurrence U Parent Upper → I)
    (loc_ok : ∀ x, owner (loc x) = x.owner pc uc) :
    {d : range owner → Bool | ∀ (s : Bool) (a : Parent)
      (c : U.IncidentClass s) (j : ℕ) (J : Finset (LegalMiddleFreePort Upper))
      (bits : ↥J → Bool) (N : ℕ), ∃ n ≥ N, ∀ x : ↥J,
      d ⟨owner (loc (LegalMiddleOccurrence.free s a c j n x.1)), mem_range_self _⟩ = bits x}
      ∈ residual (range owner → Bool) := by
  classical
  let : Countable Parent := pc.injective.countable
  let : Countable Upper := uc.injective.countable
  let T := Σ s : Bool, Parent × U.IncidentClass s × ℕ ×
    (Σ J : Finset (LegalMiddleFreePort Upper), ↥J → Bool) × ℕ
  have : Countable T := by dsimp [T,LegalMiddleFreePort]; infer_instance
  let q (t : T) (n : ℕ) (x : ↥t.2.2.2.2.1.1) : range owner :=
    ⟨owner (loc (LegalMiddleOccurrence.free t.1 t.2.1 t.2.2.1 t.2.2.2.1 n x.1)),mem_range_self _⟩
  have hg : ∀ᶠ d in residual (range owner → Bool), ∀ t : T,
      ∃ n ≥ t.2.2.2.2.2, ∀ x, d (q t n x) = t.2.2.2.2.1.2 x := by
    apply eventually_countable_forall.2
    intro t
    have hi (n : ℕ) : Injective (q t n) := by
      intro x y h
      apply Subtype.val_injective
      apply legalMiddleFreePortCode_injective uc
      apply printedMiddleMemberPort_injective t.1 true (pc t.2.1)
        (U.incidentCode t.1 t.2.2.1) t.2.2.2.1 n
      simpa only [q,loc_ok,LegalMiddleOccurrence.owner_free] using congrArg Subtype.val h
    have hx (n : ℕ) (x : ↥t.2.2.2.2.1.1) :
        printedMiddleMemberTrialNumber t.1 (q t n x).1 = n := by
      simp only [q,loc_ok,LegalMiddleOccurrence.owner_free,printedMiddleMemberPort_trialNumber]
    exact physical_fixed_trial_dense_open (q t) t.2.2.2.2.1.2 hi
      (fun z => printedMiddleMemberTrialNumber t.1 z.1) hx t.2.2.2.2.2
  exact hg.mono fun d hd s a c j J bits N => hd ⟨s,a,c,j,⟨J,bits⟩,N⟩

/-- Moving the other class far enough keeps the new member off
any finite previously chosen part of the physical middle. -/
theorem CommonMiddleWindow.trialMember_avoids (U : CommonMiddleWindow) (s : Bool)
    (c : U.IncidentClass s) (j : ℕ) (old : Finset U.FirstSuccessor) :
    ∃ N : ℕ, ∀ n ≥ N, U.trialMember s c j n ∉ old := by
  classical
  let idx (x : U.FirstSuccessor) := (U.incidentCode (!s) (U.classOn x (!s))).2
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (old.image idx)
  refine ⟨N,fun n hn hc => (not_lt_of_ge hn) (Finset.mem_range.mp (hN ?_))⟩
  apply Finset.mem_image.mpr
  exact ⟨U.trialMember s c j n,hc,by simp only [idx,U.trialMember_opposite,U.incidentCode_twoSided]⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
noncomputable section

theorem printedExtraSingletonProbe_eq_iff (side : Bool) (p i : ℕ)
    (u v : PrintedJunctionExtraMember) :
    PrintedThreeTowerBit.upperEndpoint true side ((p,true,i),0) u =
      PrintedThreeTowerBit.upperEndpoint true side ((p,true,i),0) v ↔ u.1 = v.1 := by
  simp [PrintedThreeTowerBit.upperEndpoint]

def printedNewEndpointFreeUpper (extra both : Bool) : Type :=
  if extra && both then PrintedJunctionExtraClass else PrintedJunctionExtraMember

def printedNewEndpointExtraProbe (extra both : Bool) :
    printedNewEndpointFreeUpper extra both → PrintedJunctionExtraMember :=
  match extra,both with
  | true,true => fun u => (u,0)
  | true,false => id
  | false,true => id
  | false,false => id

theorem printedNewEndpointFreeUpper_countable (extra both : Bool) :
    Countable (printedNewEndpointFreeUpper extra both) := by
  cases extra <;> cases both <;> exact inferInstanceAs (Countable (_ × _))

def printedForcedEndRow (p : ℕ) (both : Bool) (n : ℕ) :
    PrintedJunctionEndMember := ((p,both,n),0)

def printedNewEndpointClassPort (extra both side : Bool) (p n : ℕ) :
    (ℕ ⊕ printedNewEndpointFreeUpper extra both) → PrintedThreeTowerBit
  | .inl c => PrintedThreeTowerBit.lowerEndpoint side (printedForcedEndRow p both n) (.inl c)
  | .inr u => PrintedThreeTowerBit.upperEndpoint extra side (printedForcedEndRow p both n)
      (printedNewEndpointExtraProbe extra both u)

def printedEndpointTrialNumber : PrintedThreeTowerBit → ℕ
  | .common _ _ _ n _ => n
  | .endpointAbove _ r _ | .extraPrivate _ r _ | .endpointPrivate _ r _ => r.1.2.2
  | .extraCommon _ r _ => r.2.2
  | _ => 0

theorem printedNewEndpointClassPort_trialNumber (extra both side : Bool) (p n : ℕ)
    (u : ℕ ⊕ printedNewEndpointFreeUpper extra both) :
    printedEndpointTrialNumber (printedNewEndpointClassPort extra both side p n u) = n := by
  cases extra <;> cases both <;> cases u <;> rfl

theorem printedNewEndpointClassPort_injective (extra both side : Bool) (p n : ℕ) :
    Injective (printedNewEndpointClassPort extra both side p n) := by
  cases extra <;> cases both <;> intro x y h <;> cases x <;> cases y <;>
    simp_all [printedNewEndpointClassPort,printedForcedEndRow,PrintedThreeTowerBit.lowerEndpoint,
      PrintedThreeTowerBit.upperEndpoint,printedNewEndpointExtraProbe,printedNewEndpointFreeUpper]
  all_goals
    apply congrArg Sum.inr
    first
    | exact h
    | exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2
    | exact (PrintedThreeTowerBit.extraCommon.inj h).2.2


theorem printedNewEndpointClassPort_on_actualUpper
    (extra both side : Bool) (p n : ℕ) (u : PrintedJunctionExtraMember) :
    ∃ probe : printedNewEndpointFreeUpper extra both,
    printedNewEndpointClassPort extra both side p n (.inr probe) =
      PrintedThreeTowerBit.upperEndpoint extra side (printedForcedEndRow p both n) u := by
  cases extra <;> cases both
  · exact ⟨u,rfl⟩
  · exact ⟨u,rfl⟩
  · exact ⟨u,rfl⟩
  · exact ⟨u.1,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
theorem residual_actualOwnedBitTrials {I : Type u} {J : Type v} {A : Type w}
    [Countable A] (owner : I → J) (F : A → Type*) [∀ a, Fintype (F a)]
    (q : ∀ a, ℕ → F a → J) (pat : ∀ a, F a → Bool)
    (hasOccurrence : ∀ a n j, q a n j ∈ range owner)
    (hq : ∀ a n, Injective (q a n))
    (idx : A → J → ℕ) (hIdx : ∀ a n j, idx a (q a n j) = n) :
    {x : range owner → Bool | ∀ a N, ∃ n ≥ N, ∀ j,
      x ⟨q a n j,hasOccurrence a n j⟩ = pat a j} ∈ residual (range owner → Bool) := by
  apply eventually_countable_forall.mpr
  intro a
  apply eventually_countable_forall.mpr
  intro N
  exact physical_fixed_trial_dense_open (fun n j => ⟨q a n j,hasOccurrence a n j⟩)
    (pat a) (fun n x y h => hq a n (congrArg Subtype.val h))
    (fun z => idx a z.1) (fun n j => hIdx a n j) N

end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

def CommonMiddleWindow.endpointPair (U : CommonMiddleWindow) : Bool → PairWindowSpec
  | false => U.leftPair
  | true => U.rightPair

abbrev CommonMiddleWindow.EndpointClass (U : CommonMiddleWindow) (s : Bool) :=
  MiddleClassId (U.endpointPair s) s

abbrev CommonMiddleWindow.EndpointMember (U : CommonMiddleWindow) (s : Bool) :=
  FirstSuccessorChildDigit (U.endpointPair s).occurs
    (fun e => !((U.endpointPair s).privatePart e)) s

abbrev CommonMiddleWindow.EndpointSplit (U : CommonMiddleWindow) (s : Bool) :=
  SplitChildDigit ((U.endpointPair s).privatePart s)

def CommonMiddleWindow.endpointSplitTrial (U : CommonMiddleWindow) (s : Bool) (n : ℕ) :
    U.EndpointSplit s :=
  if h : (U.endpointPair s).privatePart s = true then ⟨.inr n,h⟩
  else ⟨.inl n,by trivial⟩

theorem CommonMiddleWindow.endpointSplitTrial_private (U : CommonMiddleWindow) (s : Bool)
    (n : ℕ) (h : (U.endpointPair s).privatePart s = true) :
    (U.endpointSplitTrial s n).1 = .inr n := by simp [endpointSplitTrial,h]

theorem CommonMiddleWindow.endpointSplitTrial_common (U : CommonMiddleWindow) (s : Bool)
    (n : ℕ) (h : (U.endpointPair s).privatePart s = false) :
    (U.endpointSplitTrial s n).1 = .inl n := by simp [endpointSplitTrial,h]

theorem CommonMiddleWindow.endpointSplitTrial_injective (U : CommonMiddleWindow) (s : Bool) :
    Injective (U.endpointSplitTrial s) := by
  intro n m h
  have hh := congrArg Subtype.val h
  by_cases hp : (U.endpointPair s).privatePart s = true
  · simpa [endpointSplitTrial,hp] using hh
  · simpa [endpointSplitTrial,hp] using hh

def CommonMiddleWindow.endpointClassOn (U : CommonMiddleWindow) (s : Bool)
    (p : U.EndpointMember s) : U.EndpointClass s := (p.1,p.2.1)

def printedLocalMemberIndex {k : SplitClassKind} {singleton : Bool → Bool} {s : Bool}
    (inc : k.incident s = true) : printedMemberOnSide k singleton s → ℕ :=
  if h : singleton s = true then fun _ => 0
  else Equiv.cast (by simp [printedMemberOnSide,inc,h])

theorem printedLocalMemberIndex_injective {k : SplitClassKind} {singleton : Bool → Bool} {s : Bool}
    (inc : k.incident s = true) :
    Injective (printedLocalMemberIndex (singleton:=singleton) inc) := by
  by_cases h : singleton s = true
  · intro x y _
    have hs : printedMemberOnSide k singleton s = Unit := by simp [printedMemberOnSide,inc,h]
    apply (Equiv.cast hs).injective
    exact Subsingleton.elim _ _
  · simp only [printedLocalMemberIndex,dite_eq_right h]
    exact Equiv.injective _

def printedLocalMemberZero {k : SplitClassKind} {singleton : Bool → Bool} {s : Bool}
    (inc : k.incident s = true) : printedMemberOnSide k singleton s :=
  if h : singleton s = true then Equiv.cast (by simp [printedMemberOnSide,inc,h]) ()
  else Equiv.cast (by simp [printedMemberOnSide,inc,h]) (0 : ℕ)

theorem printedLocalMemberIndex_zero {k : SplitClassKind} {singleton : Bool → Bool} {s : Bool}
    (inc : k.incident s = true) :
    printedLocalMemberIndex inc (printedLocalMemberZero (singleton:=singleton) inc) = 0 := by
  by_cases h : singleton s = true
  · simp [printedLocalMemberIndex,h]
  · simp [printedLocalMemberIndex,printedLocalMemberZero,h]

def CommonMiddleWindow.endpointBitRow (U : CommonMiddleWindow) (s : Bool)
    (a : ℕ) (p : U.EndpointMember s) : PrintedJunctionEndMember :=
  let c := middleIncidentCode (U.endpointClassOn s p)
  ((a,c.1,c.2),printedLocalMemberIndex p.1.2.2 p.2.2)

theorem CommonMiddleWindow.endpointBitRow_singleton (U : CommonMiddleWindow) (s : Bool)
    (a : ℕ) (p : U.EndpointMember s) (h : (U.endpointPair s).privatePart s = false) :
    (U.endpointBitRow s a p).2 = 0 := by simp [endpointBitRow,printedLocalMemberIndex,h]

theorem CommonMiddleWindow.endpointClassOfRows (U : CommonMiddleWindow) (s : Bool)
    (a : ℕ) (p q : U.EndpointMember s) :
    (U.endpointBitRow s a p).1 = (U.endpointBitRow s a q).1 ↔
      U.endpointClassOn s p = U.endpointClassOn s q := by
  constructor
  · intro h
    apply middleIncidentCode_injective
    exact congrArg Prod.snd h
  · intro h
    simp [endpointBitRow,h]

theorem CommonMiddleWindow.endpoint_singletonIncidence_injective (U : CommonMiddleWindow)
    (s : Bool) (a col : ℕ) (h : (U.endpointPair s).privatePart s = false) :
    Injective (fun p : U.EndpointMember s =>
      PrintedThreeTowerBit.lowerEndpoint s (U.endpointBitRow s a p) (.inl col)) := by
  rintro ⟨kp,np,m⟩ ⟨kq,nq,l⟩ he
  have f : Injective PrintedJunctionClassKind.endpoint := by
    intro x y h
    cases x <;> cases y <;> simp_all [PrintedJunctionClassKind.endpoint]
  have hc : (U.endpointBitRow s a ⟨kp,np,m⟩).1 =
      (U.endpointBitRow s a ⟨kq,nq,l⟩).1 := by
    simp only [PrintedThreeTowerBit.lowerEndpoint,PrintedThreeTowerBit.common.injEq,
      true_and,and_true] at he
    exact Prod.ext he.1 (Prod.ext (f he.2.1) he.2.2)
  have hh := (U.endpointClassOfRows s a _ _).mp hc
  have hk : kp = kq := congrArg Prod.fst hh
  have hn : np = nq := congrArg Prod.snd hh
  subst kq nq
  have hs : printedMemberOnSide kp.1 (fun e => !((U.endpointPair s).privatePart e)) s = Unit := by
    simp [printedMemberOnSide,kp.2.2,h]
  have hm : m = l := (Equiv.cast hs).injective (Subsingleton.elim _ _)
  subst l
  rfl

/-- At the independent endpoint pair, if extra classes are present,
choose the confined kind. Otherwise choose the always-present
two-sided kind. The seed is the forced singleton when appropriate. -/
def CommonMiddleWindow.endpointTrialKind (U : CommonMiddleWindow) (s : Bool) :
    ActiveClassKind (U.endpointPair s).occurs s :=
  if h : (U.endpointPair s).extra s = true then
    ⟨if s then .rightOnly else .leftOnly, ((U.endpointPair s).extra_exact s).mp h |>.2,
      by cases s <;> rfl⟩
  else ⟨.twoSided,(U.endpointPair s).twoSided,rfl⟩

def CommonMiddleWindow.endpointTrialBoth (U : CommonMiddleWindow) (s : Bool) : Bool :=
  !((U.endpointPair s).extra s)

theorem CommonMiddleWindow.endpointTrialKind_both (U : CommonMiddleWindow) (s : Bool) :
    decide ((U.endpointTrialKind s).1 = .twoSided) = U.endpointTrialBoth s := by
  by_cases h : (U.endpointPair s).extra s = true
  · simp only [endpointTrialKind,h,dite_eq_left,endpointTrialBoth,Bool.not_true]
    cases s <;> rfl
  · simp [endpointTrialKind,endpointTrialBoth,h]

def CommonMiddleWindow.endpointTrialMember (U : CommonMiddleWindow) (s : Bool) (n : ℕ) :
    U.EndpointMember s :=
  ⟨U.endpointTrialKind s,n,printedLocalMemberZero (U.endpointTrialKind s).2.2⟩

theorem CommonMiddleWindow.endpointTrialMember_row (U : CommonMiddleWindow) (s : Bool)
    (a n : ℕ) :
    U.endpointBitRow s a (U.endpointTrialMember s n) =
      printedForcedEndRow a (U.endpointTrialBoth s) n := by
  have h := U.endpointTrialKind_both s
  have hz := printedLocalMemberIndex_zero
    (singleton := fun e => !((U.endpointPair s).privatePart e)) (s := s)
    (U.endpointTrialKind s).2.2
  exact congrArg₂ (fun (b : Bool) (j : ℕ) => ((a,b,n),j)) h hz

theorem CommonMiddleWindow.endpointTrialMember_isConfined (U : CommonMiddleWindow) (s : Bool)
    (h : (U.endpointPair s).extra s = true) :
    (U.endpointTrialKind s).1.incident (!s) = false := by
  simp only [endpointTrialKind,h,dite_eq_left]
  cases s <;> rfl

theorem CommonMiddleWindow.endpointTrialMember_injective (U : CommonMiddleWindow) (s : Bool) :
    Injective (U.endpointTrialMember s) :=
  fun _ _ h => congrArg (fun p : U.EndpointMember s => p.2.1) h

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- The ordinary independent pair uses private split columns if
available. When only C is available, singleton incidence makes each
upper requirement at that column a separate physical bit. -/
theorem CommonMiddleWindow.independentEndpoint_splitColumn (U : CommonMiddleWindow)
    (s : Bool) (a col : ℕ) :
    (U.endpointPair s).privatePart s = true ∧ (U.endpointSplitTrial s col).1 = .inr col ∨
    ((U.endpointSplitTrial s col).1 = .inl col ∧
      Injective (fun p : U.EndpointMember s =>
        PrintedThreeTowerBit.lowerEndpoint s (U.endpointBitRow s a p) (.inl col))) := by
  by_cases hp : (U.endpointPair s).privatePart s = true
  · exact Or.inl ⟨hp,U.endpointSplitTrial_private s col hp⟩
  · have h : (U.endpointPair s).privatePart s = false := Bool.eq_false_iff.mpr hp
    exact Or.inr ⟨U.endpointSplitTrial_common s col h,U.endpoint_singletonIncidence_injective s a col h⟩

/-- Endpoints' bit occurrences in the legal window. The type Upper
consists of actually present positions (empty if there is no upper
sort); its coding exposes the upper class when that sort has extra
classes. -/
inductive LegalEndpointOccurrence (U : CommonMiddleWindow) (Parent Upper : Type*)
  | lower (s : Bool) (a : Parent) (p : U.EndpointMember s) (col : U.EndpointSplit s)
  | upper (s : Bool) (a : Parent) (p : U.EndpointMember s) (q : Upper)

def LegalEndpointOccurrence.owner {U : CommonMiddleWindow} {Parent Upper : Type*}
    (pc : Parent ↪ ℕ) (uc : Upper ↪ PrintedJunctionExtraMember) :
    LegalEndpointOccurrence U Parent Upper → PrintedThreeTowerBit
  | .lower s a p col => .lowerEndpoint s (U.endpointBitRow s (pc a) p) col.1
  | .upper s a p q =>
    .upperEndpoint ((U.endpointPair s).extra s) s (U.endpointBitRow s (pc a) p) (uc q)

def LegalEndpointOccurrence.free {U : CommonMiddleWindow} {Parent Upper : Type*}
    (s : Bool) (a : Parent) (n : ℕ) : U.EndpointSplit s ⊕ Upper → LegalEndpointOccurrence U Parent Upper
  | .inl c => .lower s a (U.endpointTrialMember s n) c
  | .inr q => .upper s a (U.endpointTrialMember s n) q

theorem LegalEndpointOccurrence.free_owner_injective {U : CommonMiddleWindow}
    {Parent Upper : Type*} (pc : Parent ↪ ℕ) (uc : Upper ↪ PrintedJunctionExtraMember)
    (s : Bool) (a : Parent) (n : ℕ) :
    Injective (fun q => (LegalEndpointOccurrence.free (U:=U) s a n q).owner pc uc) := by
  intro x y h
  have hp : ∀ b : Bool, (U.endpointPair s).extra s = b → U.endpointTrialBoth s = !b := by
    intro b h
    simp [CommonMiddleWindow.endpointTrialBoth,h]
  rcases x with ⟨x,hx⟩ | x <;> rcases y with ⟨y,hy⟩ | y
  · cases x <;> cases y <;>
      simp_all [LegalEndpointOccurrence.free,LegalEndpointOccurrence.owner,
        PrintedThreeTowerBit.lowerEndpoint]
  · cases x <;> cases he : (U.endpointPair s).extra s <;>
      simp_all [LegalEndpointOccurrence.free,LegalEndpointOccurrence.owner,
        U.endpointTrialMember_row,printedForcedEndRow,PrintedThreeTowerBit.lowerEndpoint,
        PrintedThreeTowerBit.upperEndpoint,hp _ he]
  · cases y <;> cases he : (U.endpointPair s).extra s <;>
      simp_all [LegalEndpointOccurrence.free,LegalEndpointOccurrence.owner,
        U.endpointTrialMember_row,printedForcedEndRow,PrintedThreeTowerBit.lowerEndpoint,
        PrintedThreeTowerBit.upperEndpoint,hp _ he]
  · cases he : (U.endpointPair s).extra s <;>
      simp_all [LegalEndpointOccurrence.free,LegalEndpointOccurrence.owner,
        U.endpointTrialMember_row,printedForcedEndRow,PrintedThreeTowerBit.upperEndpoint,
        hp _ he,Nat.pair_eq_pair,uc.injective.eq_iff]
    exact uc.injective (Prod.ext (Prod.ext h.1.1 h.1.2) h.2)

theorem LegalEndpointOccurrence.free_owner_trialNumber {U : CommonMiddleWindow}
    {Parent Upper : Type*} (pc : Parent ↪ ℕ) (uc : Upper ↪ PrintedJunctionExtraMember)
    (s : Bool) (a : Parent) (n : ℕ) (x : U.EndpointSplit s ⊕ Upper) :
    printedEndpointTrialNumber ((LegalEndpointOccurrence.free (U:=U) s a n x).owner pc uc) = n := by
  have hp : ∀ b : Bool, (U.endpointPair s).extra s = b → U.endpointTrialBoth s = !b := by
    intro b h
    simp [CommonMiddleWindow.endpointTrialBoth,h]
  rcases x with ⟨p,hp'⟩ | q
  · cases p <;> simp [LegalEndpointOccurrence.free,LegalEndpointOccurrence.owner,
      U.endpointTrialMember_row,PrintedThreeTowerBit.lowerEndpoint,printedForcedEndRow,printedEndpointTrialNumber]
  · cases he : (U.endpointPair s).extra s <;>
      simp [LegalEndpointOccurrence.free,LegalEndpointOccurrence.owner,
        U.endpointTrialMember_row,he,hp _ he,
        PrintedThreeTowerBit.upperEndpoint,printedForcedEndRow,printedEndpointTrialNumber]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- Fresh legal endpoint classes give the independent endpoint
pair its free lower and upper requests. In particular no extra
shared owner remains on such a row: if that sort is present,
the new class was taken confined to its endpoint. -/
theorem residual_legalIndependentEndpointClass {U : CommonMiddleWindow}
    {Parent Upper I : Type*} (pc : Parent ↪ ℕ) (uc : Upper ↪ PrintedJunctionExtraMember)
    (owner : I → PrintedThreeTowerBit) (loc : LegalEndpointOccurrence U Parent Upper → I)
    (loc_ok : ∀ x, owner (loc x) = x.owner pc uc) :
    {d : range owner → Bool | ∀ (s : Bool) (a : Parent)
      (J : Finset (U.EndpointSplit s ⊕ Upper)) (bits : ↥J → Bool) (N : ℕ),
      ∃ n ≥ N, ∀ x : ↥J,
        d ⟨owner (loc (LegalEndpointOccurrence.free s a n x.1)),mem_range_self _⟩ = bits x}
      ∈ residual (range owner → Bool) := by
  classical
  let : Countable Parent := pc.injective.countable
  let : Countable Upper := uc.injective.countable
  let A := Σ s : Bool, Parent × (Σ J : Finset (U.EndpointSplit s ⊕ Upper), ↥J → Bool)
  have : Countable A := by dsimp [A]; infer_instance
  let q (p : A) (n : ℕ) (x : ↥p.2.2.1) :=
    owner (loc (LegalEndpointOccurrence.free p.1 p.2.1 n x.1))
  have hq (p : A) (n : ℕ) : Injective (q p n) := by
    intro x y h
    apply Subtype.val_injective
    exact LegalEndpointOccurrence.free_owner_injective (U:=U) pc uc p.1 p.2.1 n
      (by simpa only [q,loc_ok] using h)
  have hi (p : A) (n : ℕ) (x : ↥p.2.2.1) : printedEndpointTrialNumber (q p n x) = n := by
    simp only [q,loc_ok,LegalEndpointOccurrence.free_owner_trialNumber]
  have h := residual_actualOwnedBitTrials owner (fun p : A => ↥p.2.2.1) q
    (fun p => p.2.2.2) (fun _ _ _ => mem_range_self _) hq
    (fun _ => printedEndpointTrialNumber) hi
  exact Filter.mem_of_superset h fun d hd s a J bits N => hd ⟨s,a,⟨J,bits⟩⟩ N

theorem CommonMiddleWindow.endpointTrialMember_avoids (U : CommonMiddleWindow) (s : Bool)
    (old : Finset (U.EndpointMember s)) :
    ∃ N : ℕ, ∀ n ≥ N, U.endpointTrialMember s n ∉ old := by
  classical
  let i (p : U.EndpointMember s) := p.2.1
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (old.image i)
  refine ⟨N,fun n hn hc => (not_lt_of_ge hn) (Finset.mem_range.mp (hN ?_))⟩
  exact Finset.mem_image.mpr ⟨U.endpointTrialMember s n,hc,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
noncomputable section

/-- A new extra class can be selected before any of its members.
A column is the actual two-sided forced singleton, read once per
(parent, class) in the preceding roster. -/
def printedExtraClassPort (s : Bool) (p n : ℕ) (q : ℕ × ℕ) : PrintedThreeTowerBit :=
  .extraCommon s (q.1,true,q.2) (p,n)

def printedNewExtraClassNumber : PrintedThreeTowerBit → ℕ
  | .extraCommon _ _ q => q.2
  | _ => 0

theorem printedExtraClassPort_injective (s : Bool) (p n : ℕ) :
    Injective (printedExtraClassPort s p n) := by
  intro x y h
  have he := (PrintedThreeTowerBit.extraCommon.inj h).2.1
  exact Prod.ext (congrArg (fun q : PrintedJunctionEndClass => q.1) he)
    (congrArg (fun q : PrintedJunctionEndClass => q.2.2) he)

/-- A new member of a fixed extra class chooses private lower bits
and all upper bits. The retained lower bits genuinely live on the
class and do not depend on this new member index. -/
def printedExtraMemberPort (s : Bool) (q : PrintedJunctionExtraClass) (n : ℕ) :
    PrintedJunctionEndMember ⊕ ℕ → PrintedThreeTowerBit
  | .inl r => .extraPrivate s r (q,n)
  | .inr u => .extraAbove s (q,n) u

def printedNewExtraMemberNumber : PrintedThreeTowerBit → ℕ
  | .extraPrivate _ _ member | .extraAbove _ member _ => member.2
  | _ => 0

theorem printedExtraMemberPort_on_actualLower (s : Bool) (q : PrintedJunctionExtraClass)
    (n : ℕ) (r : PrintedJunctionEndMember) (hp : r.1.2.1 = false) :
    printedExtraMemberPort s q n (.inl r) =
      PrintedThreeTowerBit.upperEndpoint true s r (q,n) := by
  simp [printedExtraMemberPort,PrintedThreeTowerBit.upperEndpoint,hp]

theorem printedExtraMemberPort_injective (s : Bool) (q : PrintedJunctionExtraClass)
    (n : ℕ) : Injective (printedExtraMemberPort s q n) := by
  intro x y h
  cases x <;> cases y <;> simp_all [printedExtraMemberPort]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

theorem CommonMiddleWindow.endpointBitRow_injective (U : CommonMiddleWindow) (s : Bool)
    (a : ℕ) : Injective (U.endpointBitRow s a) := by
  rintro ⟨kp,np,m⟩ ⟨kq,nq,l⟩ h
  have hc := (U.endpointClassOfRows s a _ _).mp (congrArg Prod.fst h)
  have hk : kp = kq := congrArg Prod.fst hc
  have hn : np = nq := congrArg Prod.snd hc
  subst kq nq
  have he : m = l := printedLocalMemberIndex_injective kp.2.2 (congrArg Prod.snd h)
  subst l
  rfl

def CommonMiddleWindow.endpointTwoSidedMember (U : CommonMiddleWindow) (s : Bool) (n : ℕ) :
    U.EndpointMember s :=
  ⟨⟨.twoSided,(U.endpointPair s).twoSided,rfl⟩,n,printedLocalMemberZero rfl⟩

theorem CommonMiddleWindow.endpointTwoSidedMember_row (U : CommonMiddleWindow) (s : Bool)
    (a n : ℕ) :
    U.endpointBitRow s a (U.endpointTwoSidedMember s n) = ((a,true,n),0) := by
  exact congrArg (fun j : ℕ => ((a,true,n),j))
    (printedLocalMemberIndex_zero (k:=.twoSided) (singleton:=fun e => !((U.endpointPair s).privatePart e))
      (s:=s) rfl)

abbrev CommonMiddleWindow.ExtraConfinedColumn (U : CommonMiddleWindow) (s : Bool) :=
  {p : U.EndpointMember s // (p.1.1 : SplitClassKind) ≠ .twoSided}

instance CommonMiddleWindow.endpointMemberCountable (U : CommonMiddleWindow) (s : Bool) :
    Countable (U.EndpointMember s) :=
  (U.endpointBitRow_injective s 0).countable

theorem CommonMiddleWindow.endpointExtra_confinedZero (U : CommonMiddleWindow) (s : Bool)
    (a : ℕ) (p : U.ExtraConfinedColumn s) : (U.endpointBitRow s a p.1).1.2.1 = false := by
  exact decide_eq_false p.2

/-- A physical extra member has actual parent, extra class, and
member coordinates. When k+2 is not addressed use a singleton
ExtraParent. When k+3 does not exist, Upper is empty. -/
inductive LegalExtraOccurrence (U : CommonMiddleWindow) (s : Bool) (Prev ExtraParent Upper : Type*)
  | lower (a : Prev) (p : U.EndpointMember s) (b : ExtraParent) (cls j : ℕ)
  | upper (b : ExtraParent) (cls j : ℕ) (q : Upper)

def LegalExtraOccurrence.owner {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ) :
    LegalExtraOccurrence U s Prev ExtraParent Upper → PrintedThreeTowerBit
  | .lower a p b cls j => .upperEndpoint true s (U.endpointBitRow s (pc a) p) ((ec b,cls),j)
  | .upper b cls j q => .extraAbove s ((ec b,cls),j) (uc q)

def LegalExtraOccurrence.classTrial {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (a : ExtraParent) (n : ℕ) :
    Prev × ℕ → LegalExtraOccurrence U s Prev ExtraParent Upper
  | (b,i) => .lower b (U.endpointTwoSidedMember s i) a n 0

def LegalExtraOccurrence.memberTrial {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (a : ExtraParent) (cls n : ℕ) :
    (Prev × U.ExtraConfinedColumn s) ⊕ Upper → LegalExtraOccurrence U s Prev ExtraParent Upper
  | .inl (b,p) => .lower b p.1 a cls n
  | .inr u => .upper a cls n u

theorem LegalExtraOccurrence.classTrial_owner {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ)
    (a : ExtraParent) (n : ℕ) (x : Prev × ℕ) :
    (LegalExtraOccurrence.classTrial (U:=U) (s:=s) a n x).owner pc ec uc =
      printedExtraClassPort s (ec a) n (pc x.1,x.2) := by
  simp [LegalExtraOccurrence.classTrial,LegalExtraOccurrence.owner,
    U.endpointTwoSidedMember_row,PrintedThreeTowerBit.upperEndpoint,printedExtraClassPort]

theorem LegalExtraOccurrence.sameClass_twoSided {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ)
    (a : ExtraParent) (n j k : ℕ) (b : Prev) (i : ℕ) :
    (LegalExtraOccurrence.lower (U:=U) b (U.endpointTwoSidedMember s i) a n j).owner pc ec uc =
      (LegalExtraOccurrence.lower (U:=U) b (U.endpointTwoSidedMember s i) a n k).owner pc ec uc := by
  simp [LegalExtraOccurrence.owner,U.endpointTwoSidedMember_row,PrintedThreeTowerBit.upperEndpoint]

def LegalExtraOccurrence.memberPortCode {U : CommonMiddleWindow} {s : Bool}
    {Prev Upper : Type*} (pc : Prev ↪ ℕ) (uc : Upper ↪ ℕ) :
    (Prev × U.ExtraConfinedColumn s) ⊕ Upper → PrintedJunctionEndMember ⊕ ℕ :=
  Sum.map (fun e => U.endpointBitRow s (pc e.1) e.2.1) uc

theorem LegalExtraOccurrence.memberPortCode_injective {U : CommonMiddleWindow} {s : Bool}
    {Prev Upper : Type*} (pc : Prev ↪ ℕ) (uc : Upper ↪ ℕ) :
    Injective (LegalExtraOccurrence.memberPortCode (U:=U) (s:=s) pc uc) := by
  intro x y h
  rcases x with ⟨a,p⟩ | x <;> rcases y with ⟨b,q⟩ | y <;>
    simp only [LegalExtraOccurrence.memberPortCode,Sum.map_inl,Sum.map_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  · have hp : pc a = pc b := congrArg (fun x : PrintedJunctionEndMember => x.1.1) h
    have hab := pc.injective hp
    subst b
    have he : p = q := Subtype.val_injective (U.endpointBitRow_injective s (pc a) h)
    rw [he]
  · exact congrArg Sum.inr (uc.injective h)

theorem LegalExtraOccurrence.memberTrial_owner {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ)
    (a : ExtraParent) (cls n : ℕ) (x : (Prev × U.ExtraConfinedColumn s) ⊕ Upper) :
    (LegalExtraOccurrence.memberTrial (U:=U) (s:=s) a cls n x).owner pc ec uc =
      printedExtraMemberPort s (ec a,cls) n (LegalExtraOccurrence.memberPortCode pc uc x) := by
  rcases x with ⟨b,p⟩ | u
  · simp [LegalExtraOccurrence.memberTrial,LegalExtraOccurrence.memberPortCode,
      LegalExtraOccurrence.owner,PrintedThreeTowerBit.upperEndpoint,
      (U.endpointExtra_confinedZero s (pc b) p),printedExtraMemberPort]
  · rfl

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- The two roster interfaces give exactly one physically
occurring bit, not separate freely chosen bits. -/
theorem LegalExtraOccurrence.lower_is_endpoint_upper {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ)
    (he : (U.endpointPair s).extra s = true)
    (encode : (ExtraParent × ℕ × ℕ) ↪ PrintedJunctionExtraMember)
    (hEncode : ∀ b c j, encode (b,c,j) = ((ec b,c),j))
    (a : Prev) (p : U.EndpointMember s) (b : ExtraParent) (cls j : ℕ) :
    (LegalExtraOccurrence.lower a p b cls j).owner pc ec uc =
      (LegalEndpointOccurrence.upper s a p (b,cls,j)).owner pc encode := by
  simp [LegalExtraOccurrence.owner,LegalEndpointOccurrence.owner,he,hEncode]

theorem residual_legalExtraClass {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper I : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ)
    (owner : I → PrintedThreeTowerBit) (loc : LegalExtraOccurrence U s Prev ExtraParent Upper → I)
    (loc_ok : ∀ x, owner (loc x) = x.owner pc ec uc) :
    {d : range owner → Bool | ∀ (a : ExtraParent) (J : Finset (Prev × ℕ))
      (bits : ↥J → Bool) (N : ℕ), ∃ n ≥ N, ∀ x : ↥J,
        d ⟨owner (loc (LegalExtraOccurrence.classTrial a n x.1)),mem_range_self _⟩ = bits x}
      ∈ residual (range owner → Bool) := by
  classical
  let : Countable Prev := pc.injective.countable
  let : Countable ExtraParent := ec.injective.countable
  let A := ExtraParent × (Σ J : Finset (Prev × ℕ), ↥J → Bool)
  have : Countable A := by dsimp [A]; infer_instance
  let q (p : A) (n : ℕ) (x : ↥p.2.1) :=
    owner (loc (LegalExtraOccurrence.classTrial p.1 n x.1))
  have hq (p : A) (n : ℕ) : Injective (q p n) := by
    intro x y h
    apply Subtype.val_injective
    have hp := printedExtraClassPort_injective s (ec p.1) n
      (by simpa only [q,loc_ok,LegalExtraOccurrence.classTrial_owner] using h)
    exact Prod.ext (pc.injective (congrArg Prod.fst hp)) (congrArg (fun z : ℕ × ℕ => z.2) hp)
  have hi (p : A) (n : ℕ) (x : ↥p.2.1) : printedNewExtraClassNumber (q p n x) = n := by
    simp [q,loc_ok,LegalExtraOccurrence.classTrial_owner,printedNewExtraClassNumber,printedExtraClassPort]
  have h := residual_actualOwnedBitTrials owner (fun p : A => ↥p.2.1) q
    (fun p => p.2.2) (fun _ _ _ => mem_range_self _) hq
    (fun _ => printedNewExtraClassNumber) hi
  exact Filter.mem_of_superset h fun d hd a J bits N => hd ⟨a,⟨J,bits⟩⟩ N

theorem residual_legalExtraMember {U : CommonMiddleWindow} {s : Bool}
    {Prev ExtraParent Upper I : Type*} (pc : Prev ↪ ℕ) (ec : ExtraParent ↪ ℕ) (uc : Upper ↪ ℕ)
    (owner : I → PrintedThreeTowerBit) (loc : LegalExtraOccurrence U s Prev ExtraParent Upper → I)
    (loc_ok : ∀ x, owner (loc x) = x.owner pc ec uc) :
    {d : range owner → Bool | ∀ (a : ExtraParent) (cls : ℕ)
      (J : Finset ((Prev × U.ExtraConfinedColumn s) ⊕ Upper))
      (bits : ↥J → Bool) (N : ℕ), ∃ n ≥ N, ∀ x : ↥J,
        d ⟨owner (loc (LegalExtraOccurrence.memberTrial a cls n x.1)),mem_range_self _⟩ = bits x}
      ∈ residual (range owner → Bool) := by
  classical
  let : Countable Prev := pc.injective.countable
  let : Countable ExtraParent := ec.injective.countable
  let : Countable Upper := uc.injective.countable
  let A := (ExtraParent × ℕ) × (Σ J : Finset ((Prev × U.ExtraConfinedColumn s) ⊕ Upper), ↥J → Bool)
  have : Countable A := by dsimp [A,CommonMiddleWindow.ExtraConfinedColumn]; infer_instance
  let q (p : A) (n : ℕ) (x : ↥p.2.1) :=
    owner (loc (LegalExtraOccurrence.memberTrial p.1.1 p.1.2 n x.1))
  have hq (p : A) (n : ℕ) : Injective (q p n) := by
    intro x y h
    apply Subtype.val_injective
    apply LegalExtraOccurrence.memberPortCode_injective (U:=U) (s:=s) pc uc
    apply printedExtraMemberPort_injective s (ec p.1.1,p.1.2) n
    simpa only [q,loc_ok,LegalExtraOccurrence.memberTrial_owner] using h
  have hi (p : A) (n : ℕ) (x : ↥p.2.1) : printedNewExtraMemberNumber (q p n x) = n := by
    rcases x with ⟨x,hx⟩
    rcases x with x | x <;> simp [q,loc_ok,LegalExtraOccurrence.memberTrial_owner,
      LegalExtraOccurrence.memberPortCode,printedExtraMemberPort,printedNewExtraMemberNumber]
  have h := residual_actualOwnedBitTrials owner (fun p : A => ↥p.2.1) q
    (fun p => p.2.2) (fun _ _ _ => mem_range_self _) hq
    (fun _ => printedNewExtraMemberNumber) hi
  exact Filter.mem_of_superset h fun d hd a cls J bits N => hd ⟨⟨a,cls⟩,⟨J,bits⟩⟩ N

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
noncomputable section
def OwnedBitAgreement {I : Type u} {J : Type v} (owner : I → J) (f : I → Bool) : Prop :=
  ∀ i j, owner i = owner j → f i = f j

/-- Quotient by the actual equality of bit owners is literally a
product of independent bits, with a continuous two-way readback.
This is not a claim that any of the three raw pair projections
from the common-middle table is open. -/
def bitOwnerHomeomorph {I : Type u} {J : Type v} (owner : I → J) :
    (range owner → Bool) ≃ₜ {f : I → Bool // OwnedBitAgreement owner f} := by
  classical
  let representative (j : range owner) : I := j.2.choose
  have hs (j : range owner) : owner (representative j) = j.1 := j.2.choose_spec
  refine
    { toEquiv :=
      { toFun := fun g => ⟨fun i => g ⟨owner i,mem_range_self i⟩,fun i j h =>
          congrArg g (Subtype.ext h)⟩
        invFun := fun f j => f.1 (representative j)
        left_inv := fun g => funext fun j => congrArg g (Subtype.ext (hs j))
        right_inv := fun f => Subtype.ext (funext fun i => f.2 _ _ (hs ⟨_,mem_range_self i⟩)) }
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    exact continuous_pi (fun i => continuous_apply (⟨owner i,mem_range_self i⟩ : range owner))
  · exact continuous_pi (fun j => (continuous_apply (representative j)).comp continuous_subtype_val)

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- Pair 1 and pair 2 share only their declared two-sided class
columns; a confined class never acquires an unintended identity
with the opposite tower. Parent and physical column are included. -/
theorem printedThreeTower_crossCommon_iff (s : Bool)
    (m : PrintedJunctionMiddleMember) (e : PrintedJunctionEndMember) (i j : ℕ) :
    PrintedThreeTowerBit.lowerMiddle m (.inl (s,i)) =
      PrintedThreeTowerBit.lowerEndpoint s e (.inl j) ↔
      m.1 = e.1.1 ∧ (m.classOn s).1 = true ∧ e.1.2.1 = true ∧
        (m.classOn s).2 = e.1.2.2 ∧ i = j := by
  cases hm : (m.classOn s).1 <;> cases he : e.1.2.1 <;>
    simp [PrintedThreeTowerBit.lowerMiddle,PrintedThreeTowerBit.lowerEndpoint,
      PrintedJunctionClassKind.middle,PrintedJunctionClassKind.endpoint,hm,he]

def endpointUpperIndex {P : Type*} (pc : P ↪ ℕ) :
    (P × ℕ × ℕ) ↪ PrintedJunctionExtraMember where
  toFun x := ((pc x.1,x.2.1),x.2.2)
  inj' := by
    rintro ⟨a,c,j⟩ ⟨b,d,k⟩ h
    have hab := pc.injective (congrArg (fun x : PrintedJunctionExtraMember => x.1.1) h)
    have hcd := congrArg (fun x : PrintedJunctionExtraMember => x.1.2) h
    have hjk := congrArg (fun x : PrintedJunctionExtraMember => x.2) h
    exact Prod.ext hab (Prod.ext hcd hjk)

/-- Complete physically licensed occurrence catalogue for the
constrained bit window. All three views share this one owner range.
The parents use the same physical prefix; upper occurrences vanish
if the corresponding physical roster is empty. -/
inductive LegalJunctionOccurrence (U : CommonMiddleWindow) (Parent NextParent MidUpper ThirdUpper : Type)
  | middle : LegalMiddleOccurrence U Parent MidUpper →
      LegalJunctionOccurrence U Parent NextParent MidUpper ThirdUpper
  | endpoint : LegalEndpointOccurrence U Parent (NextParent × ℕ × ℕ) →
      LegalJunctionOccurrence U Parent NextParent MidUpper ThirdUpper
  | extra (s : Bool) (h : (U.endpointPair s).extra s = true) :
      LegalExtraOccurrence U s Parent NextParent ThirdUpper →
      LegalJunctionOccurrence U Parent NextParent MidUpper ThirdUpper

def LegalJunctionOccurrence.owner {U : CommonMiddleWindow} {Parent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    LegalJunctionOccurrence U Parent NextParent MidUpper ThirdUpper → PrintedThreeTowerBit
  | .middle p => p.owner pc mc
  | .endpoint p => p.owner pc (endpointUpperIndex nc)
  | .extra _ _ p => p.owner pc nc tc

theorem LegalJunctionOccurrence.sameEndpointExtraBit {U : CommonMiddleWindow}
    {Parent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ)
    (s : Bool) (h : (U.endpointPair s).extra s = true)
    (a : Parent) (p : U.EndpointMember s) (b : NextParent) (c j : ℕ) :
    (LegalJunctionOccurrence.extra s h (.lower a p b c j)).owner pc nc mc tc =
      (LegalJunctionOccurrence.endpoint (.upper s a p (b,c,j))).owner pc nc mc tc := by
  exact LegalExtraOccurrence.lower_is_endpoint_upper pc nc tc h
    (endpointUpperIndex nc) (fun _ _ _ => rfl) a p b c j

def LegalJunctionOccurrence.junctionBits {U : CommonMiddleWindow}
    {Parent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    (range (LegalJunctionOccurrence.owner (U:=U) pc nc mc tc) → Bool) ≃ₜ
      {f : LegalJunctionOccurrence U Parent NextParent MidUpper ThirdUpper → Bool //
        OwnedBitAgreement (LegalJunctionOccurrence.owner pc nc mc tc) f} :=
  bitOwnerHomeomorph (LegalJunctionOccurrence.owner pc nc mc tc)

inductive LegalJunctionTrial (U : CommonMiddleWindow) (Parent NextParent : Type)
  | middle (s : Bool) (a : Parent) (c : U.IncidentClass s) (j : ℕ)
  | endpoint (s : Bool) (a : Parent)
  | extraClass (s : Bool) (h : (U.endpointPair s).extra s = true) (a : NextParent)
  | extraMember (s : Bool) (h : (U.endpointPair s).extra s = true) (a : NextParent) (cls : ℕ)

def LegalJunctionTrial.Port {U : CommonMiddleWindow} {Parent NextParent : Type}
    (MidUpper ThirdUpper : Type) :
    LegalJunctionTrial U Parent NextParent → Type
  | .middle .. => LegalMiddleFreePort MidUpper
  | .endpoint s _ => U.EndpointSplit s ⊕ (NextParent × ℕ × ℕ)
  | .extraClass .. => Parent × ℕ
  | .extraMember s .. => (Parent × U.ExtraConfinedColumn s) ⊕ ThirdUpper

def LegalJunctionTrial.occurrence {U : CommonMiddleWindow}
    {Parent NextParent MidUpper ThirdUpper : Type}
    (p : LegalJunctionTrial U Parent NextParent) (n : ℕ) :
    p.Port MidUpper ThirdUpper → LegalJunctionOccurrence U Parent NextParent MidUpper ThirdUpper :=
  match p with
  | .middle s a c j => fun x => .middle (LegalMiddleOccurrence.free s a c j n x)
  | .endpoint s a => fun x => .endpoint (LegalEndpointOccurrence.free s a n x)
  | .extraClass s h a => fun x => .extra s h (LegalExtraOccurrence.classTrial a n x)
  | .extraMember s h a cls => fun x => .extra s h (LegalExtraOccurrence.memberTrial a cls n x)

def LegalJunctionTrial.ready {U : CommonMiddleWindow} {Parent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ)
    (d : range (LegalJunctionOccurrence.owner (U:=U) pc nc mc tc) → Bool)
    (p : LegalJunctionTrial U Parent NextParent) : Prop :=
  ∀ (J : Finset (p.Port MidUpper ThirdUpper)) (bits : ↥J → Bool) (N : ℕ),
    ∃ n ≥ N, ∀ x : ↥J,
      d ⟨(p.occurrence n x.1).owner pc nc mc tc,mem_range_self _⟩ = bits x

/-- The important quantifier is one physical bit assignment
that works for all four families and for both adjacent views. -/
theorem residual_legalJunctionTrials {U : CommonMiddleWindow}
    {Parent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    {d | ∀ p : LegalJunctionTrial U Parent NextParent, p.ready pc nc mc tc d} ∈
      residual (range (LegalJunctionOccurrence.owner (U:=U) pc nc mc tc) → Bool) := by
  let ow := LegalJunctionOccurrence.owner (U:=U) pc nc mc tc
  have hm := residual_legalMiddleMember pc mc ow LegalJunctionOccurrence.middle (fun _ => rfl)
  have he := residual_legalIndependentEndpointClass pc (endpointUpperIndex nc) ow
    LegalJunctionOccurrence.endpoint (fun _ => rfl)
  have hc (s : {s : Bool // (U.endpointPair s).extra s = true}) :=
    residual_legalExtraClass pc nc tc ow (LegalJunctionOccurrence.extra s.1 s.2) (fun _ => rfl)
  have hv (s : {s : Bool // (U.endpointPair s).extra s = true}) :=
    residual_legalExtraMember pc nc tc ow (LegalJunctionOccurrence.extra s.1 s.2) (fun _ => rfl)
  filter_upwards [hm,he,eventually_countable_forall.mpr hc,eventually_countable_forall.mpr hv]
    with d md ed cd vd
  intro p
  cases p with
  | middle s a c j => exact md s a c j
  | endpoint s a => exact ed s a
  | extraClass s h a => exact cd ⟨s,h⟩ a
  | extraMember s h a cls => exact vd ⟨s,h⟩ a cls

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

instance : Countable PrintedJunctionClassKind := by
  let c : PrintedJunctionClassKind → ℕ
    | .endpointOnly => 0
    | .middleOnly => 1
    | .twoSided => 2
  exact Function.Injective.countable (f:=c) (by
    intro a b h
    cases a <;> cases b <;> simp_all [c])

instance : Countable PrintedThreeTowerBit := by
  let V (i : Fin 9) : Set PrintedThreeTowerBit :=
    match i.1 with
    | 0 => range fun p : Bool × ℕ × PrintedJunctionClassKind × ℕ × ℕ =>
      .common p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    | 1 => range fun p : PrintedJunctionMiddleMember × ℕ => .middlePrivate p.1 p.2
    | 2 => range fun p : Bool × PrintedJunctionEndMember × ℕ => .endpointPrivate p.1 p.2.1 p.2.2
    | 3 => range fun p : PrintedJunctionMiddleMember × ℕ => .middleAbove p.1 p.2
    | 4 => range fun p : Bool × PrintedJunctionEndMember × ℕ => .endpointAbove p.1 p.2.1 p.2.2
    | 5 => range fun p : Bool × PrintedJunctionEndClass × PrintedJunctionExtraClass =>
      .extraCommon p.1 p.2.1 p.2.2
    | 6 => range fun p : Bool × PrintedJunctionEndMember × PrintedJunctionExtraMember =>
      .extraPrivate p.1 p.2.1 p.2.2
    | _ => range fun p : Bool × PrintedJunctionExtraMember × ℕ => .extraAbove p.1 p.2.1 p.2.2
  have hV (i : Fin 9) : (V i).Countable := by
    fin_cases i <;> exact countable_range _
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hV).mono
  intro x _
  apply mem_iUnion.mpr
  cases x with
  | common s p k i j => exact ⟨0,⟨(s,p,k,i,j),rfl⟩⟩
  | middlePrivate p j => exact ⟨1,⟨(p,j),rfl⟩⟩
  | endpointPrivate s p j => exact ⟨2,⟨(s,p,j),rfl⟩⟩
  | middleAbove p j => exact ⟨3,⟨(p,j),rfl⟩⟩
  | endpointAbove s p j => exact ⟨4,⟨(s,p,j),rfl⟩⟩
  | extraCommon s p q => exact ⟨5,⟨(s,p,q),rfl⟩⟩
  | extraPrivate s p q => exact ⟨6,⟨(s,p,q),rfl⟩⟩
  | extraAbove s p j => exact ⟨7,⟨(s,p,j),rfl⟩⟩

theorem exists_legalJunctionTrialAssignment {U : CommonMiddleWindow}
    {Parent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    ∃ d : range (LegalJunctionOccurrence.owner (U:=U) pc nc mc tc) → Bool,
      ∀ p : LegalJunctionTrial U Parent NextParent, p.ready pc nc mc tc d :=
  (dense_of_mem_residual (residual_legalJunctionTrials (U:=U) pc nc mc tc)).nonempty

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- Raw split-rank datum identities. A column in C_i shares its
incoming datum with the middle, while D and endpoint-private
columns do not. An addressed column has its actual parent in the key. -/
inductive PrintedSplitDatum
  | common (side : Bool) (parent j : ℕ)
  | middleD (parent j : ℕ)
  | endpointPrivate (side : Bool) (parent j : ℕ)
  deriving DecidableEq

def PrintedSplitDatum.index : PrintedSplitDatum → ℕ
  | .common _ _ j | .middleD _ j | .endpointPrivate _ _ j => j

inductive PrintedExtendedJunctionBit
  | window (q : PrintedThreeTowerBit)
  | incoming (p : PrintedSplitDatum) (lower : ℕ)

def PrintedExtendedJunctionBit.splitTrialNumber : PrintedExtendedJunctionBit → ℕ
  | .incoming p _ => p.index
  | .window (.common _ _ _ _ c) | .window (.middlePrivate _ c)
    | .window (.endpointPrivate _ _ c) => (Nat.unpair c).2
  | _ => 0

abbrev LegalSplitLeg := Unit ⊕ Bool

def CommonMiddleWindow.endpointSplitDatum (U : CommonMiddleWindow) (s : Bool)
    (a j : ℕ) : PrintedSplitDatum :=
  if (U.endpointPair s).privatePart s then .endpointPrivate s a j else .common s a j

theorem CommonMiddleWindow.endpointSplitDatum_index (U : CommonMiddleWindow) (s : Bool)
    (a j : ℕ) : (U.endpointSplitDatum s a j).index = j := by
  cases he : (U.endpointPair s).privatePart s <;> simp [endpointSplitDatum,PrintedSplitDatum.index,he]

def CommonMiddleWindow.splitUpperRoster (U : CommonMiddleWindow) :
    LegalSplitLeg → Type
  | .inl _ => U.FirstSuccessor
  | .inr s => U.EndpointMember s

instance CommonMiddleWindow.splitUpperRoster_countable (U : CommonMiddleWindow) (s : LegalSplitLeg) :
    Countable (U.splitUpperRoster s) := by
  cases s <;> dsimp [splitUpperRoster] <;> infer_instance

theorem CommonMiddleWindow.bitRow_jointInjective (U : CommonMiddleWindow) {P : Type}
    (pc : P ↪ ℕ) : Injective (fun q : P × U.FirstSuccessor => U.bitRow (pc q.1) q.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  have hab : a = b := pc.injective (congrArg (fun x : PrintedJunctionMiddleMember => x.1) h)
  subst b
  exact Prod.ext rfl (U.bitRow_injective (pc a) h)

theorem CommonMiddleWindow.endpointRow_jointInjective (U : CommonMiddleWindow) (s : Bool)
    {P : Type} (pc : P ↪ ℕ) :
    Injective (fun q : P × U.EndpointMember s => U.endpointBitRow s (pc q.1) q.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  have hab : a = b := pc.injective (congrArg (fun x : PrintedJunctionEndMember => x.1.1) h)
  subst b
  exact Prod.ext rfl (U.endpointBitRow_injective s (pc a) h)

theorem CommonMiddleWindow.endCommonOwner_jointInjective (U : CommonMiddleWindow) (s : Bool)
    {P : Type} (pc : P ↪ ℕ) (col : ℕ) (h : (U.endpointPair s).privatePart s = false) :
    Injective (fun q : P × U.EndpointMember s =>
      PrintedThreeTowerBit.lowerEndpoint s (U.endpointBitRow s (pc q.1) q.2) (.inl col)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ hEq
  have he : pc a = pc b := (PrintedThreeTowerBit.common.inj hEq).2.1
  have hab := pc.injective he
  subst b
  exact Prod.ext rfl (U.endpoint_singletonIncidence_injective s (pc a) col h hEq)

def CommonMiddleWindow.splitTrialData (U : CommonMiddleWindow) :
    LegalSplitLeg → ℕ → ℕ → PrintedSplitDatum
  | .inl _, a, n => .middleD a n
  | .inr s, a, n => U.endpointSplitDatum s a n

def CommonMiddleWindow.splitTrialUpper (U : CommonMiddleWindow) {P : Type} (pc : P ↪ ℕ) :
    (s : LegalSplitLeg) → ℕ → ℕ → P × U.splitUpperRoster s → PrintedThreeTowerBit
  | .inl _, a, n, (b,q) =>
    .lowerMiddle (U.bitRow (pc b) q) (middlePhysicalColumn (.inr (.inr (Nat.pair a n))))
  | .inr s, a, n, (b,q) =>
    .lowerEndpoint s (U.endpointBitRow s (pc b) q) (U.endpointSplitTrial s (Nat.pair a n)).1

theorem CommonMiddleWindow.splitTrialUpper_injective (U : CommonMiddleWindow)
    {P : Type} (pc : P ↪ ℕ) (s : LegalSplitLeg) (a n : ℕ) :
    Injective (U.splitTrialUpper pc s a n) := by
  cases s with
  | inl _ =>
    intro x y h
    exact U.bitRow_jointInjective pc (PrintedThreeTowerBit.middlePrivate.inj h).1
  | inr s =>
    cases hp : (U.endpointPair s).privatePart s
    · change Injective (fun q : P × U.EndpointMember s => PrintedThreeTowerBit.lowerEndpoint s (U.endpointBitRow s (pc q.1) q.2)
          (U.endpointSplitTrial s (Nat.pair a n)).1)
      rw [U.endpointSplitTrial_common s _ hp]
      exact U.endCommonOwner_jointInjective s pc _ hp
    · intro x y h
      change PrintedThreeTowerBit.lowerEndpoint s (U.endpointBitRow s (pc x.1) x.2)
        (U.endpointSplitTrial s (Nat.pair a n)).1 =
        PrintedThreeTowerBit.lowerEndpoint s (U.endpointBitRow s (pc y.1) y.2)
        (U.endpointSplitTrial s (Nat.pair a n)).1 at h
      rw [U.endpointSplitTrial_private s _ hp] at h
      exact U.endpointRow_jointInjective s pc (PrintedThreeTowerBit.endpointPrivate.inj h).2.1

theorem CommonMiddleWindow.splitTrialUpper_number (U : CommonMiddleWindow)
    {P : Type} (pc : P ↪ ℕ) (s : LegalSplitLeg) (a n : ℕ) (p : P × U.splitUpperRoster s) :
    (PrintedExtendedJunctionBit.window (U.splitTrialUpper pc s a n p)).splitTrialNumber = n := by
  cases s with
  | inl _ => exact congrArg Prod.snd (Nat.unpair_pair a n)
  | inr s =>
    cases hp : (U.endpointPair s).privatePart s
    · change PrintedExtendedJunctionBit.splitTrialNumber (.window (PrintedThreeTowerBit.lowerEndpoint
        s (U.endpointBitRow s (pc p.1) p.2) (U.endpointSplitTrial s (Nat.pair a n)).1)) = n
      rw [U.endpointSplitTrial_common s _ hp]
      exact congrArg Prod.snd (Nat.unpair_pair a n)
    · change PrintedExtendedJunctionBit.splitTrialNumber (.window (PrintedThreeTowerBit.lowerEndpoint
        s (U.endpointBitRow s (pc p.1) p.2) (U.endpointSplitTrial s (Nat.pair a n)).1)) = n
      rw [U.endpointSplitTrial_private s _ hp]
      exact congrArg Prod.snd (Nat.unpair_pair a n)

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- Only actual lower or upper positions are requested. In
particular neither a fictitious predecessor at a limit/zero nor
a fictitious successor at the top is admitted. -/
abbrev CommonMiddleWindow.SplitTrialPort (U : CommonMiddleWindow) (s : LegalSplitLeg)
    (Lower UpperParent : Type) :=
  Lower ⊕ (UpperParent × U.splitUpperRoster s)

def CommonMiddleWindow.splitTrialOwner (U : CommonMiddleWindow)
    {Lower UpperParent : Type} (lc : Lower ↪ ℕ) (uc : UpperParent ↪ ℕ) (s : LegalSplitLeg)
    (a n : ℕ) : U.SplitTrialPort s Lower UpperParent → PrintedExtendedJunctionBit
  | .inl p => .incoming (U.splitTrialData s a n) (lc p)
  | .inr p => .window (U.splitTrialUpper uc s a n p)

theorem CommonMiddleWindow.splitTrialOwner_injective (U : CommonMiddleWindow)
    {Lower UpperParent : Type} (lc : Lower ↪ ℕ) (uc : UpperParent ↪ ℕ)
    (s : LegalSplitLeg) (a n : ℕ) :
    Injective (U.splitTrialOwner lc uc s a n) := by
  intro x y h
  cases x <;> cases y <;>
    simp_all [splitTrialOwner,lc.injective.eq_iff,(U.splitTrialUpper_injective uc s a n).eq_iff]

theorem CommonMiddleWindow.splitTrialOwner_number (U : CommonMiddleWindow)
    {Lower UpperParent : Type} (lc : Lower ↪ ℕ) (uc : UpperParent ↪ ℕ)
    (s : LegalSplitLeg) (a n : ℕ) (p : U.SplitTrialPort s Lower UpperParent) :
    (U.splitTrialOwner lc uc s a n p).splitTrialNumber = n := by
  rcases p with p | p
  · change (U.splitTrialData s a n).index = n
    cases s with
    | inl _ => rfl
    | inr k => exact U.endpointSplitDatum_index k a n
  · exact U.splitTrialUpper_number uc s a n p

/-- Actual owner membership is required. The theorem does not
allow phantom independence, or assume that projecting to either
one of the pair charts is category preserving. -/
theorem residual_legalSplitTrials {U : CommonMiddleWindow}
    {Parent Lower UpperParent : Type} {I : Type*}
    (pc : Parent ↪ ℕ) (lc : Lower ↪ ℕ) (uc : UpperParent ↪ ℕ)
    (owner : I → PrintedExtendedJunctionBit)
    (loc : ∀ (s : LegalSplitLeg), Parent → ℕ → U.SplitTrialPort s Lower UpperParent → I)
    (loc_ok : ∀ s a n x, owner (loc s a n x) = U.splitTrialOwner lc uc s (pc a) n x) :
    {d : range owner → Bool | ∀ (s : LegalSplitLeg) (a : Parent)
      (J : Finset (U.SplitTrialPort s Lower UpperParent)) (bits : ↥J → Bool) (N : ℕ),
      ∃ n ≥ N, ∀ x : ↥J, d ⟨owner (loc s a n x.1),mem_range_self _⟩ = bits x}
      ∈ residual (range owner → Bool) := by
  classical
  let : Countable Parent := pc.injective.countable
  let : Countable UpperParent := uc.injective.countable
  let : Countable Lower := lc.injective.countable
  let A := Σ s : LegalSplitLeg, Parent × (Σ J : Finset (U.SplitTrialPort s Lower UpperParent), ↥J → Bool)
  have : Countable A := by dsimp [A,LegalSplitLeg,CommonMiddleWindow.SplitTrialPort]; infer_instance
  let q (p : A) (n : ℕ) (x : ↥p.2.2.1) := owner (loc p.1 p.2.1 n x.1)
  have hq (p : A) (n : ℕ) : Injective (q p n) := by
    intro x y h
    apply Subtype.val_injective
    exact U.splitTrialOwner_injective lc uc p.1 (pc p.2.1) n
      (by simpa only [q,loc_ok] using h)
  have hi (p : A) (n : ℕ) (x : ↥p.2.2.1) : (q p n x).splitTrialNumber = n := by
    simp only [q,loc_ok,U.splitTrialOwner_number]
  have h := residual_actualOwnedBitTrials owner (fun p : A => ↥p.2.2.1) q
    (fun p => p.2.2.2) (fun _ _ _ => mem_range_self _) hq
    (fun _ => PrintedExtendedJunctionBit.splitTrialNumber) hi
  exact Filter.mem_of_superset h fun d hd s a J bits N => hd ⟨s,a,⟨J,bits⟩⟩ N

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- Restriction along an injective coordinate map, not a map
between the raw pair spaces. All coordinates outside its range
stay independent. -/
theorem boolCoordinateRestriction_open {I J : Type*} (e : I ↪ J) :
    IsOpenQuotientMap (fun d : J → Bool => fun i => d (e i)) := by
  let F := payloadSplit (fun _ : J => Bool) (range e)
  let G := (Homeomorph.piCongrLeft (Y := fun _ : range e => Bool)
    (Equiv.ofInjective e e.injective)).symm
  have h : (fun d : J → Bool => fun i => d (e i)) =
      fun d => G (F d).1 := rfl
  rw [h]
  exact ⟨fun z => ⟨F.symm (G.symm z,fun _ => false),by simp⟩,
    G.continuous.comp (continuous_fst.comp F.continuous),
    G.isOpenMap.comp (isOpenMap_fst.comp F.isOpenMap)⟩

abbrev LegalSplitDemandOccurrence (U : CommonMiddleWindow) (Parent Lower UpperParent : Type) :=
  Σ s : LegalSplitLeg, Parent × ℕ × U.SplitTrialPort s Lower UpperParent

abbrev LegalExtendedJunctionOccurrence (U : CommonMiddleWindow)
    (Parent Lower SuccessorParent NextParent MidUpper ThirdUpper : Type) :=
  LegalJunctionOccurrence U SuccessorParent NextParent MidUpper ThirdUpper ⊕
    LegalSplitDemandOccurrence U Parent Lower SuccessorParent

def LegalExtendedJunctionOccurrence.owner {U : CommonMiddleWindow}
    {Parent Lower SuccessorParent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (lc : Lower ↪ ℕ) (sc : SuccessorParent ↪ ℕ)
    (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    LegalExtendedJunctionOccurrence U Parent Lower SuccessorParent NextParent MidUpper ThirdUpper →
      PrintedExtendedJunctionBit
  | .inl x => .window (x.owner sc nc mc tc)
  | .inr ⟨s,a,n,p⟩ => U.splitTrialOwner lc sc s (pc a) n p

def legalWindowKeyEmbedding {U : CommonMiddleWindow}
    {Parent Lower SuccessorParent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (lc : Lower ↪ ℕ) (sc : SuccessorParent ↪ ℕ)
    (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    range (LegalJunctionOccurrence.owner (U:=U) sc nc mc tc) ↪
      range (LegalExtendedJunctionOccurrence.owner (U:=U) pc lc sc nc mc tc) where
  toFun x := ⟨.window x.1,by
    obtain ⟨p,hp⟩ := x.2
    exact ⟨.inl p,congrArg PrintedExtendedJunctionBit.window hp⟩⟩
  inj' := fun _ _ h => Subtype.ext ((PrintedExtendedJunctionBit.window.inj
    (congrArg Subtype.val h)))

theorem residual_legalExtendedJunctionTrials {U : CommonMiddleWindow}
    {Parent Lower SuccessorParent NextParent MidUpper ThirdUpper : Type}
    (pc : Parent ↪ ℕ) (lc : Lower ↪ ℕ) (sc : SuccessorParent ↪ ℕ)
    (nc : NextParent ↪ ℕ) (mc : MidUpper ↪ ℕ) (tc : ThirdUpper ↪ ℕ) :
    let own := LegalExtendedJunctionOccurrence.owner (U:=U) pc lc sc nc mc tc
    {d : range own → Bool |
      (∀ p : LegalJunctionTrial U SuccessorParent NextParent,
        p.ready sc nc mc tc (fun i => d (legalWindowKeyEmbedding pc lc sc nc mc tc i))) ∧
      (∀ (s : LegalSplitLeg) (a : Parent)
        (J : Finset (U.SplitTrialPort s Lower SuccessorParent)) (bits : ↥J → Bool) (N : ℕ),
        ∃ n ≥ N, ∀ x : ↥J, d ⟨own (.inr ⟨s,a,n,x.1⟩),mem_range_self _⟩ = bits x)}
      ∈ residual (range own → Bool) := by
  let own := LegalExtendedJunctionOccurrence.owner (U:=U) pc lc sc nc mc tc
  let e := legalWindowKeyEmbedding (U:=U) pc lc sc nc mc tc
  have hw := residual_preimage_of_openQuotientMap (boolCoordinateRestriction_open e)
    (residual_legalJunctionTrials (U:=U) sc nc mc tc)
  have hs := residual_legalSplitTrials pc lc sc own (fun s a n x => .inr ⟨s,a,n,x⟩)
    (fun _ _ _ _ => rfl)
  filter_upwards [hw,hs] with d hd hs
  exact ⟨hd,hs⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
noncomputable section

/-- Actual physical parent bank of a scheduled rank. At depth
one and at unaddressed sorts there is only the dummy parent. -/
def NodeChart.physicalParent {a : Ordinal.{u}} {r : Rank a} : NodeChart r → Type
  | .plain | .first _ => Unit
  | .later .. => ℕ

def NodeChart.physicalParentCode {a : Ordinal.{u}} {r : Rank a} :
    (N : NodeChart r) → N.physicalParent ↪ ℕ
  | .plain => ⟨fun _ => 0,fun x y _ => by cases x; cases y; rfl⟩
  | .first _ => ⟨fun _ => 0,fun x y _ => by cases x; cases y; rfl⟩
  | .later .. => Function.Embedding.refl _

def NodeChart.parentSlot {a : Ordinal.{u}} {r : Rank a} :
    (N : NodeChart r) → ℕ → N.physicalParent
  | .plain, _ | .first _, _ => ()
  | .later _ _ code oldCode, i => oldCode (Fin.init (code.symm i))

/-- Preserve full physical parent readback while letting a child
digit be any legal split/class/member type. This is an actual
bijection of all enumerated raw indices, not a separate roster
per parent with no bridge to the raw diagram. -/
def NodeChart.pairPosition {a : Ordinal.{u}} {r : Rank a} :
    (N : NodeChart r) → (C : PairChildSpec) → ℕ ≃ N.physicalParent × C.Digit
  | .plain, C =>
    { toFun := fun i => ((),C.numbering i)
      invFun := fun p => C.numbering.symm p.2
      left_inv := fun _ => Equiv.symm_apply_apply _ _
      right_inv := by rintro ⟨⟨⟩,i⟩; simp }
  | .first code, C =>
    { toFun := fun i => ((),C.numbering (code.symm i (Fin.last 0)))
      invFun := fun p => code (fun _ => C.numbering.symm p.2)
      left_inv := by
        intro i
        simp only [Equiv.symm_apply_apply]
        apply code.symm.injective
        rw [Equiv.symm_apply_apply]
        funext q
        exact congrArg (code.symm i) (Subsingleton.elim _ _)
      right_inv := by rintro ⟨⟨⟩,i⟩; simp }
  | .later _ _ code oldCode, C =>
    code.symm.trans ((Fin.snocEquiv (fun _ => ℕ)).symm.trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongr oldCode C.numbering)))

theorem NodeChart.pairPosition_parentSlot {a : Ordinal.{u}} {r : Rank a}
    (N : NodeChart r) (C : PairChildSpec) (i : ℕ) :
    (N.pairPosition C i).1 = N.parentSlot i := by cases N <;> rfl

theorem NodeChart.pairPosition_slot {a : Ordinal.{u}} {r : Rank a}
    (N : NodeChart r) (C : PairChildSpec) (i : ℕ) :
    (N.pairPosition C i).2 = C.numbering (N.slot i) := by cases N <;> rfl

theorem NodeChart.parentSlot_isParent {a : Ordinal.{u}} {r : Rank a} (N : NodeChart r)
    {p : ParentSpec r} (h : N.parent = some p) (i : ℕ) :
    N.physicalParentCode (N.parentSlot i) = p.parent i := by
  cases N with
  | plain => simp [NodeChart.parent] at h
  | first _ => simp [NodeChart.parent] at h
  | later d q code oldCode =>
    simp only [NodeChart.parent,Option.some.injEq] at h
    subst p
    rfl

/-- The exact raw rank coordinate chart used to instantiate the
finite local trial parent types. -/
def actualPairRankPosition {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) :
    ℕ ≃ (scheduleNode S r).physicalParent × (P.childAt k r s).Digit :=
  (scheduleNode S r).pairPosition (P.childAt k r s)

theorem actualPairRankPosition_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (p : ParentSpec r) (h : parentSpec ((printedDiagramSpec S).shape r) = some p) (i : ℕ) :
    (scheduleNode S r).physicalParentCode ((actualPairRankPosition S P k r s i).1) =
      p.parent i := by
  rw [(printedDiagramAddressData S).nodeParent] at h
  rw [actualPairRankPosition,NodeChart.pairPosition_parentSlot]
  exact (scheduleNode S r).parentSlot_isParent h i

theorem actualPairRankPosition_eachChild_under_actualParent {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (p : ParentSpec r) (h : parentSpec ((printedDiagramSpec S).shape r) = some p)
    (parent : (scheduleNode S r).physicalParent) (child : (P.childAt k r s).Digit) :
    ∃! i, p.parent i = (scheduleNode S r).physicalParentCode parent ∧
      (actualPairRankPosition S P k r s i).2 = child := by
  let F := actualPairRankPosition S P k r s
  refine ⟨F.symm (parent,child),?_,?_⟩
  · change p.parent (F.symm (parent,child)) = (scheduleNode S r).physicalParentCode parent ∧
      (F (F.symm (parent,child))).2 = child
    rw [←actualPairRankPosition_parent S P k r s p h]
    change (scheduleNode S r).physicalParentCode (F (F.symm (parent,child))).1 =
      (scheduleNode S r).physicalParentCode parent ∧ (F (F.symm (parent,child))).2 = child
    simp
  · intro i hi
    apply F.injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ((scheduleNode S r).physicalParentCode.injective ?_) hi.2
    exact (actualPairRankPosition_parent S P k r s p h i).trans hi.1

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
noncomputable section

def CommonMiddleWindow.middleSplitDigit {a : Ordinal.{u}} (U : CommonMiddleWindow)
    (k : Rank a) (s : Bool) :
    ((U.endpointPair s).childAt k k (!s)).Digit ≃ MiddleSharedSplit :=
  match s with
  | false => (Equiv.cast (by
      simp [endpointPair,PairWindowSpec.childAt,PairChildSpec.Digit,U.leftMiddlePrivate])).trans
      middleLeftSplitView.symm
  | true => (Equiv.cast (by
      simp [endpointPair,PairWindowSpec.childAt,PairChildSpec.Digit,U.rightMiddlePrivate])).trans
      middleRightSplitView.symm

def CommonMiddleWindow.endpointSplitDigit {a : Ordinal.{u}} (U : CommonMiddleWindow)
    (k : Rank a) (s : Bool) :
    ((U.endpointPair s).childAt k k s).Digit ≃ U.EndpointSplit s :=
  Equiv.cast (by simp [PairWindowSpec.childAt,PairChildSpec.Digit])

def CommonMiddleWindow.middleSuccessorDigit {a : Ordinal.{u}} (U : CommonMiddleWindow)
    (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) :
    ((U.endpointPair s).childAt k r (!s)).Digit ≃ U.FirstSuccessor := by
  cases s
  · exact (Equiv.cast (by simp [endpointPair,PairWindowSpec.childAt,PairChildSpec.Digit,h])).trans
      U.leftMemberView.symm
  · exact (Equiv.cast (by simp [endpointPair,PairWindowSpec.childAt,PairChildSpec.Digit,h])).trans
      U.rightMemberView.symm

def CommonMiddleWindow.endpointSuccessorDigit {a : Ordinal.{u}} (U : CommonMiddleWindow)
    (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) :
    ((U.endpointPair s).childAt k r s).Digit ≃ U.EndpointMember s := by
  exact Equiv.cast (by simp [PairWindowSpec.childAt,PairChildSpec.Digit,h])

/-- All four local roster views are actual scheduled raw indices.
Products below retain the physical parent, including the dummy
parent at a nonaddressed or depth-one position. -/
def CommonMiddleWindow.middleSplitPosition {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) :
    ℕ ≃ (scheduleNode S k).physicalParent × MiddleSharedSplit :=
  (actualPairRankPosition S (U.endpointPair s) k k (!s)).trans
    (Equiv.prodCongr (Equiv.refl _) (U.middleSplitDigit k s))

def CommonMiddleWindow.endpointSplitPosition {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) :
    ℕ ≃ (scheduleNode S k).physicalParent × U.EndpointSplit s :=
  (actualPairRankPosition S (U.endpointPair s) k k s).trans
    (Equiv.prodCongr (Equiv.refl _) (U.endpointSplitDigit k s))

def CommonMiddleWindow.middleSuccessorPosition {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) :
    ℕ ≃ (scheduleNode S r).physicalParent × U.FirstSuccessor :=
  (actualPairRankPosition S (U.endpointPair s) k r (!s)).trans
    (Equiv.prodCongr (Equiv.refl _) (U.middleSuccessorDigit k r h s))

def CommonMiddleWindow.endpointSuccessorPosition {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) :
    ℕ ≃ (scheduleNode S r).physicalParent × U.EndpointMember s :=
  (actualPairRankPosition S (U.endpointPair s) k r s).trans
    (Equiv.prodCongr (Equiv.refl _) (U.endpointSuccessorDigit k r h s))

theorem CommonMiddleWindow.splitAndSuccessor_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1)
    (s : Bool) (i : ℕ) :
    (U.middleSplitPosition S k s i).1 = (scheduleNode S k).parentSlot i ∧
    (U.endpointSplitPosition S k s i).1 = (scheduleNode S k).parentSlot i ∧
    (U.middleSuccessorPosition S k r h s i).1 = (scheduleNode S r).parentSlot i ∧
    (U.endpointSuccessorPosition S k r h s i).1 = (scheduleNode S r).parentSlot i := by
  exact ⟨NodeChart.pairPosition_parentSlot ..,NodeChart.pairPosition_parentSlot ..,
    NodeChart.pairPosition_parentSlot ..,NodeChart.pairPosition_parentSlot ..⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
noncomputable section

def middleGlobalSplit (a : ℕ) : MiddleSharedSplit → MiddleSharedSplit
  | .inl c => .inl (Nat.pair a c)
  | .inr (.inl c) => .inr (.inl (Nat.pair a c))
  | .inr (.inr c) => .inr (.inr (Nat.pair a c))

def endpointGlobalSplit (a : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.map (Nat.pair a) (Nat.pair a)

theorem CommonMiddleWindow.endpointTrial_global (U : CommonMiddleWindow) (s : Bool)
    (a n : ℕ) :
    endpointGlobalSplit a (U.endpointSplitTrial s n).1 =
      (U.endpointSplitTrial s (Nat.pair a n)).1 := by
  by_cases h : (U.endpointPair s).privatePart s = true
  · simp [endpointGlobalSplit,U.endpointSplitTrial_private s _ h]
  · have hf : (U.endpointPair s).privatePart s = false := Bool.eq_false_iff.mpr h
    simp [endpointGlobalSplit,U.endpointSplitTrial_common s _ hf]

/-- Compiled k-to-k+1 incidence in the raw enumerations of either
adjacent chart. Both read the same physical legal middle rows
and columns, rather than independently chosen middle products. -/
def CommonMiddleWindow.actualMiddleFirstOwner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (h : r.1 = k.1+1) (s : Bool) (i j : ℕ) : PrintedThreeTowerBit :=
  let b := U.middleSuccessorPosition S k r h s i
  let c := U.middleSplitPosition S k s j
  let bp := (scheduleNode S r).physicalParentCode b.1
  let cp := (scheduleNode S k).physicalParentCode c.1
  .lowerMiddle (U.bitRow bp b.2) (middlePhysicalColumn (middleGlobalSplit cp c.2))

def CommonMiddleWindow.actualEndpointFirstOwner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (h : r.1 = k.1+1) (s : Bool) (i j : ℕ) : PrintedThreeTowerBit :=
  let b := U.endpointSuccessorPosition S k r h s i
  let c := U.endpointSplitPosition S k s j
  let bp := (scheduleNode S r).physicalParentCode b.1
  let cp := (scheduleNode S k).physicalParentCode c.1
  .lowerEndpoint s (U.endpointBitRow s bp b.2) (endpointGlobalSplit cp c.2.1)

theorem CommonMiddleWindow.actualMiddleFirstOwner_splitTrial {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1 = k.1+1) (s : Bool)
    (p : (scheduleNode S k).physicalParent) (n rawUpper : ℕ) :
    U.actualMiddleFirstOwner S k r h s rawUpper
      ((U.middleSplitPosition S k s).symm (p,.inr (.inr n))) =
      U.splitTrialUpper (scheduleNode S r).physicalParentCode (.inl ())
        ((scheduleNode S k).physicalParentCode p) n
        (U.middleSuccessorPosition S k r h s rawUpper) := by
  simp only [actualMiddleFirstOwner,Equiv.apply_symm_apply,middleGlobalSplit]
  rfl

theorem CommonMiddleWindow.actualEndpointFirstOwner_splitTrial {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1 = k.1+1) (s : Bool)
    (p : (scheduleNode S k).physicalParent) (n rawUpper : ℕ) :
    U.actualEndpointFirstOwner S k r h s rawUpper
      ((U.endpointSplitPosition S k s).symm (p,U.endpointSplitTrial s n)) =
      U.splitTrialUpper (scheduleNode S r).physicalParentCode (.inr s)
        ((scheduleNode S k).physicalParentCode p) n
        (U.endpointSuccessorPosition S k r h s rawUpper) := by
  simp only [actualEndpointFirstOwner,Equiv.apply_symm_apply,endpointTrial_global]
  rfl

theorem CommonMiddleWindow.actualMiddleFirstOwner_crossView {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1 = k.1+1)
    (p : (scheduleNode S r).physicalParent × U.FirstSuccessor)
    (q : (scheduleNode S k).physicalParent × MiddleSharedSplit) :
    U.actualMiddleFirstOwner S k r h false
      ((U.middleSuccessorPosition S k r h false).symm p) ((U.middleSplitPosition S k false).symm q) =
    U.actualMiddleFirstOwner S k r h true
      ((U.middleSuccessorPosition S k r h true).symm p) ((U.middleSplitPosition S k true).symm q) := by
  simp only [actualMiddleFirstOwner,Equiv.apply_symm_apply]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem CommonMiddleWindow.switchDigit_belowSplit {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (k r : Rank a) (h : r.1 < k.1) :
    U.switchRawDigit k r = Equiv.refl ℕ := by
  have h₀ : r.1 ≠ k.1 := h.ne
  have h₁ : r.1 ≠ k.1 + 1 := (h.trans (lt_add_one _)).ne
  have hL : U.leftPair.childAt k r true = PairChildSpec.plain := by
    simp [PairWindowSpec.childAt,h₀,h₁,U.no_extra_on_middle_left]
  have hR : U.rightPair.childAt k r false = PairChildSpec.plain := by
    simp [PairWindowSpec.childAt,h₀,h₁,U.no_extra_on_middle_right]
  have aux (A B : PairChildSpec) (ha : A = .plain) (hb : B = .plain)
      (he : A.Digit = B.Digit) :
      A.numbering.trans ((Equiv.cast he).trans B.numbering.symm) = Equiv.refl ℕ := by
    subst A B
    have eh : he = rfl := Subsingleton.elim _ _
    rw [eh]
    simp
  unfold switchRawDigit switchDigit
  rw [dite_eq_right h₀,dite_eq_right h₁]
  exact aux _ _ hL hR _

/-- The physical middle reindexing does not merely preserve
prefix semantic value: it fixes every actual raw slot in
the shared prefix, including all earlier address ladders. -/
theorem CommonMiddleWindow.switchWholeTower_perm_belowSplit
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 < k.1) :
    (U.switchWholeTower S k).perm r = Equiv.refl ℕ := by
  change freeWarpIndex (S:=S) (U.switchChild (L:=L) k) (U.switchRawDigit k) r = _
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o]
    ext i
    unfold freeLadderWarpIndex
    simp only [Equiv.trans_apply,Equiv.refl_apply]
    apply (S.words o.limit o.index).symm.injective
    simp only [Equiv.symm_apply_apply]
    funext j
    change wordWarp (fun m w => U.switchChild (L:=L) k o.limit m w)
      (o.index+1) ((S.words o.limit o.index).symm i) j = ((S.words o.limit o.index).symm i) j
    have ht : ∀ m (w : Word m),
        U.switchChild (L:=L) k o.limit m w = U.switchRawDigit k (scheduleLadder L o.limit o.isLimit m).1 := by
      intro m w
      simp [switchChild,o.isLimit]
    simp only [ht,wordWarp_levelwise]
    have hr : (scheduleLadder L o.limit o.isLimit j.1).1.1 ≤ r.1 := by
      rw [←o.atRank]
      exact (L.increasing o.limit.1 o.isLimit).monotone (Nat.le_of_lt_succ j.2)
    rw [U.switchDigit_belowSplit k _ (hr.trans_lt h)]
    rfl
  · rw [freeWarpIndex,dite_eq_right he,U.switchDigit_belowSplit k r h]

theorem CommonMiddleWindow.switchWholeTower_parent_fixed
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (p : ParentSpec r) (hp : parentSpec ((printedDiagramSpec S).shape r) = some p)
    (h : p.rank.1.1 < k.1) (i : ℕ) :
    p.parent ((U.switchWholeTower S k).perm r i) = p.parent i := by
  change p.parent (freeWarpIndex (S:=S) (U.switchChild (L:=L) k) (U.switchRawDigit k) r i) = _
  rw [freeWarpIndex_parent _ _ r p hp]
  change (U.switchWholeTower S k).perm p.rank.1 (p.parent i) = _
  rw [U.switchWholeTower_perm_belowSplit S k p.rank.1 h]
  rfl

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The numeric root label of each legal child kind. For a
forced singleton this is the CLASS index, not a fictitious
free member coordinate. -/
def PairChildSpec.rootLabel : (C : PairChildSpec) → C.Digit → ℕ
  | .plain, k => k
  | .split _, q => Sum.elim id id q.1
  | .classes .., q => q.2.1
  | .extra, q => q.1

def PairChildSpec.moveRoot : (C : PairChildSpec) → (ℕ ≃ ℕ) → Equiv.Perm C.Digit
  | .plain, f => f
  | .split _, f =>
    { toFun := fun q => ⟨Sum.map f f q.1,by rcases q with ⟨q,h⟩; cases q <;> exact h⟩
      invFun := fun q => ⟨Sum.map f.symm f.symm q.1,by rcases q with ⟨q,h⟩; cases q <;> exact h⟩
      left_inv := by rintro ⟨q,h⟩; apply Subtype.ext; cases q <;> simp
      right_inv := by rintro ⟨q,h⟩; apply Subtype.ext; cases q <;> simp }
  | .classes .., f => Equiv.sigmaCongrRight (fun _ => Equiv.prodCongr f (Equiv.refl _))
  | .extra, f => Equiv.prodCongr f (Equiv.refl _)

theorem PairChildSpec.moveRoot_label (C : PairChildSpec) (f : ℕ ≃ ℕ) (q : C.Digit) :
    C.rootLabel (C.moveRoot f q) = f (C.rootLabel q) := by
  cases C with
  | plain => rfl
  | split _ => obtain ⟨q,h⟩ := q; cases q <;> rfl
  | classes => rfl
  | extra => rfl

theorem PairChildSpec.moveRoot_split (b : Bool) (f : ℕ ≃ ℕ) (q : SplitChildDigit b) :
    ((PairChildSpec.split b).moveRoot f q).1 = Sum.map f f q.1 := rfl

theorem PairChildSpec.moveRoot_class {o : SplitClassKind → Prop} (h : o .twoSided)
    (sing : Bool → Bool) (s : Bool) (f : ℕ ≃ ℕ) (q : FirstSuccessorChildDigit o sing s) :
    firstSuccessorClassOwner ((PairChildSpec.classes o h sing s).moveRoot f q) =
      (q.1.1,f q.2.1) := rfl

theorem PairChildSpec.moveRoot_extra (f : ℕ ≃ ℕ) (q : ℕ × ℕ) :
    (PairChildSpec.extra.moveRoot f q) = (f q.1,q.2) := rfl

def PairChildSpec.moveRawRoot (C : PairChildSpec) (f : ℕ ≃ ℕ) : ℕ ≃ ℕ :=
  C.numbering.trans ((C.moveRoot f).trans C.numbering.symm)

theorem PairChildSpec.rawRoot_label (C : PairChildSpec) (f : ℕ ≃ ℕ) (i : ℕ) :
    C.rootLabel (C.numbering (C.moveRawRoot f i)) = f (C.rootLabel (C.numbering i)) := by
  simp [moveRawRoot,C.moveRoot_label]

def PairWindowSpec.rootTreeMove {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (k : Rank a) (s : Bool) (f : ℕ ≃ ℕ) (r : Rank a) :
    ∀ n, Word n → ℕ ≃ ℕ
  | 0, _ => if h : IsSuccLimit r.1 then
      (P.childAt k (scheduleLadder L r h 0).1 s).moveRawRoot f
    else Equiv.refl _
  | _+1, _ => Equiv.refl _

def PairWindowSpec.rootReindex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool)
    (f : ℕ ≃ ℕ) : RawReindexing (printedDiagramSpec S) :=
  freePrintedReindexing (S:=S) (P.rootTreeMove (L:=L) k s f) (fun r => (P.childAt k r s).moveRawRoot f)

def PairWindowSpec.rawRootLabel {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ) : ℕ :=
  if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    let C := P.childAt k (scheduleLadder L o.limit o.isLimit 0).1 s
    C.rootLabel (C.numbering ((S.words o.limit o.index).symm i 0))
  else
    let C := P.childAt k r s
    C.rootLabel (C.numbering i)

theorem PairWindowSpec.typedRootReindex_label {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool)
    (f : ℕ ≃ ℕ) (i : ℕ) :
    P.rawRootLabel S k r s ((P.rootReindex S k s f).perm r i) =
      f (P.rawRootLabel S k r s i) := by
  change P.rawRootLabel S k r s
    (freeWarpIndex (S:=S) (P.rootTreeMove k s f) (fun x => (P.childAt k x s).moveRawRoot f) r i) = _
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    rw [freeWarpIndex,dite_eq_left h]
    simp only [rawRootLabel,dite_eq_left h,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
    let C := P.childAt k (scheduleLadder L o.limit o.isLimit 0).1 s
    have he : P.rootTreeMove (L:=L) k s f o.limit = rootChildWarp (C.moveRawRoot f) := by
      funext n x
      cases n <;> simp [rootTreeMove,rootChildWarp,C,o.isLimit]
    change C.rootLabel (C.numbering (wordWarp (P.rootTreeMove k s f o.limit)
      (o.index+1) ((S.words o.limit o.index).symm i) 0)) = _
    rw [he,first_wordWarp]
    exact C.rawRoot_label f _
  · rw [freeWarpIndex,dite_eq_right h]
    simp only [rawRootLabel,dite_eq_right h]
    exact (P.childAt k r s).rawRoot_label f i

/-- A single numeric displacement works on the actual raw
slots in BOTH sides of the legal pair chart, regardless of
whether a constrained rank is addressed. -/
theorem PairWindowSpec.finiteTypedRootDisplacement {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (B : Set (Bool × Rank a × ℕ)) (hB : B.Finite) :
    ∃ f : ℕ ≃ ℕ, ∀ s r i j, (s,r,i) ∈ B → (s,r,j) ∈ B →
      (P.rootReindex S k s f).perm r i ≠ j := by
  let d : Bool × Rank a × ℕ → ℕ := fun x => P.rawRootLabel S k x.2.1 x.1 x.2.2
  obtain ⟨m,hm⟩ := (hB.image d).bddAbove
  let f := blockSwap (m+1)
  refine ⟨f,?_⟩
  intro s r i j hi hj e
  have hi' : P.rawRootLabel S k r s i ≤ m := hm ⟨(s,r,i),hi,rfl⟩
  have hj' : P.rawRootLabel S k r s j ≤ m := hm ⟨(s,r,j),hj,rfl⟩
  have hv : m+1 ≤ f (P.rawRootLabel S k r s i) := blockSwap_ge (Nat.lt_succ_of_le hi')
  have hw : P.rawRootLabel S k r s j = f (P.rawRootLabel S k r s i) := by
    rw [←P.typedRootReindex_label S k r s f i,e]
  exact (Nat.not_succ_le_self _) ((hw ▸ hv).trans hj')

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.childAt_belowSplit {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (h : r.1 < k.1) :
    P.childAt k r s = .plain := by
  have h₀ : r.1 ≠ k.1 := h.ne
  have h₁ : r.1 ≠ k.1+1 := (h.trans (lt_add_one _)).ne
  have hk2 : k.1 < k.1+2 := (lt_add_one k.1).trans (by
    rw [show k.1+2 = k.1+1+1 by rw [add_assoc,one_add_one_eq_two]]
    exact lt_add_one _)
  have h₂ : r.1 ≠ k.1+2 := (h.trans hk2).ne
  simp [PairWindowSpec.childAt,h₀,h₁,h₂]

/-- Before the split both views have the same actual action, on
addressed as well as unaddressed raw slots. -/
theorem PairWindowSpec.rootReindex_commonPrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool)
    (f : ℕ ≃ ℕ) (h : r.1 < k.1) :
    (P.rootReindex S k s f).perm r =
      (printedRootReindexing S (PairChildSpec.plain.moveRawRoot f)).perm r := by
  change freeWarpIndex (S:=S) (P.rootTreeMove k s f) (fun t => (P.childAt k t s).moveRawRoot f) r =
    freeWarpIndex (S:=S) (fun _ => rootChildWarp (PairChildSpec.plain.moveRawRoot f))
      (fun _ => PairChildSpec.plain.moveRawRoot f) r
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o,freeWarpIndex_occurrence _ _ o]
    have hr : (scheduleLadder L o.limit o.isLimit 0).1.1 < k.1 := by
      apply lt_of_le_of_lt _ h
      rw [←o.atRank]
      exact (L.increasing o.limit.1 o.isLimit).monotone (Nat.zero_le _)
    have hg : P.rootTreeMove (L:=L) k s f o.limit =
        rootChildWarp (PairChildSpec.plain.moveRawRoot f) := by
      funext n w
      cases n <;>
        simp [PairWindowSpec.rootTreeMove,o.isLimit,rootChildWarp,P.childAt_belowSplit k _ s hr]
    unfold freeLadderWarpIndex
    rw [hg]
  · rw [freeWarpIndex,dite_eq_right he,freeWarpIndex,dite_eq_right he,P.childAt_belowSplit k r s h]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem later_last_digit_rootChildWarp (f : ℕ ≃ ℕ) (n : ℕ) (p : Word (n+2)) :
    wordWarp (rootChildWarp f) (n+2) p (Fin.last (n+1)) = p (Fin.last (n+1)) := by
  conv_lhs => rw [←Fin.snoc_init_self p,wordWarp_snoc]
  simp [rootChildWarp]

/-- At an addressed noninitial level, moving the root changes
the physical parent but leaves the local child detail alone.
At a plain or initial level it moves only the specified index of
the legal split/class digit, leaving its kind and member detail. -/
theorem PairWindowSpec.rootReindex_localChild {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool)
    (f : ℕ ≃ ℕ) (i : ℕ) :
    let C := P.childAt k r s
    let p := (actualPairRankPosition S P k r s i).2
    (actualPairRankPosition S P k r s ((P.rootReindex S k s f).perm r i)).2 =
      if (scheduleNode S r).parent.isSome then p else C.moveRoot f p := by
  simp only [actualPairRankPosition,NodeChart.pairPosition_slot]
  change (P.childAt k r s).numbering ((scheduleNode S r).slot
    (freeWarpIndex (S:=S) (P.rootTreeMove k s f) (fun t => (P.childAt k t s).moveRawRoot f) r i)) = _
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o,scheduleNode_occurrence S o]
    let C := P.childAt k (scheduleLadder L o.limit o.isLimit 0).1 s
    have hg : P.rootTreeMove (L:=L) k s f o.limit = rootChildWarp (C.moveRawRoot f) := by
      funext n w
      cases n <;> simp [rootTreeMove,o.isLimit,C,rootChildWarp]
    unfold freeLadderWarpIndex
    rw [hg]
    obtain ⟨v,hv,n,hn⟩ := o
    have hv' : IsSuccLimit v.1 := hv
    cases n with
    | zero =>
      simp only [occurrenceChart,NodeChart.slot,NodeChart.parent,Option.isSome_none,
        Equiv.trans_apply,Equiv.symm_apply_apply]
      have hvk : (scheduleLadder L v hv' 0).1 = r := Subtype.ext hn
      have hz : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hz,first_wordWarp]
      change (P.childAt k r s).numbering
        ((P.childAt k (scheduleLadder L v hv' 0).1 s).moveRawRoot f ((S.words v 0).symm i 0)) = _
      rw [hvk]
      simp [PairChildSpec.moveRawRoot]
    | succ n =>
      simp only [occurrenceChart,NodeChart.slot,NodeChart.parent,Option.isSome_some,ite_true,
        Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [later_last_digit_rootChildWarp]
  · rw [freeWarpIndex,dite_eq_right he]
    have hN : scheduleNode S r = .plain := dite_eq_right he
    simp [hN,NodeChart.slot,NodeChart.parent,PairChildSpec.moveRawRoot]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.rootReindex_physicalParent_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (f : ℕ ≃ ℕ) (s t : Bool)
    (hBelow : ∀ p : ParentSpec r, (scheduleNode S r).parent = some p → p.rank.1.1 < k.1)
    (i j : ℕ) :
    (actualPairRankPosition S P k r s ((P.rootReindex S k s f).perm r i)).1 =
      (actualPairRankPosition S P k r t ((P.rootReindex S k t f).perm r j)).1 ↔
    (actualPairRankPosition S P k r s i).1 = (actualPairRankPosition S P k r t j).1 := by
  let N := scheduleNode S r
  simp only [actualPairRankPosition,NodeChart.pairPosition_parentSlot]
  change N.parentSlot ((P.rootReindex S k s f).perm r i) =
    N.parentSlot ((P.rootReindex S k t f).perm r j) ↔ N.parentSlot i = N.parentSlot j
  cases hN : N with
  | plain => simp [NodeChart.parentSlot]
  | first _ => simp [NodeChart.parentSlot]
  | later n p code old =>
    let q : ParentSpec r := ⟨p,fun i => old (Fin.init (code.symm i))⟩
    have hq : (scheduleNode S r).parent = some q := by change N.parent = _; rw [hN]; rfl
    have hshape : parentSpec ((printedDiagramSpec S).shape r) = some q := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hq
    have h₀ := hBelow q hq
    change q.parent ((P.rootReindex S k s f).perm r i) =
      q.parent ((P.rootReindex S k t f).perm r j) ↔ q.parent i = q.parent j
    have hT (s : Bool) (i : ℕ) :
        q.parent ((P.rootReindex S k s f).perm r i) =
          (printedRootReindexing S (PairChildSpec.plain.moveRawRoot f)).perm p.1 (q.parent i) := by
      change q.parent (freeWarpIndex (S:=S) (P.rootTreeMove k s f)
        (fun x => (P.childAt k x s).moveRawRoot f) r i) = _
      rw [freeWarpIndex_parent _ _ r q hshape]
      change (P.rootReindex S k s f).perm p.1 (q.parent i) = _
      rw [P.rootReindex_commonPrefix S k p.1 s f h₀]
    rw [hT s i,hT t j,Equiv.apply_eq_iff_eq]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem map_bool_choice {X Y : Type*} (k : X → Y) (b : Bool) (x y : X) :
    k (if b then x else y) = if b then k x else k y := by cases b <;> rfl

theorem PairChildSpec.moveRoot_cast {C D : PairChildSpec} (h : C = D) (f : ℕ ≃ ℕ)
    (x : C.Digit) :
    Equiv.cast (congrArg PairChildSpec.Digit h) (C.moveRoot f x) =
      D.moveRoot f (Equiv.cast (congrArg PairChildSpec.Digit h) x) := by
  subst D
  rfl

def PairWindowSpec.splitDigitRaw {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (s : Bool) (i : ℕ) : SplitChildDigit (P.privatePart s) :=
  (Equiv.cast (congrArg PairChildSpec.Digit
    (show P.childAt k k s = .split (P.privatePart s) by simp [PairWindowSpec.childAt])))
    (actualPairRankPosition S P k k s i).2

theorem PairWindowSpec.rootReindex_splitDigit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) (f : ℕ ≃ ℕ) (i : ℕ) :
    P.splitDigitRaw S k s ((P.rootReindex S k s f).perm k i) =
      if (scheduleNode S k).parent.isSome then P.splitDigitRaw S k s i
      else (PairChildSpec.split (P.privatePart s)).moveRoot f (P.splitDigitRaw S k s i) := by
  have hC : P.childAt k k s = .split (P.privatePart s) := by simp [PairWindowSpec.childAt]
  unfold splitDigitRaw
  rw [P.rootReindex_localChild]
  rw [map_bool_choice (Equiv.cast (congrArg PairChildSpec.Digit hC)),PairChildSpec.moveRoot_cast hC f]
  rfl

theorem splitShared_moveRoot_iff {b c : Bool} (f : ℕ ≃ ℕ)
    (u : SplitChildDigit b) (v : SplitChildDigit c) :
    splitChildOwner false ((PairChildSpec.split b).moveRoot f u) =
      splitChildOwner true ((PairChildSpec.split c).moveRoot f v) ↔
      splitChildOwner false u = splitChildOwner true v := by
  rcases u with ⟨x,hx⟩
  rcases v with ⟨y,hy⟩
  cases x <;> cases y <;> simp [splitChildOwner,PairChildSpec.moveRoot_split,f.injective.eq_iff]

/-- Both actual raw split slots remain common exactly when they
were common, with the physical addressed parent held jointly. -/
theorem PairWindowSpec.rootReindex_splitCommon_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (f : ℕ ≃ ℕ) (i j : ℕ) :
    let x := (P.rootReindex S k false f).perm k i
    let y := (P.rootReindex S k true f).perm k j
    ((actualPairRankPosition S P k k false x).1 = (actualPairRankPosition S P k k true y).1 ∧
      splitChildOwner false (P.splitDigitRaw S k false x) =
        splitChildOwner true (P.splitDigitRaw S k true y)) ↔
    ((actualPairRankPosition S P k k false i).1 = (actualPairRankPosition S P k k true j).1 ∧
      splitChildOwner false (P.splitDigitRaw S k false i) =
        splitChildOwner true (P.splitDigitRaw S k true j)) := by
  dsimp only
  rw [P.rootReindex_physicalParent_iff S k k f false true (fun p _ => p.rank.2) i j]
  rw [P.rootReindex_splitDigit S k false f i,P.rootReindex_splitDigit S k true f j]
  have hChoice (b : Bool) (u : SplitChildDigit (P.privatePart false))
      (v : SplitChildDigit (P.privatePart true)) :
      splitChildOwner false (if b then u else (PairChildSpec.split _).moveRoot f u) =
        splitChildOwner true (if b then v else (PairChildSpec.split _).moveRoot f v) ↔
      splitChildOwner false u = splitChildOwner true v := by
    cases b
    · exact splitShared_moveRoot_iff f u v
    · rfl
  exact and_congr Iff.rfl (hChoice _ _ _)

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The displaced and old supports have disjoint root LABELS,
even across ranks and sides. This is what can separate class
and path owners, rather than merely distinguishing raw row indices. -/
theorem PairWindowSpec.finiteTypedRootLabelsDisjoint {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (B : Set (Bool × Rank a × ℕ)) (hB : B.Finite) :
    ∃ f : ℕ ≃ ℕ, ∀ s t r v i j, (s,r,i) ∈ B → (t,v,j) ∈ B →
      P.rawRootLabel S k r s ((P.rootReindex S k s f).perm r i) ≠ P.rawRootLabel S k v t j := by
  let d : Bool × Rank a × ℕ → ℕ := fun x => P.rawRootLabel S k x.2.1 x.1 x.2.2
  obtain ⟨m,hm⟩ := (hB.image d).bddAbove
  let f := blockSwap (m+1)
  refine ⟨f,?_⟩
  intro s t r v i j hi hj e
  have hi' : P.rawRootLabel S k r s i ≤ m := hm ⟨(s,r,i),hi,rfl⟩
  have hj' : P.rawRootLabel S k v t j ≤ m := hm ⟨(t,v,j),hj,rfl⟩
  have hv : m+1 ≤ f (P.rawRootLabel S k r s i) := blockSwap_ge (Nat.lt_succ_of_le hi')
  rw [P.typedRootReindex_label S k r s f i] at e
  exact (Nat.not_succ_le_self _) ((e ▸ hv).trans hj')

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.childAt_firstSuccessor {a : Ordinal.{u}} (P : PairWindowSpec)
    (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) :
    P.childAt k r s = .classes P.occurs P.twoSided (fun e => !(P.privatePart e)) s := by
  simp [PairWindowSpec.childAt,h]

def PairWindowSpec.classDigitRaw {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) (i : ℕ) :
    FirstSuccessorChildDigit P.occurs (fun e => !(P.privatePart e)) s :=
  (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h s)))
    (actualPairRankPosition S P k r s i).2

theorem PairWindowSpec.rootReindex_classDigit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1)
    (s : Bool) (f : ℕ ≃ ℕ) (i : ℕ) :
    P.classDigitRaw S k r h s ((P.rootReindex S k s f).perm r i) =
      if (scheduleNode S r).parent.isSome then P.classDigitRaw S k r h s i
      else (PairChildSpec.classes P.occurs P.twoSided (fun e => !(P.privatePart e)) s).moveRoot f
        (P.classDigitRaw S k r h s i) := by
  unfold classDigitRaw
  rw [P.rootReindex_localChild]
  rw [map_bool_choice (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h s))),
    PairChildSpec.moveRoot_cast (P.childAt_firstSuccessor k r h s) f]
  rfl

/-- Actual class affiliation is preserved and reflected by the
two coupled raw reindexings, including parent and side/type.
On a singleton side this also tracks its unique forced member. -/
theorem PairWindowSpec.rootReindex_firstClass_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1)
    (s t : Bool) (f : ℕ ≃ ℕ) (i j : ℕ)
    (hBelow : ∀ p : ParentSpec r, (scheduleNode S r).parent = some p → p.rank.1.1 < k.1) :
    let x := (P.rootReindex S k s f).perm r i
    let y := (P.rootReindex S k t f).perm r j
    ((actualPairRankPosition S P k r s x).1 = (actualPairRankPosition S P k r t y).1 ∧
      firstSuccessorClassOwner (P.classDigitRaw S k r h s x) =
        firstSuccessorClassOwner (P.classDigitRaw S k r h t y)) ↔
    ((actualPairRankPosition S P k r s i).1 = (actualPairRankPosition S P k r t j).1 ∧
      firstSuccessorClassOwner (P.classDigitRaw S k r h s i) =
        firstSuccessorClassOwner (P.classDigitRaw S k r h t j)) := by
  dsimp only
  rw [P.rootReindex_physicalParent_iff S k r f s t hBelow i j]
  rw [P.rootReindex_classDigit S k r h s f i,P.rootReindex_classDigit S k r h t f j]
  have hChoice (b : Bool)
      (u : FirstSuccessorChildDigit P.occurs (fun e => !(P.privatePart e)) s)
      (v : FirstSuccessorChildDigit P.occurs (fun e => !(P.privatePart e)) t) :
      firstSuccessorClassOwner (if b then u else
        (PairChildSpec.classes P.occurs P.twoSided (fun e => !(P.privatePart e)) s).moveRoot f u) =
      firstSuccessorClassOwner (if b then v else
        (PairChildSpec.classes P.occurs P.twoSided (fun e => !(P.privatePart e)) t).moveRoot f v) ↔
      firstSuccessorClassOwner u = firstSuccessorClassOwner v := by
    cases b
    · change (u.1.1,f u.2.1) = (v.1.1,f v.2.1) ↔ _
      simp [firstSuccessorClassOwner,f.injective.eq_iff]
    · rfl
  exact and_congr Iff.rfl (hChoice _ _ _)

theorem PairWindowSpec.childAt_extra {a : Ordinal.{u}} (P : PairWindowSpec)
    (k r : Rank a) (h : r.1 = k.1+2) (s : Bool) (he : P.extra s = true) :
    P.childAt k r s = .extra := by simp [PairWindowSpec.childAt,h,he]

def PairWindowSpec.extraDigitRaw {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+2)
    (s : Bool) (he : P.extra s = true) (i : ℕ) : ℕ × ℕ :=
  (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h s he)))
    (actualPairRankPosition S P k r s i).2

theorem PairWindowSpec.rootReindex_extraDigit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+2)
    (s : Bool) (he : P.extra s = true) (f : ℕ ≃ ℕ) (i : ℕ) :
    P.extraDigitRaw S k r h s he ((P.rootReindex S k s f).perm r i) =
      if (scheduleNode S r).parent.isSome then P.extraDigitRaw S k r h s he i
      else (PairChildSpec.extra).moveRoot f (P.extraDigitRaw S k r h s he i) := by
  unfold extraDigitRaw
  rw [P.rootReindex_localChild]
  rw [map_bool_choice (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h s he))),
    PairChildSpec.moveRoot_cast (P.childAt_extra k r h s he) f]
  rfl

theorem PairWindowSpec.rootReindex_extraClass_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+2)
    (s : Bool) (he : P.extra s = true) (f : ℕ ≃ ℕ) (i j : ℕ)
    (hBelow : ∀ p : ParentSpec r, (scheduleNode S r).parent = some p → p.rank.1.1 < k.1) :
    let x := (P.rootReindex S k s f).perm r i
    let y := (P.rootReindex S k s f).perm r j
    ((actualPairRankPosition S P k r s x).1 = (actualPairRankPosition S P k r s y).1 ∧
      (P.extraDigitRaw S k r h s he x).1 = (P.extraDigitRaw S k r h s he y).1) ↔
    ((actualPairRankPosition S P k r s i).1 = (actualPairRankPosition S P k r s j).1 ∧
      (P.extraDigitRaw S k r h s he i).1 = (P.extraDigitRaw S k r h s he j).1) := by
  dsimp only
  rw [P.rootReindex_physicalParent_iff S k r f s s hBelow i j]
  rw [P.rootReindex_extraDigit S k r h s he f i,P.rootReindex_extraDigit S k r h s he f j]
  have hChoice (b : Bool) (u v : ℕ × ℕ) :
      (if b then u else PairChildSpec.extra.moveRoot f u).1 =
        (if b then v else PairChildSpec.extra.moveRoot f v).1 ↔ u.1 = v.1 := by
    cases b
    · exact f.injective.eq_iff
    · rfl
  exact and_congr Iff.rfl (hChoice _ _ _)

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedParent_hasBothOccurrences {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (p : ParentSpec r)
    (h : (scheduleNode S r).parent = some p) :
    Nonempty (Occurrence L p.rank.1) ∧ Nonempty (Occurrence L r) := by
  by_cases ho : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := ho
    rw [scheduleNode_occurrence S o] at h
    obtain ⟨s,hs,n,hn⟩ := o
    cases n with
    | zero => simp [occurrenceChart,NodeChart.parent] at h
    | succ n =>
      simp only [occurrenceChart,NodeChart.parent,Option.some.injEq] at h
      subst p
      exact ⟨⟨⟨s,hs,n,rfl⟩⟩,⟨⟨s,hs,n+1,hn⟩⟩⟩
  · have he : scheduleNode S r = .plain := dite_eq_right ho
    simp [he,NodeChart.parent] at h

/-- The literal two-rank separation used to place the parent
below the split, not an independent lower-cut assumption. -/
theorem printedParent_below_window {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a)
    (gap : ∀ r s : Rank a, Nonempty (Occurrence L r) → Nonempty (Occurrence L s) →
      r.1 < s.1 → r.1 + 2 < s.1)
    (k r : Rank a) (hr : r.1 ≤ k.1+2) (p : ParentSpec r)
    (h : (scheduleNode S r).parent = some p) : p.rank.1.1 < k.1 := by
  obtain ⟨hu,hv⟩ := printedParent_hasBothOccurrences S r p h
  have hp := gap p.rank.1 r hu hv p.rank.2
  by_contra hn
  have hc : k.1 + 2 ≤ p.rank.1.1 + 2 := add_le_add_left (le_of_not_gt hn) _
  exact (not_lt_of_ge (hr.trans hc)) hp

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

inductive PrintedVertexOwner
  | prefix (i : ℕ)
  | sharedSplit (parent i : ℕ)
  | side (s : Bool) (i : ℕ)
  deriving DecidableEq

def PairWindowSpec.vertexOwner {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ) : PrintedVertexOwner :=
  if r.1 < k.1 then .prefix i
  else if r = k then
    match (P.splitDigitRaw S k s i).1 with
    | .inl j => .sharedSplit ((scheduleNode S k).physicalParentCode
        (actualPairRankPosition S P k k s i).1) j
    | .inr _ => .side s i
  else .side s i

theorem PairWindowSpec.sameSide_splitPositionExt {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) {i j : ℕ}
    (hp : (actualPairRankPosition S P k k s i).1 = (actualPairRankPosition S P k k s j).1)
    (hd : (P.splitDigitRaw S k s i).1 = (P.splitDigitRaw S k s j).1) : i = j := by
  apply (actualPairRankPosition S P k k s).injective
  apply Prod.ext hp
  apply (Equiv.cast (congrArg PairChildSpec.Digit
    (show P.childAt k k s = .split (P.privatePart s) by simp [PairWindowSpec.childAt]))).injective
  exact Subtype.val_injective hd

theorem PairWindowSpec.vertexOwner_injectiveOnSide {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) :
    Injective (P.vertexOwner S k r s) := by
  intro i j h
  by_cases hr : r.1 < k.1
  · simpa [vertexOwner,hr] using h
  · by_cases hEq : r = k
    · subst r
      cases ei : (P.splitDigitRaw S k s i).1 <;> cases ej : (P.splitDigitRaw S k s j).1 <;>
        simp [vertexOwner,ei,ej,(scheduleNode S k).physicalParentCode.injective.eq_iff] at h
      · exact P.sameSide_splitPositionExt S k s h.1 (ei.trans (congrArg Sum.inl h.2 |>.trans ej.symm))
      · exact h
    · simpa [vertexOwner,hr,hEq] using h

theorem PairWindowSpec.vertexOwner_atSplit_cross {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (i j : ℕ) :
    P.vertexOwner S k k false i = P.vertexOwner S k k true j ↔
    (actualPairRankPosition S P k k false i).1 = (actualPairRankPosition S P k k true j).1 ∧
      splitChildOwner false (P.splitDigitRaw S k false i) =
        splitChildOwner true (P.splitDigitRaw S k true j) := by
  rw [splitChildOwner_shared]
  cases hi : (P.splitDigitRaw S k false i).1 <;> cases hj : (P.splitDigitRaw S k true j).1 <;>
    simp [vertexOwner,hi,hj,(scheduleNode S k).physicalParentCode.injective.eq_iff,eq_comm]

/-- Vertex owners on the actual raw pair, including shared
bottom/path slots. The physical root action preserves exactly,
not just preserves forward, every owner identification. -/
theorem PairWindowSpec.vertexOwner_rootReindex_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (f : ℕ ≃ ℕ)
    (s t : Bool) (i j : ℕ) :
    P.vertexOwner S k r s ((P.rootReindex S k s f).perm r i) =
      P.vertexOwner S k r t ((P.rootReindex S k t f).perm r j) ↔
    P.vertexOwner S k r s i = P.vertexOwner S k r t j := by
  have hsame (s : Bool) (i j : ℕ) :
      P.vertexOwner S k r s ((P.rootReindex S k s f).perm r i) =
        P.vertexOwner S k r s ((P.rootReindex S k s f).perm r j) ↔
      P.vertexOwner S k r s i = P.vertexOwner S k r s j := by
    simp only [(P.vertexOwner_injectiveOnSide S k r s).eq_iff,Equiv.apply_eq_iff_eq]
  have hcross (i j : ℕ) :
      P.vertexOwner S k r false ((P.rootReindex S k false f).perm r i) =
        P.vertexOwner S k r true ((P.rootReindex S k true f).perm r j) ↔
      P.vertexOwner S k r false i = P.vertexOwner S k r true j := by
    by_cases hr : r.1 < k.1
    · rw [P.rootReindex_commonPrefix S k r false f hr,P.rootReindex_commonPrefix S k r true f hr]
      simp [vertexOwner,hr]
    · by_cases he : r = k
      · subst r
        simp only [P.vertexOwner_atSplit_cross]
        exact P.rootReindex_splitCommon_iff S k f i j
      · simp [vertexOwner,hr,he]
  cases s <;> cases t
  · exact hsame false i j
  · exact hcross i j
  · rw [eq_comm (b:=P.vertexOwner S k r false ((P.rootReindex S k false f).perm r j)),
      eq_comm (b:=P.vertexOwner S k r false j)]
    exact hcross j i
  · exact hsame true i j

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.rawRootLabel_occurrence {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ)
    (o : Occurrence L r) :
    P.rawRootLabel S k r s i =
      let C := P.childAt k (scheduleLadder L o.limit o.isLimit 0).1 s
      C.rootLabel (C.numbering ((S.words o.limit o.index).symm i 0)) := by
  classical
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [rawRootLabel,dite_eq_left h]
  have he : Classical.choice h = o := (S.occurrenceSubsingleton r).elim _ _
  exact congrArg (fun o : Occurrence L r =>
    let C := P.childAt k (scheduleLadder L o.limit o.isLimit 0).1 s
    C.rootLabel (C.numbering ((S.words o.limit o.index).symm i 0))) he

theorem PairWindowSpec.rawRootLabel_commonPrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s t : Bool) (i : ℕ)
    (h : r.1 < k.1) :
    P.rawRootLabel S k r s i = P.rawRootLabel S k r t i := by
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [P.rawRootLabel_occurrence S k r s i o,P.rawRootLabel_occurrence S k r t i o]
    have hr : (scheduleLadder L o.limit o.isLimit 0).1.1 < k.1 := by
      apply lt_of_le_of_lt _ h
      rw [←o.atRank]
      exact (L.increasing o.limit.1 o.isLimit).monotone (Nat.zero_le _)
    exact congrArg (fun C : PairChildSpec => C.rootLabel (C.numbering ((S.words o.limit o.index).symm i 0)))
      ((P.childAt_belowSplit k _ s hr).trans (P.childAt_belowSplit k _ t hr).symm)
  · simp only [rawRootLabel,dite_eq_right he]
    exact congrArg (fun C : PairChildSpec => C.rootLabel (C.numbering i))
      ((P.childAt_belowSplit k r s h).trans (P.childAt_belowSplit k r t h).symm)

theorem PairWindowSpec.rawRootLabel_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ)
    (p : ParentSpec r) (hp : (scheduleNode S r).parent = some p) :
    P.rawRootLabel S k r s i = P.rawRootLabel S k p.rank.1 s (p.parent i) := by
  obtain ⟨_,⟨o⟩⟩ := printedParent_hasBothOccurrences S r p hp
  rw [scheduleNode_occurrence S o] at hp
  rw [P.rawRootLabel_occurrence S k r s i o]
  obtain ⟨v,hv,n,hn⟩ := o
  cases n with
  | zero => simp [occurrenceChart,NodeChart.parent] at hp
  | succ n =>
    simp only [occurrenceChart,NodeChart.parent,Option.some.injEq] at hp
    subst p
    rw [P.rawRootLabel_occurrence S k (scheduleLadder L v hv n).1 s _
      (⟨v,hv,n,rfl⟩ : Occurrence L (scheduleLadder L v hv n).1)]
    simp only [Equiv.symm_apply_apply]
    rfl

theorem PairWindowSpec.rawRootLabel_noParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ)
    (hp : (scheduleNode S r).parent = none) :
    P.rawRootLabel S k r s i = (P.childAt k r s).rootLabel (actualPairRankPosition S P k r s i).2 := by
  simp only [actualPairRankPosition,NodeChart.pairPosition_slot]
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [scheduleNode_occurrence S o] at hp ⊢
    rw [P.rawRootLabel_occurrence S k r s i o]
    obtain ⟨v,hv,n,hn⟩ := o
    cases n with
    | zero =>
      have hr : (scheduleLadder L v hv 0).1 = r := Subtype.ext hn
      simp only [occurrenceChart,NodeChart.slot]
      exact congrArg (fun q : Rank a =>
        let C := P.childAt k q s
        C.rootLabel (C.numbering ((S.words v 0).symm i 0))) hr
    | succ n => simp [occurrenceChart,NodeChart.parent] at hp
  · have hn : scheduleNode S r = .plain := dite_eq_right he
    simp [rawRootLabel,he,hn,NodeChart.slot]

theorem PairChildSpec.rootLabel_cast {C E : PairChildSpec} (h : C = E) (q : C.Digit) :
    C.rootLabel q = E.rootLabel (Equiv.cast (congrArg PairChildSpec.Digit h) q) := by subst E; rfl

theorem PairWindowSpec.rawRootLabel_split_noParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) (i : ℕ)
    (hp : (scheduleNode S k).parent = none) :
    P.rawRootLabel S k k s i = Sum.elim id id (P.splitDigitRaw S k s i).1 := by
  rw [P.rawRootLabel_noParent S k k s i hp]
  have hC : P.childAt k k s = .split (P.privatePart s) := by simp [PairWindowSpec.childAt]
  exact PairChildSpec.rootLabel_cast hC _

theorem PairWindowSpec.vertexOwner_rootTag {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (s t : Bool) (i j : ℕ) (h : P.vertexOwner S k r s i = P.vertexOwner S k r t j) :
    P.rawRootLabel S k r s i = P.rawRootLabel S k r t j := by
  by_cases hs : s = t
  · subst t
    rw [P.vertexOwner_injectiveOnSide S k r s h]
  have hCross (i j : ℕ)
      (he : P.vertexOwner S k r false i = P.vertexOwner S k r true j) :
      P.rawRootLabel S k r false i = P.rawRootLabel S k r true j := by
    by_cases hr : r.1 < k.1
    · have hEq : i = j := by simpa [vertexOwner,hr] using he
      subst j
      exact P.rawRootLabel_commonPrefix S k r _ _ _ hr
    · by_cases hk : r = k
      · subst r
        obtain ⟨hP,hC⟩ := (P.vertexOwner_atSplit_cross S k i j).mp he
        cases hc : (scheduleNode S k).parent with
        | none =>
          obtain ⟨n,hi,hj⟩ := (splitChildOwner_shared _ _).mp hC
          rw [P.rawRootLabel_split_noParent S k false i hc,
            P.rawRootLabel_split_noParent S k true j hc,hi,hj]
        | some p =>
          have hP' : p.parent i = p.parent j := by
            rw [←(scheduleNode S k).parentSlot_isParent hc i,←(scheduleNode S k).parentSlot_isParent hc j]
            rw [←NodeChart.pairPosition_parentSlot,←NodeChart.pairPosition_parentSlot]
            exact congrArg (scheduleNode S k).physicalParentCode hP
          rw [P.rawRootLabel_parent S k k false i p hc,P.rawRootLabel_parent S k k true j p hc,hP']
          exact P.rawRootLabel_commonPrefix S k p.rank.1 _ _ _ p.rank.2
      · simp [vertexOwner,hr,hk] at he
  cases s <;> cases t
  · cases hs rfl
  · exact hCross i j h
  · exact (hCross j i h.symm).symm
  · cases hs rfl

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

abbrev PrintedFirstClassKey := ℕ × SplitClassKind × ℕ
abbrev PrintedExtraClassKey := ℕ × ℕ

def PairWindowSpec.firstClassKey {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+1) (s : Bool) (i : ℕ) :
    PrintedFirstClassKey :=
  ((scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r s i).1,
    firstSuccessorClassOwner (P.classDigitRaw S k r h s i))

def PairWindowSpec.extraClassKey {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (h : r.1 = k.1+2)
    (s : Bool) (he : P.extra s = true) (i : ℕ) : PrintedExtraClassKey :=
  ((scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r s i).1,
    (P.extraDigitRaw S k r h s he i).1)

abbrev PrintedWidthTwo {L : LadderSystem.{u}} (a : Ordinal.{u}) :=
  ∀ r s : Rank a, Nonempty (Occurrence L r) → Nonempty (Occurrence L s) →
    r.1 < s.1 → r.1+2 < s.1

theorem windowFirst_le_second {a : Ordinal.{u}} (k r : Rank a) (h : r.1=k.1+1) :
    r.1 ≤ k.1+2 := by rw [h,←one_add_one_eq_two,←add_assoc]; exact (lt_add_one _).le

theorem PairWindowSpec.firstClassKey_rootReindex_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (h : r.1=k.1+1) (s t : Bool) (f : ℕ ≃ ℕ) (i j : ℕ) :
    P.firstClassKey S k r h s ((P.rootReindex S k s f).perm r i) =
      P.firstClassKey S k r h t ((P.rootReindex S k t f).perm r j) ↔
        P.firstClassKey S k r h s i = P.firstClassKey S k r h t j := by
  simpa only [firstClassKey,Prod.mk.injEq,(scheduleNode S r).physicalParentCode.injective.eq_iff] using
    P.rootReindex_firstClass_iff S k r h s t f i j
      (printedParent_below_window S gap k r (windowFirst_le_second k r h))

theorem PairWindowSpec.extraClassKey_rootReindex_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (h : r.1=k.1+2) (s : Bool) (he : P.extra s = true) (f : ℕ ≃ ℕ) (i j : ℕ) :
    P.extraClassKey S k r h s he ((P.rootReindex S k s f).perm r i) =
      P.extraClassKey S k r h s he ((P.rootReindex S k s f).perm r j) ↔
        P.extraClassKey S k r h s he i = P.extraClassKey S k r h s he j := by
  simpa only [extraClassKey,Prod.mk.injEq,(scheduleNode S r).physicalParentCode.injective.eq_iff] using
    P.rootReindex_extraClass_iff S k r h s he f i j
      (printedParent_below_window S gap k r h.le)

theorem PairWindowSpec.firstClassTwoSided_invariant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (h : r.1=k.1+1) (s : Bool) (i : ℕ) (f : ℕ ≃ ℕ) :
    (P.classDigitRaw S k r h s ((P.rootReindex S k s f).perm r i)).1.1 =
      (P.classDigitRaw S k r h s i).1.1 := by
  rw [P.rootReindex_classDigit S k r h s f i]
  have hAux (b : Bool) (p : FirstSuccessorChildDigit P.occurs (fun e => !(P.privatePart e)) s) :
      (if b then p else (PairChildSpec.classes P.occurs P.twoSided
        (fun e => !(P.privatePart e)) s).moveRoot f p).1.1 = p.1.1 := by cases b <;> rfl
  exact hAux _ _

theorem PairWindowSpec.firstClassKey_rootLabel {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (h : r.1=k.1+1) (s t : Bool) (i j : ℕ)
    (he : P.firstClassKey S k r h s i = P.firstClassKey S k r h t j) :
    P.rawRootLabel S k r s i = P.rawRootLabel S k r t j := by
  cases hp : (scheduleNode S r).parent with
  | none =>
    rw [P.rawRootLabel_noParent S k r s i hp,P.rawRootLabel_noParent S k r t j hp]
    have h₁ := PairChildSpec.rootLabel_cast (P.childAt_firstSuccessor k r h s)
      (actualPairRankPosition S P k r s i).2
    have h₂ := PairChildSpec.rootLabel_cast (P.childAt_firstSuccessor k r h t)
      (actualPairRankPosition S P k r t j).2
    exact h₁.trans ((congrArg (fun x : PrintedFirstClassKey => x.2.2) he).trans h₂.symm)
  | some p =>
    have hp' : parentSpec ((printedDiagramSpec S).shape r) = some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hp
    have hP : p.parent i = p.parent j := by
      rw [←actualPairRankPosition_parent S P k r s p hp' i,←actualPairRankPosition_parent S P k r t p hp' j]
      exact congrArg Prod.fst he
    rw [P.rawRootLabel_parent S k r s i p hp,P.rawRootLabel_parent S k r t j p hp,hP]
    exact P.rawRootLabel_commonPrefix S k p.rank.1 _ _ _
      (printedParent_below_window S gap k r (windowFirst_le_second k r h) p hp)

theorem PairWindowSpec.extraClassKey_rootLabel {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+2) (s : Bool) (he : P.extra s = true) (i j : ℕ)
    (hEq : P.extraClassKey S k r h s he i = P.extraClassKey S k r h s he j) :
    P.rawRootLabel S k r s i = P.rawRootLabel S k r s j := by
  cases hp : (scheduleNode S r).parent with
  | none =>
    rw [P.rawRootLabel_noParent S k r s i hp,P.rawRootLabel_noParent S k r s j hp]
    have h₁ := PairChildSpec.rootLabel_cast (P.childAt_extra k r h s he)
      (actualPairRankPosition S P k r s i).2
    have h₂ := PairChildSpec.rootLabel_cast (P.childAt_extra k r h s he)
      (actualPairRankPosition S P k r s j).2
    exact h₁.trans ((congrArg (fun x : PrintedExtraClassKey => x.2) hEq).trans h₂.symm)
  | some p =>
    have hp' : parentSpec ((printedDiagramSpec S).shape r) = some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hp
    have hP : p.parent i = p.parent j := by
      rw [←actualPairRankPosition_parent S P k r s p hp' i,←actualPairRankPosition_parent S P k r s p hp' j]
      exact congrArg Prod.fst hEq
    rw [P.rawRootLabel_parent S k r s i p hp,P.rawRootLabel_parent S k r s j p hp,hP]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

inductive PrintedPairEdgeMode {a : Ordinal.{u}} (k q r : Rank a)
  | ordinary
  | first (h : r.1=k.1+1) (hq : q=k)
  | extra (h : r.1=k.1+2) (hq : q.1=k.1+1)

def printedPairEdgeMode {a : Ordinal.{u}} (k q r : Rank a) (hs : q.1+1=r.1) :
    PrintedPairEdgeMode k q r :=
  if h : r.1=k.1+1 then
    .first h (Subtype.ext (Order.succ_injective (by simpa only [Order.succ_eq_add_one] using hs.trans h)))
  else if h : r.1=k.1+2 then
    .extra h (Order.succ_injective (by
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one,hs,h,add_assoc,one_add_one_eq_two]))
  else .ordinary

def PairWindowSpec.splitCommonRaw {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (s : Bool) (j : ℕ) : Prop :=
  ∃ i, (P.splitDigitRaw S k s j).1 = .inl i

theorem PairWindowSpec.splitCommonRaw_rootReindex_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (s : Bool) (f : ℕ ≃ ℕ) (j : ℕ) :
    P.splitCommonRaw S k s ((P.rootReindex S k s f).perm k j) ↔ P.splitCommonRaw S k s j := by
  unfold splitCommonRaw
  rw [P.rootReindex_splitDigit]
  have g (b : Bool) (p : SplitChildDigit (P.privatePart s)) :
      (∃ i : ℕ, (if b then p else (PairChildSpec.split (P.privatePart s)).moveRoot f p).1 =
          (Sum.inl i : ℕ ⊕ ℕ)) ↔ ∃ i, p.1 = .inl i := by
    cases b
    · rcases p with ⟨p,hp⟩
      cases p
      · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
      · constructor
        · rintro ⟨i,h⟩
          cases h
        · rintro ⟨i,h⟩
          cases h
    · rfl
  exact g _ _

/-- Only class-to-common and extra-class-to-shared-singleton
edges identify two distinct vertices' bit occurrences. All
remaining edges are indexed by the actual pair of vertex owners. -/
inductive PrintedPairBitOwner
  | ordinary (upper lower : PrintedVertexOwner)
  | classCommon (upper : PrintedFirstClassKey) (lower : PrintedVertexOwner)
  | extraCommon (s : Bool) (upper : PrintedExtraClassKey) (lower : PrintedVertexOwner)

def PairWindowSpec.bitOwner {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k q r : Rank a) :
    PrintedPairEdgeMode k q r → Bool → ℕ → ℕ → PrintedPairBitOwner
  | .ordinary, s, i, j => .ordinary (P.vertexOwner S k r s i) (P.vertexOwner S k q s j)
  | .first h _, s, i, j =>
    if P.splitCommonRaw S k s j then
      .classCommon (P.firstClassKey S k r h s i) (P.vertexOwner S k q s j)
    else .ordinary (P.vertexOwner S k r s i) (P.vertexOwner S k q s j)
  | .extra h hq, s, i, j =>
    if he : P.extra s = true ∧ (P.classDigitRaw S k q hq s j).1.1 = .twoSided then
      .extraCommon s (P.extraClassKey S k r h s he.1 i) (P.vertexOwner S k q s j)
    else .ordinary (P.vertexOwner S k r s i) (P.vertexOwner S k q s j)

theorem PairWindowSpec.bitOwner_rootReindex_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k q r : Rank a) (m : PrintedPairEdgeMode k q r) (s t : Bool) (f : ℕ ≃ ℕ)
    (i j u v : ℕ) :
    P.bitOwner S k q r m s ((P.rootReindex S k s f).perm r i) ((P.rootReindex S k s f).perm q j) =
      P.bitOwner S k q r m t ((P.rootReindex S k t f).perm r u) ((P.rootReindex S k t f).perm q v) ↔
    P.bitOwner S k q r m s i j = P.bitOwner S k q r m t u v := by
  cases m with
  | ordinary => simp [bitOwner,P.vertexOwner_rootReindex_iff]
  | first h hq =>
    subst q
    have hL := P.splitCommonRaw_rootReindex_iff S k s f j
    have hR := P.splitCommonRaw_rootReindex_iff S k t f v
    by_cases hs : P.splitCommonRaw S k s j <;> by_cases ht : P.splitCommonRaw S k t v <;>
      simp [bitOwner,P.vertexOwner_rootReindex_iff,P.firstClassKey_rootReindex_iff S gap,
        hs,ht,hL,hR]
  | extra h hq =>
    have hL := P.firstClassTwoSided_invariant S k q hq s j f
    have hR := P.firstClassTwoSided_invariant S k q hq t v f
    by_cases hs : P.extra s = true ∧ (P.classDigitRaw S k q hq s j).1.1 = .twoSided
    <;> by_cases ht : P.extra t = true ∧ (P.classDigitRaw S k q hq t v).1.1 = .twoSided
    <;> simp [bitOwner,hL,hR,hs,ht,P.vertexOwner_rootReindex_iff]
    by_cases he : s=t
    · subst t
      simp [P.extraClassKey_rootReindex_iff S gap,P.vertexOwner_rootReindex_iff]
    · simp [he]

theorem PairWindowSpec.bitOwner_rootLabel {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k q r : Rank a) (m : PrintedPairEdgeMode k q r) (s t : Bool) (i j u v : ℕ)
    (e : P.bitOwner S k q r m s i j = P.bitOwner S k q r m t u v) :
    P.rawRootLabel S k r s i = P.rawRootLabel S k r t u := by
  cases m with
  | ordinary =>
    exact P.vertexOwner_rootTag S k r s t i u (PrintedPairBitOwner.ordinary.inj e).1
  | first h hq =>
    by_cases hs : P.splitCommonRaw S k s j <;> by_cases ht : P.splitCommonRaw S k t v <;>
      simp [bitOwner,hs,ht] at e
    · exact P.firstClassKey_rootLabel S gap k r h s t i u e.1
    · exact P.vertexOwner_rootTag S k r s t i u e.1
  | extra h hq =>
    by_cases hs : P.extra s = true ∧ (P.classDigitRaw S k q hq s j).1.1 = .twoSided
    <;> by_cases ht : P.extra t = true ∧ (P.classDigitRaw S k q hq t v).1.1 = .twoSided
    <;> simp [bitOwner,hs,ht] at e
    · obtain ⟨he,hEq,_⟩ := e
      subst t
      exact P.extraClassKey_rootLabel S k r h s hs.1 i u hEq
    · exact P.vertexOwner_rootTag S k r s t i u e.1

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function
def finiteDataCell {I : Type u} {V : I → Type v} (F : Finset I) (x : ∀ i, V i) :
    Set (∀ i, V i) := {y | ∀ i ∈ F, y i = x i}

theorem finiteDataCell_open {I : Type u} {V : I → Type v}
    [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)]
    (F : Finset I) (x : ∀ i, V i) :
    IsOpen (finiteDataCell F x) :=
  isOpen_set_pi F.finite_toSet (fun i _ => isOpen_discrete ({x i} : Set (V i)))

theorem exists_finiteDataCell_subset {I : Type u} {V : I → Type v}
    [∀ i, TopologicalSpace (V i)]
    {U : Set (∀ i, V i)} (hU : IsOpen U) {x : ∀ i, V i} (hx : x ∈ U)
    (F : Finset I) :
    ∃ D : Finset I, F ⊆ D ∧ finiteDataCell D x ⊆ U := by
  classical
  obtain ⟨J, W, hW, hSub⟩ := isOpen_pi_iff.mp hU x hx
  exact ⟨F ∪ J,Finset.subset_union_left,fun y hy => hSub
    (fun i hi => (hy i (Finset.mem_union_right _ hi)).symm ▸ (hW i hi).2)⟩

theorem finiteDataCell_disjoint_patch {I : Type u} {V : I → Type v}
    (A B : Finset I) (h : Disjoint A B) (x y : ∀ i, V i) :
    (finiteDataCell A x ∩ finiteDataCell B y).Nonempty := by
  classical
  refine ⟨fun i => if i ∈ B then y i else x i,?_,?_⟩
  · intro i hi
    simp [fun hj => Finset.disjoint_left.mp h hi hj]
  · intro i hi
    simp [hi]


end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology
open scoped Classical
noncomputable section

/-- An exact root motion on actual owner coordinates. The value
maps need not be trivial: paths move as whole data in their trees,
not as independently permuted bits. -/
structure PhysicalRootMotion {I : Type u} (V : I → Type v)
    [∀ i, TopologicalSpace (V i)] where
  root : I → ℕ
  perm : (ℕ ≃ ℕ) → Equiv.Perm I
  field : ∀ f i, V i ≃ₜ V (perm f i)
  root_action : ∀ f i, root (perm f i) = f (root i)

def PhysicalRootMotion.act {I : Type u} {V : I → Type v}
    [∀ i, TopologicalSpace (V i)] (A : PhysicalRootMotion V) (f : ℕ ≃ ℕ) :
    (∀ i, V i) ≃ₜ (∀ i, V i) :=
  (Homeomorph.piCongrRight (A.field f)).trans (Homeomorph.piCongrLeft (Y:=V) (A.perm f))

theorem PhysicalRootMotion.act_read {I : Type u} {V : I → Type v}
    [∀ i, TopologicalSpace (V i)] (A : PhysicalRootMotion V) (f : ℕ ≃ ℕ)
    (d : ∀ i, V i) (i : I) : A.act f d (A.perm f i) = A.field f i (d i) := by
  simp [act]

/-- Exact finite-cylinder displacement on the actual owner
product. No separate side projection is treated as open. -/
theorem PhysicalRootMotion.topologicallyTransitive {I : Type u} {V : I → Type v}
    [∀ i, TopologicalSpace (V i)] (A : PhysicalRootMotion V)
    (U W : Set (∀ i, V i)) (hU : IsOpen U) (hW : IsOpen W)
    (nU : U.Nonempty) (nW : W.Nonempty) :
    ∃ f : ℕ ≃ ℕ, ∃ d ∈ U, A.act f d ∈ W := by
  classical
  obtain ⟨u,hu⟩ := nU
  obtain ⟨w,hw⟩ := nW
  obtain ⟨D,_,hD⟩ := exists_finiteDataCell_subset hU hu ∅
  obtain ⟨E,_,hE⟩ := exists_finiteDataCell_subset hW hw ∅
  obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range ((D ∪ E).image A.root)
  let f := blockSwap m
  let E' := E.image (A.perm f).symm
  have hDE : Disjoint D E' := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi'
    have h₁ : A.root i < m := Finset.mem_range.mp
      (hm (Finset.mem_image.mpr ⟨i,Finset.mem_union_left _ hi,rfl⟩))
    have h₂ : A.root j < m := Finset.mem_range.mp
      (hm (Finset.mem_image.mpr ⟨j,Finset.mem_union_right _ hj,rfl⟩))
    have h₃ : A.perm f i = j := (A.perm f).symm_apply_eq.mp he |>.symm
    have h₄ : m ≤ A.root j := by
      rw [←h₃,A.root_action]
      exact blockSwap_ge h₁
    exact h₂.not_ge h₄
  obtain ⟨d,hd,he⟩ := finiteDataCell_disjoint_patch D E' hDE u ((A.act f).symm w)
  refine ⟨f,d,hD hd,hE ?_⟩
  intro j hj
  let i := (A.perm f).symm j
  have hi : i ∈ E' := Finset.mem_image.mpr ⟨j,hj,rfl⟩
  have hv : A.perm f i = j := (A.perm f).apply_symm_apply j
  change A.act f d j = w j
  rw [←hv,A.act_read,he _ hi,←A.act_read,(A.act f).apply_symm_apply]

/-- The printed category test consumes continuous pair readouts
and these owner-coordinate moves. Prefix preservation may come
from different raw reindexings of the two individual diagrams. -/
theorem PhysicalRootMotion.agreementDichotomy {I : Type u} {V : I → Type v}
    [∀ i, TopologicalSpace (V i)] [BaireSpace (∀ i, V i)]
    {a : Ordinal.{w}} (D : DiagramSpec a)
    (A : PhysicalRootMotion V) (l r : (∀ i,V i) → Diagram D)
    (E : Diagram D → Diagram D → Prop) (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix D a x y → E x y)
    (hMove : ∀ f d, Prefix D a (l d) (l (A.act f d)) ∧ Prefix D a (r d) (r (A.act f d)))
    (hB : BaireMeasurableSet {d | E (l d) (r d)}) :
    {d | E (l d) (r d)} ∈ residual (∀ i,V i) ∨
      {d | ¬E (l d) (r d)} ∈ residual (∀ i,V i) := by
  apply residualDichotomy_of_transitive _ hB (range A.act)
  · rintro _ ⟨f,rfl⟩ d
    have hl := hExt (hMove f d).1
    have hr := hExt (hMove f d).2
    exact ⟨fun e => hE.trans hl (hE.trans e (hE.symm hr)),
      fun e => hE.trans (hE.symm hl) (hE.trans e hr)⟩
  · intro U W hu hw nu nw
    obtain ⟨f,d,hd,hd'⟩ := A.topologicallyTransitive U W hu hw nu nw
    exact ⟨A.act f,mem_range_self f,d,hd,hd'⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function
open scoped Classical
noncomputable section

/-- Lift a physical occurrence reindexing to the quotient by
literal shared-owner equality. The occurrence representative is
only a proof device; its choice does not affect the key. -/
def ownerRangePerm {I : Type u} {K : Type v} (owner : I → K)
    (f : Equiv.Perm I) (h : ∀ i j, owner (f i) = owner (f j) ↔ owner i = owner j) :
    Equiv.Perm (range owner) := by
  let F (q : range owner) : range owner := ⟨owner (f q.2.choose), mem_range_self _⟩
  have hF (i : I) : F ⟨owner i,mem_range_self i⟩ = ⟨owner (f i),mem_range_self _⟩ := by
    let y : range owner := ⟨owner i,mem_range_self i⟩
    exact Subtype.ext ((h _ _).mpr (show owner y.2.choose = owner i from y.2.choose_spec))
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro x y e
    apply Subtype.ext
    exact x.2.choose_spec.symm.trans (((h _ _).mp (congrArg Subtype.val e)).trans y.2.choose_spec)
  · rintro ⟨q,⟨i,rfl⟩⟩
    exact ⟨⟨owner (f.symm i),mem_range_self _⟩,by rw [hF,f.apply_symm_apply]⟩

theorem ownerRangePerm_read {I : Type u} {K : Type v} (owner : I → K)
    (f : Equiv.Perm I) (h : ∀ i j, owner (f i) = owner (f j) ↔ owner i = owner j) (i : I) :
    ownerRangePerm owner f h ⟨owner i,mem_range_self i⟩ =
      ⟨owner (f i),mem_range_self _⟩ := by
  let y : range owner := ⟨owner i,mem_range_self i⟩
  exact Subtype.ext ((h _ _).mpr (show owner y.2.choose = owner i from y.2.choose_spec))

/-- Once the physical action preserves and reflects owner equality,
and the first-root label is constant on each owner, this constructs
the actual owner-coordinate motion used by the local category
argument. No side-projection or choice of a chart point is used. -/
def physicalRootMotion_of_occurrences {I : Type u} {K : Type v} (owner : I → K)
    (v : I → ℕ) (same : ∀ i j, owner i = owner j → v i = v j)
    (P : (ℕ ≃ ℕ) → Equiv.Perm I)
    (hp : ∀ f i j, owner (P f i) = owner (P f j) ↔ owner i = owner j)
    (hv : ∀ f i, v (P f i) = f (v i))
    (V : range owner → Type w)
    [∀ i, TopologicalSpace (V i)]
    (field : ∀ f i, V i ≃ₜ V (ownerRangePerm owner (P f) (hp f) i)) :
    PhysicalRootMotion V where
  root j := v j.2.choose
  perm f := ownerRangePerm owner (P f) (hp f)
  field := field
  root_action := by
    intro f j
    choose i hi using j.2
    have hj : j = ⟨owner i,mem_range_self i⟩ := Subtype.ext hi.symm
    subst j
    rw [ownerRangePerm_read]
    let x : range owner := ⟨owner i,mem_range_self i⟩
    let y : range owner := ⟨owner (P f i),mem_range_self _⟩
    change v y.2.choose = f (v x.2.choose)
    rw [same _ _ y.2.choose_spec,hv,same _ _ x.2.choose_spec]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

/-- Occurrences are attached to actual printed rows, not hypothetical fields
at a nonexistent rank. A limit path remains one whole occurrence. -/
inductive PrintedPairOccurrence (a : Ordinal.{u})
  | base (s : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ)
  | path (s : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i : ℕ)
  | bit (s : Bool) (q r : Rank a) (hr : q.1+1=r.1) (i j : ℕ)

inductive PrintedPairOwner (a : Ordinal.{u})
  | base (r : Rank a) (k : PrintedVertexOwner)
  | path (r : Rank a) (k : PrintedVertexOwner)
  | bit (r : Rank a) (k : PrintedPairBitOwner)

def PairWindowSpec.occurrenceOwner {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) :
    PrintedPairOccurrence a → PrintedPairOwner a
  | .base s r _ i => .base r (P.vertexOwner S k r s i)
  | .path s r _ i => .path r (P.vertexOwner S k r s i)
  | .bit s q r h i j => .bit r (P.bitOwner S k q r (printedPairEdgeMode k q r h) s i j)

def PrintedPairOccurrence.reindex {a : Ordinal.{u}}
    (perm : Bool → Rank a → Equiv.Perm ℕ) : Equiv.Perm (PrintedPairOccurrence a) where
  toFun
    | .base s r h i => .base s r h (perm s r i)
    | .path s r h i => .path s r h (perm s r i)
    | .bit s q r h i j => .bit s q r h (perm s r i) (perm s q j)
  invFun
    | .base s r h i => .base s r h ((perm s r).symm i)
    | .path s r h i => .path s r h ((perm s r).symm i)
    | .bit s q r h i j => .bit s q r h ((perm s r).symm i) ((perm s q).symm j)
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp

def PairWindowSpec.occurrenceMove {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (f : ℕ ≃ ℕ) :
    Equiv.Perm (PrintedPairOccurrence a) :=
  PrintedPairOccurrence.reindex (fun s => (P.rootReindex S k s f).perm)

theorem occurrencePredUnique {a : Ordinal.{u}} {r q q' : Rank a}
    (h : q.1+1=r.1) (h' : q'.1+1=r.1) : q=q' :=
  Subtype.ext (Order.succ_injective (by simpa only [Order.succ_eq_add_one] using h.trans h'.symm))

theorem PairWindowSpec.occurrenceOwner_move {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (f : ℕ ≃ ℕ) (x y : PrintedPairOccurrence a) :
    P.occurrenceOwner S k (P.occurrenceMove S k f x) =
        P.occurrenceOwner S k (P.occurrenceMove S k f y) ↔
      P.occurrenceOwner S k x = P.occurrenceOwner S k y := by
  cases x <;> cases y <;> simp only [occurrenceMove,PrintedPairOccurrence.reindex,Equiv.coe_fn_mk,
    occurrenceOwner,reduceCtorEq,PrintedPairOwner.base.injEq,PrintedPairOwner.path.injEq,
    PrintedPairOwner.bit.injEq]
  · rename_i r _ _ _ r' _ _
    by_cases h : r=r'
    · subst r'
      simp [P.vertexOwner_rootReindex_iff]
    · simp [h]
  · rename_i r _ _ _ r' _ _
    by_cases h : r=r'
    · subst r'
      simp [P.vertexOwner_rootReindex_iff]
    · simp [h]
  · rename_i q r hr _ _ _ q' r' hr' _ _
    by_cases h : r=r'
    · subst r'
      have hq := occurrencePredUnique hr hr'
      subst q'
      simp [P.bitOwner_rootReindex_iff S gap]
    · simp [h]

def PairWindowSpec.occurrenceRoot {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) : PrintedPairOccurrence a → ℕ
  | .base s r _ i | .path s r _ i | .bit s _ r _ i _ => P.rawRootLabel S k r s i

theorem PairWindowSpec.occurrenceRoot_constant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (x y : PrintedPairOccurrence a)
    (h : P.occurrenceOwner S k x = P.occurrenceOwner S k y) :
    P.occurrenceRoot S k x = P.occurrenceRoot S k y := by
  cases x <;> cases y <;> simp only [occurrenceOwner,reduceCtorEq,PrintedPairOwner.base.injEq,
    PrintedPairOwner.path.injEq,PrintedPairOwner.bit.injEq] at h
  · obtain ⟨e,h⟩ := h
    subst_vars
    exact P.vertexOwner_rootTag S k _ _ _ _ _ h
  · obtain ⟨e,h⟩ := h
    subst_vars
    exact P.vertexOwner_rootTag S k _ _ _ _ _ h
  · rename_i q r hr _ _ _ q' r' hr' _ _
    obtain ⟨e,h⟩ := h
    subst r'
    have hq := occurrencePredUnique hr hr'
    subst q'
    exact P.bitOwner_rootLabel S gap k _ _ _ _ _ _ _ _ _ h

theorem PairWindowSpec.occurrenceRoot_move {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (f : ℕ ≃ ℕ) (x : PrintedPairOccurrence a) :
    P.occurrenceRoot S k (P.occurrenceMove S k f x) =
      f (P.occurrenceRoot S k x) := by
  cases x <;> simp only [occurrenceMove,PrintedPairOccurrence.reindex,Equiv.coe_fn_mk,occurrenceRoot] <;>
    exact P.typedRootReindex_label S _ _ _ _ _

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PairWindowSpec.pathMove_common {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (_S : PrintedSchedule L a)
    (k r : Rank a) (hr : IsSuccLimit r.1) (s : Bool) (f : ℕ ≃ ℕ)
    (h : r.1 ≤ k.1) :
    freeWarpPath (P.rootTreeMove (L:=L) k s f) r hr =
      freeWarpPath (fun _ => rootChildWarp (PairChildSpec.plain.moveRawRoot f)) r hr := by
  have h0 : (scheduleLadder L r hr 0).1.1 < k.1 :=
    lt_of_lt_of_le (scheduleLadder L r hr 0).2 h
  have he : P.rootTreeMove (L:=L) k s f r =
      rootChildWarp (PairChildSpec.plain.moveRawRoot f) := by
    funext n w
    cases n <;> simp [rootTreeMove,rootChildWarp,hr,P.childAt_belowSplit k _ s h0]
  change pathWarpHomeomorph (P.rootTreeMove (L:=L) k s f r) =
    pathWarpHomeomorph (rootChildWarp (PairChildSpec.plain.moveRawRoot f))
  rw [he]

theorem PairWindowSpec.vertexOwner_rank_le_of_cross {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (s t : Bool) (i j : ℕ) (hne : s ≠ t)
    (h : P.vertexOwner S k r s i = P.vertexOwner S k r t j) : r.1 ≤ k.1 := by
  by_contra! hgt
  have hk : r ≠ k := fun he => (ne_of_gt hgt) (congrArg Subtype.val he)
  have hne' := (not_lt_of_ge hgt.le : ¬r.1<k.1)
  apply hne
  exact (PrintedVertexOwner.side.inj (by simpa only [vertexOwner,ite_eq_right hne',ite_eq_right hk] using h)).1

/-- A uniform product fibre gives every owner one selected active component.
The other components are inert and the separate coordinate projections
forget them. In particular a path is transformed by one whole-path map. -/
abbrev PrintedPairFibre := (ℕ → Bool) × (ℕ → ℕ) × Bool

def PairWindowSpec.occurrenceWarp {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (k : Rank a) (f : ℕ ≃ ℕ) : PrintedPairOccurrence a → PrintedPairFibre ≃ₜ PrintedPairFibre
  | .base _ _ _ _ | .bit _ _ _ _ _ _ => Homeomorph.refl _
  | .path s r h _ => (Homeomorph.refl _).prodCongr
      ((freeWarpPath (P.rootTreeMove (L:=L) k s f) r h).prodCongr (Homeomorph.refl _))

theorem PairWindowSpec.occurrenceWarp_constant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (f : ℕ ≃ ℕ) (x y : PrintedPairOccurrence a)
    (h : P.occurrenceOwner S k x = P.occurrenceOwner S k y) :
    P.occurrenceWarp (L:=L) k f x = P.occurrenceWarp (L:=L) k f y := by
  cases x <;> cases y <;> simp only [occurrenceOwner,reduceCtorEq,PrintedPairOwner.base.injEq,
    PrintedPairOwner.path.injEq,PrintedPairOwner.bit.injEq] at h
  · rfl
  · rename_i s r hr i t r' hr' j
    obtain ⟨e,h⟩ := h
    subst r'
    by_cases he : s=t
    · subst t; rfl
    · have hk := P.vertexOwner_rank_le_of_cross S k r s t i j he h
      simp only [occurrenceWarp,P.pathMove_common S k r hr s f hk,P.pathMove_common S k r hr t f hk]
  · rfl

abbrev PairWindowSpec.OwnedPairChart {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) :=
  (range (P.occurrenceOwner S k)) → PrintedPairFibre

def PairWindowSpec.ownedMotion {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) :
    PhysicalRootMotion (fun _ : range (P.occurrenceOwner S k) => PrintedPairFibre) :=
  physicalRootMotion_of_occurrences (P.occurrenceOwner S k) (P.occurrenceRoot S k)
    (P.occurrenceRoot_constant S gap k) (P.occurrenceMove S k) (P.occurrenceOwner_move S gap k)
    (P.occurrenceRoot_move S k) (fun _ => PrintedPairFibre)
    (fun f x => P.occurrenceWarp (L:=L) k f x.2.choose)

def PairWindowSpec.chartKey {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (x : PrintedPairOccurrence a) :
    range (P.occurrenceOwner S k) :=
  ⟨P.occurrenceOwner S k x,mem_range_self x⟩

theorem PairWindowSpec.ownedMotion_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (f : ℕ ≃ ℕ) (d : P.OwnedPairChart S k) (x : PrintedPairOccurrence a) :
    (P.ownedMotion S gap k).act f d (P.chartKey S k (P.occurrenceMove S k f x)) =
      P.occurrenceWarp (L:=L) k f x (d (P.chartKey S k x)) := by
  have e : (P.ownedMotion S gap k).perm f (P.chartKey S k x) =
      P.chartKey S k (P.occurrenceMove S k f x) := by
    exact ownerRangePerm_read (P.occurrenceOwner S k) (P.occurrenceMove S k f)
      (P.occurrenceOwner_move S gap k f) x
  rw [←e,PhysicalRootMotion.act_read]
  let y := P.chartKey S k x
  change P.occurrenceWarp (L:=L) k f y.2.choose (d y) = _
  rw [P.occurrenceWarp_constant S k f y.2.choose x y.2.choose_spec]

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

def PairWindowSpec.chartEntry {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (d : P.OwnedPairChart S k)
    (s : Bool) (r : Rank a) (i : ℕ) : (c : Shape r) → c.Entry
  | .base h => (d (P.chartKey S k (.base s r h i))).1
  | .limit h _ _ => (d (P.chartKey S k (.path s r h i))).2.1
  | .successor q h _ => fun j => (d (P.chartKey S k (.bit s q.1 r h i j))).2.2

theorem PairWindowSpec.chartEntry_continuous {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (s : Bool) (r : Rank a) (i : ℕ) (c : Shape r) :
    Continuous (fun d : P.OwnedPairChart S k => P.chartEntry S k d s r i c) := by
  cases c with
  | base h => exact continuous_fst.comp (continuous_apply (P.chartKey S k (.base s r h i)))
  | limit h _ _ => exact continuous_fst.comp (continuous_snd.comp
      (continuous_apply (P.chartKey S k (.path s r h i))))
  | successor q h _ =>
    exact continuous_pi fun j => continuous_snd.comp
      (continuous_snd.comp (continuous_apply (P.chartKey S k (.bit s q.1 r h i j))))

def PairWindowSpec.chartDiagram {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (s : Bool) (d : P.OwnedPairChart S k) :
    Diagram (printedDiagramSpec S) :=
  fun r i => P.chartEntry S k d s r i ((printedDiagramSpec S).shape r)

theorem PairWindowSpec.chartDiagram_continuous {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) :
    Continuous (P.chartDiagram S k s) :=
  continuous_pi fun r => continuous_pi fun i => P.chartEntry_continuous S k s r i _

theorem PairWindowSpec.chartEntry_move {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (s : Bool) (f : ℕ ≃ ℕ) (d : P.OwnedPairChart S k)
    (r : Rank a) (i : ℕ) (c : Shape r) (e : (printedDiagramSpec S).shape r = c) :
    P.chartEntry S k ((P.ownedMotion S gap k).act f d) s r ((P.rootReindex S k s f).perm r i) c =
      (P.rootReindex S k s f).entry r c e (P.chartEntry S k d s r i c) := by
  cases c with
  | base h =>
    exact congrArg Prod.fst (P.ownedMotion_reads S gap k f d (.base s r h i))
  | limit h _ _ =>
    exact congrArg (fun v : PrintedPairFibre => v.2.1)
      (P.ownedMotion_reads S gap k f d (.path s r h i))
  | successor q h _ =>
    funext z
    obtain ⟨j,rfl⟩ := ((P.rootReindex S k s f).perm q.1).surjective z
    simp only [RawReindexing.entry,Equiv.symm_apply_apply]
    exact congrArg (fun v : PrintedPairFibre => v.2.2)
      (P.ownedMotion_reads S gap k f d (.bit s q.1 r h i j))

theorem PairWindowSpec.chartDiagram_move {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (s : Bool) (f : ℕ ≃ ℕ) (d : P.OwnedPairChart S k) :
    P.chartDiagram S k s ((P.ownedMotion S gap k).act f d) =
      (P.rootReindex S k s f).map (P.chartDiagram S k s d) := by
  funext r z
  obtain ⟨i,rfl⟩ := ((P.rootReindex S k s f).perm r).surjective z
  simp only [chartDiagram,RawReindexing.map,Equiv.symm_apply_apply]
  exact P.chartEntry_move S gap k s f d r i _ rfl

theorem printedPairOccurrence_countable {a : Ordinal.{u}} [Countable (Rank a)] :
    Countable (PrintedPairOccurrence a) := by
  let F : PrintedPairOccurrence a → (Bool × Rank a × ℕ) ⊕
      ((Bool × Rank a × ℕ) ⊕ (Bool × Rank a × Rank a × ℕ × ℕ))
    | .base s r _ i => .inl (s,r,i)
    | .path s r _ i => .inr (.inl (s,r,i))
    | .bit s q r _ i j => .inr (.inr (s,q,r,i,j))
  have hf : Injective F := by
    intro x y h
    cases x <;> cases y <;> simp [F] at h ⊢ <;> exact h
  exact hf.countable

theorem PairWindowSpec.ownedPairChart_polish {L : LadderSystem.{u}} {a : Ordinal.{u}}
    [Countable (Rank a)] (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    PolishSpace (P.OwnedPairChart S k) := by
  have : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
  have : Countable (range (P.occurrenceOwner S k)) :=
    (Set.countable_range (P.occurrenceOwner S k)).to_subtype
  have : PolishSpace Bool := by
    let f : Bool → ℕ := fun x => if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hinj : Injective f := by intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (hf.isClosedEmbedding hinj).polishSpace
  have : PolishSpace PrintedPairFibre := by constructor <;> infer_instance
  constructor <;> infer_instance

/-- The printed Baire regularity hypothesis suffices on the actual constrained
paired window, with no openness hypothesis on either projected raw diagram. -/
theorem PairWindowSpec.actualChart_agreementDichotomy {L : LadderSystem.{u}}
    {a : Ordinal.{u}} [Countable (Rank a)] (P : PairWindowSpec)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hB : ∀ (X : Type (u+1)) [TopologicalSpace X] [PolishSpace X]
      (l r : X → Diagram (printedDiagramSpec S)), Continuous l → Continuous r →
        BaireMeasurableSet {d | E (l d) (r d)}) :
    {d | E (P.chartDiagram S k false d) (P.chartDiagram S k true d)} ∈ residual (P.OwnedPairChart S k) ∨
      {d | ¬E (P.chartDiagram S k false d) (P.chartDiagram S k true d)} ∈ residual (P.OwnedPairChart S k) := by
  have := P.ownedPairChart_polish S k
  apply (P.ownedMotion S gap k).agreementDichotomy (printedDiagramSpec S)
    (P.chartDiagram S k false) (P.chartDiagram S k true) E hE hExt
  · intro f d
    rw [P.chartDiagram_move S gap k false f d,P.chartDiagram_move S gap k true f d]
    exact ⟨(P.rootReindex S k false f).prefixRelated _ _,(P.rootReindex S k true f).prefixRelated _ _⟩
  · exact hB (P.OwnedPairChart S k) _ _ (P.chartDiagram_continuous S k false)
      (P.chartDiagram_continuous S k true)

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

section ExactChart
variable {a : Ordinal.{u}}

abbrev PrintedPairOwner.Fibre : PrintedPairOwner a → Type
  | .base _ _ => ℕ → Bool
  | .path _ _ => ℕ → ℕ
  | .bit _ _ => Bool

instance (j : PrintedPairOwner a) : TopologicalSpace j.Fibre := by
  cases j <;> exact inferInstanceAs (TopologicalSpace _)

def PrintedPairOwner.active (j : PrintedPairOwner a) : PrintedPairFibre → j.Fibre :=
  match j with
  | .base _ _ => Prod.fst
  | .path _ _ => Prod.fst ∘ Prod.snd
  | .bit _ _ => Prod.snd ∘ Prod.snd

def PrintedPairOwner.fill (j : PrintedPairOwner a) : j.Fibre → PrintedPairFibre :=
  match j with
  | .base _ _ => fun v => (v,fun _ => 0,false)
  | .path _ _ => fun v => (fun _ => false,v,false)
  | .bit _ _ => fun v => (fun _ => false,fun _ => 0,v)

theorem PrintedPairOwner.active_fill (j : PrintedPairOwner a) (x : j.Fibre) :
    j.active (j.fill x) = x := by cases j <;> rfl

theorem PrintedPairOwner.active_openQuotientMap (j : PrintedPairOwner a) :
    IsOpenQuotientMap j.active := by
  refine ⟨fun x => ⟨j.fill x,j.active_fill x⟩,?_,?_⟩
  · cases j
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  · cases j
    · exact isOpenMap_fst
    · exact isOpenMap_fst.comp isOpenMap_snd
    · exact isOpenMap_snd.comp isOpenMap_snd

theorem PrintedPairOwner.fill_continuous (j : PrintedPairOwner a) : Continuous j.fill := by
  cases j
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
  · exact continuous_const.prodMk (continuous_const.prodMk continuous_id)

theorem PrintedPairOwner.fibrePolish (j : PrintedPairOwner a) : PolishSpace j.Fibre := by
  have : PolishSpace Bool := by
    let f : Bool → ℕ := fun x => if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hinj : Injective f := by intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (hf.isClosedEmbedding hinj).polishSpace
  cases j
  · exact inferInstanceAs (PolishSpace (ℕ → Bool))
  · exact inferInstanceAs (PolishSpace (ℕ → ℕ))
  · assumption

variable {L : LadderSystem.{u}}

abbrev PairWindowSpec.ExactPairChart (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) :=
  (j : range (P.occurrenceOwner S k)) → j.1.Fibre

def PairWindowSpec.exactChartRead (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (d : P.OwnedPairChart S k) :
    P.ExactPairChart S k := Pi.map (fun j => j.1.active) d

def PairWindowSpec.exactChartFill (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (d : P.ExactPairChart S k) :
    P.OwnedPairChart S k := Pi.map (fun j => j.1.fill) d

theorem PairWindowSpec.exactChartRead_openQuotientMap (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) :
    IsOpenQuotientMap (P.exactChartRead S k) :=
  IsOpenQuotientMap.piMap fun j => j.1.active_openQuotientMap

theorem PairWindowSpec.exactChartFill_continuous (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) :
    Continuous (P.exactChartFill S k) :=
  Continuous.piMap fun j => j.1.fill_continuous

def PairWindowSpec.exactChartDiagram (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) (d : P.ExactPairChart S k) : Diagram (printedDiagramSpec S) :=
  P.chartDiagram S k s (P.exactChartFill S k d)

theorem PairWindowSpec.exactChartDiagram_continuous (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) : Continuous (P.exactChartDiagram S k s) :=
  (P.chartDiagram_continuous S k s).comp (P.exactChartFill_continuous S k)

theorem PairWindowSpec.exactChart_readDiagram (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) (d : P.OwnedPairChart S k) :
    P.exactChartDiagram S k s (P.exactChartRead S k d) = P.chartDiagram S k s d := by
  have h (r : Rank a) (i : ℕ) (c : Shape r) :
      P.chartEntry S k (P.exactChartFill S k (P.exactChartRead S k d)) s r i c =
        P.chartEntry S k d s r i c := by
    cases c <;> rfl
  funext r i
  exact h r i _

theorem PairWindowSpec.exactPairChart_polish [Countable (Rank a)] (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) : PolishSpace (P.ExactPairChart S k) := by
  have : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
  have : Countable (range (P.occurrenceOwner S k)) :=
    (Set.countable_range (P.occurrenceOwner S k)).to_subtype
  have (j : range (P.occurrenceOwner S k)) : PolishSpace j.1.Fibre := j.1.fibrePolish
  constructor

end ExactChart

theorem residual_of_preimage_of_openQuotientMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [BaireSpace X] {g : X → Y} (hg : IsOpenQuotientMap g)
    {A : Set Y} (hB : BaireMeasurableSet A) (hA : g ⁻¹' A ∈ residual X) :
    A ∈ residual Y := by
  obtain ⟨U,hU,hAU⟩ := hB.residualEq_isOpen
  have h' := (tendsto_residual_of_isOpenMap hg.continuous hg.isOpenMap).eventually hAU.mem_iff
  have hh : g ⁻¹' U ∈ residual X := (h'.and hA).mono fun _ h => h.1.mp h.2
  have hUr := residual_of_dense_open hU
    (hg.dense_preimage_iff.mp (dense_of_mem_residual hh))
  exact (hAU.mem_iff.and hUr).mono fun _ h => h.1.mpr h.2

theorem PairWindowSpec.exactChart_agreementDichotomy {L : LadderSystem.{u}}
    {a : Ordinal.{u}} [Countable (Rank a)] (P : PairWindowSpec)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hB : ∀ (X : Type (u+1)) [TopologicalSpace X] [PolishSpace X]
      (l r : X → Diagram (printedDiagramSpec S)), Continuous l → Continuous r →
        BaireMeasurableSet {d | E (l d) (r d)}) :
    {d | E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)} ∈ residual (P.ExactPairChart S k) ∨
      {d | ¬E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)} ∈ residual (P.ExactPairChart S k) := by
  have := P.ownedPairChart_polish S k
  have := P.exactPairChart_polish S k
  let A := {d | E (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)}
  have hA : BaireMeasurableSet A := hB _ _ _ (P.exactChartDiagram_continuous S k false)
    (P.exactChartDiagram_continuous S k true)
  have ha : P.exactChartRead S k ⁻¹' A =
      {d | E (P.chartDiagram S k false d) (P.chartDiagram S k true d)} := by
    ext d
    simp only [A,mem_preimage,mem_setOf_eq,P.exactChart_readDiagram]
  have hb := P.actualChart_agreementDichotomy S gap k E hE hExt hB
  rw [←ha] at hb
  rcases hb with h | h
  · exact Or.inl (residual_of_preimage_of_openQuotientMap
      (P.exactChartRead_openQuotientMap S k) hA h)
  · have h' : P.exactChartRead S k ⁻¹' Aᶜ ∈ residual (P.OwnedPairChart S k) := by
      change (P.exactChartRead S k ⁻¹' A)ᶜ ∈ residual (P.OwnedPairChart S k)
      rw [ha]
      exact h
    exact Or.inr (residual_of_preimage_of_openQuotientMap
      (P.exactChartRead_openQuotientMap S k) hA.compl h')

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedWidthTwo_of_ladder_spacing {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (space : ∀ r s : Rank a, ∀ hr : IsSuccLimit r.1, ∀ hs : IsSuccLimit s.1, ∀ n m,
      (L.stages r.1 hr n).1 < (L.stages s.1 hs m).1 →
      (L.stages r.1 hr n).1 + 2 < (L.stages s.1 hs m).1) :
    PrintedWidthTwo (L:=L) a := by
  rintro r s ⟨⟨R,hR,n,eqR⟩⟩ ⟨⟨S,hS,m,eqS⟩⟩ hrs
  change (L.stages R.1 hR n).1 = r.1 at eqR
  change (L.stages S.1 hS m).1 = s.1 at eqS
  simpa only [eqR,eqS] using space R S hR hS n m (by simpa only [eqR,eqS] using hrs)

theorem PairWindowSpec.occurrenceOwner_prefix_base {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (h : r.1=0)
    (s t : Bool) (i : ℕ) (hl : r.1<k.1) :
    P.occurrenceOwner S k (.base s r h i) = P.occurrenceOwner S k (.base t r h i) := by
  simp [occurrenceOwner,vertexOwner,hl]

theorem PairWindowSpec.occurrenceOwner_prefix_path {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (h : IsSuccLimit r.1)
    (s t : Bool) (i : ℕ) (hl : r.1<k.1) :
    P.occurrenceOwner S k (.path s r h i) = P.occurrenceOwner S k (.path t r h i) := by
  simp [occurrenceOwner,vertexOwner,hl]

theorem printedPairEdgeMode_beforeSplit {a : Ordinal.{u}} {k q r : Rank a}
    (hr : r.1 ≤ k.1) (he : q.1+1=r.1) :
    printedPairEdgeMode k q r he = .ordinary := by
  have h1 : ¬r.1=k.1+1 := ne_of_lt (hr.trans_lt (lt_add_one _))
  have h2 : ¬r.1=k.1+2 := ne_of_lt (hr.trans_lt (by
    rw [←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one k.1).trans (lt_add_one (k.1+1))))
  simp [printedPairEdgeMode,h1,h2]

theorem PairWindowSpec.occurrenceOwner_prefix_bit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k q r : Rank a) (h : q.1+1=r.1)
    (s t : Bool) (i j : ℕ) (hl : r.1<k.1) :
    P.occurrenceOwner S k (.bit s q r h i j) = P.occurrenceOwner S k (.bit t q r h i j) := by
  have hq : q.1<k.1 := ((lt_add_one _).trans_eq h).trans hl
  simp [occurrenceOwner,printedPairEdgeMode_beforeSplit hl.le,bitOwner,vertexOwner,hl,hq]

theorem PairWindowSpec.chartDiagram_prefixData {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s t : Bool)
    (d : P.OwnedPairChart S k) (r : Rank a) (h : r.1<k.1) :
    P.chartDiagram S k s d r = P.chartDiagram S k t d r := by
  funext i
  have he (c : Shape r) :
      P.chartEntry S k d s r i c = P.chartEntry S k d t r i c := by
    cases c with
    | base hr =>
      exact congrArg (fun j : range (P.occurrenceOwner S k) => (d j).1)
        (Subtype.ext (P.occurrenceOwner_prefix_base S k r hr s t i h))
    | limit hr _ _ =>
      exact congrArg (fun j : range (P.occurrenceOwner S k) => (d j).2.1)
        (Subtype.ext (P.occurrenceOwner_prefix_path S k r hr s t i h))
    | successor q hr _ =>
      funext j
      exact congrArg (fun v : range (P.occurrenceOwner S k) => (d v).2.2)
        (Subtype.ext (P.occurrenceOwner_prefix_bit S k q.1 r hr s t i j h))
  exact he _

theorem PairWindowSpec.exactChartDiagram_prefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (s t : Bool) (d : P.ExactPairChart S k) :
    Prefix (printedDiagramSpec S) k.1 (P.exactChartDiagram S k s d) (P.exactChartDiagram S k t d) := by
  let D := printedDiagramSpec S
  let x := P.exactChartDiagram S k s d
  let y := P.exactChartDiagram S k t d
  have hs (r : Rank a) (h : r.1<k.1) : x r = y r :=
    P.chartDiagram_prefixData S k s t (P.exactChartFill S k d) r h
  intro r hr
  have e := vertexEq_dependsOnPrefix D x y x x r
    (fun _ _ => rfl) (fun p hp => (hs p (hp.trans_lt hr)).symm)
  constructor <;> intro i <;> exact ⟨i,(e i i).2
    ((readsFullVertex L hc D r).equivalence.refl (x,i))⟩

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem shape_at_base {a : Ordinal.{u}} {r : Rank a} (c : Shape r) (h : r.1=0) :
    c = .base h := by
  cases c with
  | base => rfl
  | successor p e _ =>
    exact False.elim (not_lt_zero (((lt_add_one p.1.1).trans_eq e).trans_eq h))
  | limit hl _ _ => exact False.elim (hl.ne_zero h)

theorem shape_at_successor {a : Ordinal.{u}} {q r : Rank a} (h : q.1+1=r.1) (c : Shape r) :
    ∃ (p : Option (ParentSpec r)) (hq : q.1<r.1), c = .successor ⟨q,hq⟩ h p := by
  have hq : q.1<r.1 := (lt_add_one q.1).trans_eq h
  cases c with
  | base h0 => exact False.elim (not_lt_zero (hq.trans_eq h0))
  | limit hl _ _ =>
    exact False.elim (hl.succ_ne q.1 (by simpa only [Order.succ_eq_add_one] using h))
  | successor q' h' p =>
    have e : q'.1=q := occurrencePredUnique h' h
    cases q' with
    | mk q' he =>
      change q'=q at e
      subst q'
      exact ⟨p,hq,rfl⟩

def occurrenceReadRaw {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) :
    (oc : PrintedPairOccurrence a) → (P.occurrenceOwner S k oc).Fibre
  | .base s r h i =>
    Eq.mp (congrArg Shape.Entry (shape_at_base ((printedDiagramSpec S).shape r) h)) (z s r i)
  | .path s r h i =>
    Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r h)) (z s r i)
  | .bit s _ r h i j =>
    let e := shape_at_successor h ((printedDiagramSpec S).shape r)
    (Eq.mp (congrArg Shape.Entry e.choose_spec.choose_spec) (z s r i) : ℕ → Bool) j

theorem occurrenceReadRaw_base {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S))
    (s : Bool) (r : Rank a) (h : r.1=0) (i : ℕ)
    (e : (printedDiagramSpec S).shape r = .base h) :
    occurrenceReadRaw P S k z (.base s r h i) = Eq.mp (congrArg Shape.Entry e) (z s r i) := rfl

theorem occurrenceReadRaw_path {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S))
    (s : Bool) (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ) (ladder : ℕ → Before r)
    (code : ∀ n, Word (n+1) ≃ ℕ) (e : (printedDiagramSpec S).shape r = .limit h ladder code) :
    occurrenceReadRaw P S k z (.path s r h i) = Eq.mp (congrArg Shape.Entry e) (z s r i) := by
  have ee := (scheduleShape_limit S r h).symm.trans e
  cases ee
  rfl

theorem occurrenceReadRaw_bit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S))
    (s : Bool) (r : Rank a) (q : Before r) (h : q.1.1+1=r.1) (i j : ℕ)
    (par : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r = .successor q h par) :
    occurrenceReadRaw P S k z (.bit s q.1 r h i j) =
      (Eq.mp (congrArg Shape.Entry e) (z s r i) : ℕ → Bool) j := by
  let H := shape_at_successor h ((printedDiagramSpec S).shape r)
  have E (c₁ c₂ : Shape r) (e₁ : (printedDiagramSpec S).shape r = c₁)
      (e₂ : (printedDiagramSpec S).shape r = c₂)
      (k₁ : c₁.Entry = (ℕ → Bool)) (k₂ : c₂.Entry = (ℕ → Bool)) :
      Eq.mp k₁ (Eq.mp (congrArg Shape.Entry e₁) (z s r i)) =
        Eq.mp k₂ (Eq.mp (congrArg Shape.Entry e₂) (z s r i)) := by
    subst c₁
    subst c₂
    rfl
  exact congrFun (E _ _ H.choose_spec.choose_spec e rfl rfl) j

def PairWindowSpec.PhysicalPairCompatible {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) : Prop :=
  ∀ x y : PrintedPairOccurrence a, ∀ e : P.occurrenceOwner S k x = P.occurrenceOwner S k y,
    Eq.mp (congrArg PrintedPairOwner.Fibre e) (occurrenceReadRaw P S k z x) =
      occurrenceReadRaw P S k z y

def PairWindowSpec.chartFromCompatible {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) : P.ExactPairChart S k :=
  fun j => Eq.mp (congrArg PrintedPairOwner.Fibre j.2.choose_spec)
    (occurrenceReadRaw P S k z j.2.choose)

theorem PairWindowSpec.chartFromCompatible_at {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (oc : PrintedPairOccurrence a) :
    P.chartFromCompatible S k z (P.chartKey S k oc) = occurrenceReadRaw P S k z oc :=
  hz _ _ (P.chartKey S k oc).2.choose_spec

theorem PairWindowSpec.chartFromCompatible_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (s : Bool) :
    P.exactChartDiagram S k s (P.chartFromCompatible S k z) = z s := by
  funext r i
  have E (c : Shape r) (e : (printedDiagramSpec S).shape r = c) :
      P.chartEntry S k (P.exactChartFill S k (P.chartFromCompatible S k z)) s r i c =
        Eq.mp (congrArg Shape.Entry e) (z s r i) := by
    cases c with
    | base h =>
      exact (P.chartFromCompatible_at S k z hz (.base s r h i)).trans
        (occurrenceReadRaw_base P S k z s r h i e)
    | limit h l codes =>
      exact (P.chartFromCompatible_at S k z hz (.path s r h i)).trans
        (occurrenceReadRaw_path P S k z s r h i l codes e)
    | successor q h p =>
      funext j
      exact (P.chartFromCompatible_at S k z hz (.bit s q.1 r h i j)).trans
        (occurrenceReadRaw_bit P S k z s r q h i j p e)
  exact E _ rfl

end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PairWindowSpec.rawReadout_on_chart {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (d : P.ExactPairChart S k) (oc : PrintedPairOccurrence a) :
    occurrenceReadRaw P S k (fun s => P.exactChartDiagram S k s d) oc =
      d (P.chartKey S k oc) := by
  let z (s : Bool) := P.exactChartDiagram S k s d
  have H (s : Bool) (r : Rank a) (i : ℕ) (c : Shape r) (e : (printedDiagramSpec S).shape r = c) :
      Eq.mp (congrArg Shape.Entry e) (z s r i) =
        P.chartEntry S k (P.exactChartFill S k d) s r i c := by
    subst c
    rfl
  change occurrenceReadRaw P S k z oc = _
  cases oc with
  | base s r h i =>
    let e := shape_at_base ((printedDiagramSpec S).shape r) h
    rw [occurrenceReadRaw_base P S k z s r h i e,H s r i _ e]
    rfl
  | path s r h i =>
    let e := scheduleShape_limit S r h
    rw [occurrenceReadRaw_path P S k z s r h i _ _ e,H s r i _ e]
    rfl
  | bit s q r h i j =>
    obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
    rw [occurrenceReadRaw_bit P S k z s r ⟨q,hq⟩ h i j p e,H s r i _ e]
    rfl

theorem PairWindowSpec.rawPairCompatible_of_chart {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (d : P.ExactPairChart S k) :
    P.PhysicalPairCompatible S k (fun s => P.exactChartDiagram S k s d) := by
  intro x y e
  rw [P.rawReadout_on_chart S k d x,P.rawReadout_on_chart S k d y]
  have he : P.chartKey S k x = P.chartKey S k y := Subtype.ext e
  have hq (i j : range (P.occurrenceOwner S k)) (h : i=j) :
      Eq.mp (congrArg PrintedPairOwner.Fibre (congrArg Subtype.val h)) (d i) = d j := by
    subst j
    rfl
  exact hq _ _ he

theorem PairWindowSpec.exactChartDiagram_injective {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    Injective (fun d : P.ExactPairChart S k => fun s => P.exactChartDiagram S k s d) := by
  intro x y h
  funext j
  obtain ⟨v,hv⟩ := j.2
  have hJ : j = P.chartKey S k v := Subtype.ext hv.symm
  subst j
  exact (P.rawReadout_on_chart S k x v).symm.trans
    ((congrArg (fun z => occurrenceReadRaw P S k z v) h).trans
      (P.rawReadout_on_chart S k y v))

/-- The unpadded chart parametrizes exactly the raw data satisfying the
literal constrained owner identifications, with one chart point per pair. -/
theorem PairWindowSpec.physicalPairCompatible_iff_unique_chart {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) :
    P.PhysicalPairCompatible S k z ↔
      ∃! d : P.ExactPairChart S k, (fun s => P.exactChartDiagram S k s d) = z := by
  constructor
  · intro hz
    refine ⟨P.chartFromCompatible S k z,funext (P.chartFromCompatible_reads S k z hz),?_⟩
    intro d hd
    apply P.exactChartDiagram_injective S k
    exact hd.trans (funext (P.chartFromCompatible_reads S k z hz)).symm
  · rintro ⟨d,rfl,_⟩
    exact P.rawPairCompatible_of_chart S k d

end
end InvariantsUniversality.Chapter4.Interval


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

/-- The readout of the (n)th digit only uses the permutation of a
single genuine rung and the (n+1) input digits. -/
def rankPermutationPath {a : Ordinal.{u}} {r : Rank a}
    (p : Rank a → ℕ ≃ ℕ) (ladder : ℕ → Before r)
    (code : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) (x : ℕ → ℕ) (n : ℕ) : ℕ :=
  (code n).symm (p (ladder n).1 (prefixRead n (code n) x)) (Fin.last n)

theorem rankPermutationPath_continuous {a : Ordinal.{u}} {r : Rank a}
    (p : Rank a → ℕ ≃ ℕ) (ladder : ℕ → Before r)
    (code : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) :
    Continuous (rankPermutationPath p ladder code) := by
  refine continuous_pi (fun n => ?_)
  let f := fun w : Fin (n+1) → ℕ =>
    (code n).symm (p (ladder n).1 (code n w)) (Fin.last n)
  exact (continuous_of_discreteTopology (f:=f)).comp
    (continuous_pi fun i => continuous_apply i.1)

theorem RawReindexing.path_eq_rankPermutationPath {a : Ordinal.{u}} {D : DiagramSpec a}
    (R : RawReindexing D) (r : Rank a) (hl) (ladder) (code)
    (e : D.shape r = .limit hl ladder code) (x : ℕ → ℕ) :
    R.paths r hl ladder code e x = rankPermutationPath R.perm ladder code x := by
  funext n
  have he := congrArg (fun j : ℕ => (code n).symm j (Fin.last n)) (R.path r hl ladder code e x n)
  simpa only [rankPermutationPath,prefixRead,Equiv.symm_apply_apply,Fin.val_last] using he

theorem rankPermutationPath_coherent_of_finite_agreement {a : Ordinal.{u}} {D : DiagramSpec a}
    (p : Rank a → ℕ ≃ ℕ)
    (h : ∀ r s : Rank a, ∀ i j : ℕ, ∃ R : RawReindexing D,
      R.perm r i = p r i ∧ R.perm s j = p s j)
    (r : Rank a) (hl) (ladder) (code) (e : D.shape r = .limit hl ladder code)
    (x : ℕ → ℕ) (n : ℕ) :
    prefixRead n (code n) (rankPermutationPath p ladder code x) =
      p (ladder n).1 (prefixRead n (code n) x) := by
  apply (code n).symm.injective
  simp only [prefixRead,Equiv.symm_apply_apply]
  funext j
  let m := j.1
  let u := prefixRead n (code n) x
  let v := prefixRead m (code m) x
  obtain ⟨R,hn,hm⟩ := h (ladder n).1 (ladder m).1 u v
  have hR := R.path r hl ladder code e x n
  have hr := congrArg (fun c : ℕ => (code n).symm c j) (hR.trans hn)
  simp only [prefixRead,Equiv.symm_apply_apply] at hr
  change (R.paths r hl ladder code e x) m = (code n).symm (p (ladder n).1 u) j at hr
  change rankPermutationPath p ladder code x m = (code n).symm (p (ladder n).1 u) j
  rw [←hr]
  have hv := congrArg (fun c : ℕ => (code m).symm c (Fin.last m)) (R.path r hl ladder code e x m)
  have hh : (R.paths r hl ladder code e x) m = (code m).symm (R.perm (ladder m).1 v) (Fin.last m) := by
    simpa only [v,prefixRead,Equiv.symm_apply_apply,Fin.val_last] using hv
  exact ((congrArg (fun k => (code m).symm k (Fin.last m)) hm).symm.trans hh.symm)

theorem rawInverse_agreement {a : Ordinal.{u}} {D : DiagramSpec a}
    (p : Rank a → ℕ ≃ ℕ)
    (h : ∀ r s : Rank a, ∀ i j : ℕ, ∃ R : RawReindexing D,
      R.perm r i = p r i ∧ R.perm s j = p s j) :
    ∀ r s : Rank a, ∀ i j : ℕ, ∃ R : RawReindexing D,
      R.perm r i = (p r).symm i ∧ R.perm s j = (p s).symm j := by
  intro r s i j
  obtain ⟨R,hr,hs⟩ := h r s ((p r).symm i) ((p s).symm j)
  refine ⟨R.inverse,?_ ,?_⟩
  · apply (R.perm r).injective
    change R.perm r ((R.perm r).symm i) = _
    rw [Equiv.apply_symm_apply,hr,Equiv.apply_symm_apply]
  · apply (R.perm s).injective
    change R.perm s ((R.perm s).symm j) = _
    rw [Equiv.apply_symm_apply,hs,Equiv.apply_symm_apply]

theorem rankPermutationPath_left_inverse {a : Ordinal.{u}} {D : DiagramSpec a}
    (p : Rank a → ℕ ≃ ℕ)
    (h : ∀ r s : Rank a, ∀ i j : ℕ, ∃ R : RawReindexing D,
      R.perm r i = p r i ∧ R.perm s j = p s j)
    (r : Rank a) (hl) (ladder) (code) (e : D.shape r = .limit hl ladder code) :
    LeftInverse (rankPermutationPath (fun r => (p r).symm) ladder code)
      (rankPermutationPath p ladder code) := by
  intro x
  funext n
  change (code n).symm ((p (ladder n).1).symm
    (prefixRead n (code n) (rankPermutationPath p ladder code x))) (Fin.last n) = x n
  rw [rankPermutationPath_coherent_of_finite_agreement p h r hl ladder code e,
    Equiv.symm_apply_apply,prefixRead,Equiv.symm_apply_apply]
  rfl

/-- A pointwise bidirectionally covering back-and-forth chain already
determines the actual printed raw reindex. Its branch maps are forced:
we do not extract a separate arbitrary or discontinuous path witness.
The two-point hypothesis is applied only to finite temporary
completions, never to completions passing the infinite dense tests. -/
def RawReindexing.ofTwoPointCompletions {a : Ordinal.{u}} {D : DiagramSpec a}
    (p : Rank a → ℕ ≃ ℕ)
    (h : ∀ r s : Rank a, ∀ i j : ℕ, ∃ R : RawReindexing D,
      R.perm r i = p r i ∧ R.perm s j = p s j) :
    RawReindexing D where
  perm := p
  paths r hl ladder code e :=
    ⟨⟨rankPermutationPath p ladder code,rankPermutationPath (fun r => (p r).symm) ladder code,
      rankPermutationPath_left_inverse p h r hl ladder code e,
      rankPermutationPath_left_inverse _ (rawInverse_agreement p h) r hl ladder code e⟩,
      rankPermutationPath_continuous p ladder code,
      rankPermutationPath_continuous (fun r => (p r).symm) ladder code⟩
  parent r p0 e i := by
    obtain ⟨R,hr,hs⟩ := h r p0.rank.1 i (p0.parent i)
    rw [←hr,←hs]
    exact R.parent r p0 e i
  path r hl ladder code e x n :=
    rankPermutationPath_coherent_of_finite_agreement p h r hl ladder code e x n

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.RawReindexing.ofTwoPointCompletions

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

/-- Once both projections are covered, the two lookup maps define a
literal permutation, not merely a partial injection with infinite
domain. Coverage is essential in the inverse direction. -/
def RawReindexing.ofPointwiseStable {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : ℕ → RawReindexing D) (p q : Rank a → ℕ → ℕ)
    (hp : ∀ r i, ∀ᶠ n in atTop, (F n).perm r i = p r i)
    (hq : ∀ r j, ∀ᶠ n in atTop, ((F n).perm r).symm j = q r j) :
    RawReindexing D := by
  have hl r i : q r (p r i) = i := by
    obtain ⟨n, hn, hm⟩ := ((hp r i).and (hq r (p r i))).exists
    rw [←hm,←hn,Equiv.symm_apply_apply]
  have hr r j : p r (q r j) = j := by
    obtain ⟨n, hn, hm⟩ := ((hq r j).and (hp r (q r j))).exists
    rw [←hm,←hn,Equiv.apply_symm_apply]
  exact RawReindexing.ofTwoPointCompletions (fun r => ⟨p r,q r,hl r,hr r⟩)
    (fun r s i j => by
      obtain ⟨n,hr,hs⟩ := ((hp r i).and (hp s j)).exists
      exact ⟨F n,hr,hs⟩)

theorem RawReindexing.ofPointwiseStable_perm {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : ℕ → RawReindexing D) (p q : Rank a → ℕ → ℕ)
    (hp : ∀ r i, ∀ᶠ n in atTop, (F n).perm r i = p r i)
    (hq : ∀ r j, ∀ᶠ n in atTop, ((F n).perm r).symm j = q r j) (r : Rank a) (i : ℕ) :
    (RawReindexing.ofPointwiseStable F p q hp hq).perm r i = p r i := rfl

theorem RawReindexing.ofPointwiseStable_symm {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : ℕ → RawReindexing D) (p q : Rank a → ℕ → ℕ)
    (hp : ∀ r i, ∀ᶠ n in atTop, (F n).perm r i = p r i)
    (hq : ∀ r j, ∀ᶠ n in atTop, ((F n).perm r).symm j = q r j) (r : Rank a) (j : ℕ) :
    ((RawReindexing.ofPointwiseStable F p q hp hq).perm r).symm j = q r j := rfl

theorem RawReindexing.read_reindexed_entry_tendsto {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : ℕ → RawReindexing D) (G : RawReindexing D)
    (h : ∀ r i, ∀ᶠ n in atTop, (F n).perm r i = G.perm r i)
    (r : Rank a) (s : Shape r) (e : D.shape r=s) (x : s.Entry) :
    Tendsto (fun n => (F n).entry r s e x) atTop (𝓝 (G.entry r s e x)) := by
  have hinv (r : Rank a) (i : ℕ) :
      ∀ᶠ n in atTop, ((F n).perm r).symm i = (G.perm r).symm i := by
    filter_upwards [h r ((G.perm r).symm i)] with n hn
    exact (F n).perm r |>.symm_apply_eq.mpr (hn.trans ((G.perm r).apply_symm_apply i)).symm
  cases s with
  | base h0 => exact tendsto_const_nhds
  | successor p hp par =>
    apply tendsto_pi_nhds.mpr (fun i => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv p.1 i] with n hn
    exact (congrArg x hn).symm
  | limit hl ladder code =>
    apply tendsto_pi_nhds.mpr (fun i => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h (ladder i).1 (prefixRead i (code i) x)] with n hn
    change (G.paths r hl ladder code e x) i = ((F n).paths r hl ladder code e x) i
    rw [G.path_eq_rankPermutationPath r hl ladder code e x,
      (F n).path_eq_rankPermutationPath r hl ladder code e x]
    simp only [rankPermutationPath,hn]

/-- Complete finite matches whose forward and reverse values stabilize
really converge on the raw diagrams, including every named path. -/
theorem RawReindexing.map_tendsto_of_stable {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : ℕ → RawReindexing D) (G : RawReindexing D)
    (h : ∀ r i, ∀ᶠ n in atTop, (F n).perm r i = G.perm r i)
    (x : Diagram D) : Tendsto (fun n => (F n).map x) atTop (𝓝 (G.map x)) := by
  refine tendsto_pi_nhds.mpr (fun r => tendsto_pi_nhds.mpr (fun i => ?_))
  have ee : ∀ᶠ n in atTop, ((F n).perm r).symm i = (G.perm r).symm i := by
    filter_upwards [h r ((G.perm r).symm i)] with n hn
    exact (F n).perm r |>.symm_apply_eq.mpr (hn.trans ((G.perm r).apply_symm_apply i)).symm
  refine (RawReindexing.read_reindexed_entry_tendsto F G h r (D.shape r) rfl
    (x r ((G.perm r).symm i))).congr' ?_
  filter_upwards [ee] with n hn
  change (F n).entry r (D.shape r) rfl (x r ((G.perm r).symm i)) =
    (F n).entry r (D.shape r) rfl (x r (((F n).perm r).symm i))
  rw [hn]

theorem RawReindexing.ofPointwiseStable_mem_closed {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : ℕ → RawReindexing D) (p q : Rank a → ℕ → ℕ)
    (hp : ∀ r i, ∀ᶠ n in atTop, (F n).perm r i = p r i)
    (hq : ∀ r j, ∀ᶠ n in atTop, ((F n).perm r).symm j = q r j)
    (x : Diagram D) (C : Set (Diagram D)) (hc : IsClosed C)
    (hm : ∀ᶠ n in atTop, (F n).map x∈C) :
    (RawReindexing.ofPointwiseStable F p q hp hq).map x∈C :=
  hc.mem_of_tendsto (RawReindexing.map_tendsto_of_stable F _ hp x) hm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.RawReindexing.ofPointwiseStable_mem_closed

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem natSwitch_preimage {X : Type v} {Y : Type w} (f : X → ℕ) (g : ℕ → X → Y) (U : Set Y) :
    (fun x => g (f x) x) ⁻¹' U = ⋃ n, (f ⁻¹' {n}) ∩ (g n ⁻¹' U) := by
  ext x
  simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
  constructor
  · exact fun h => ⟨f x,rfl,h⟩
  · rintro ⟨n,rfl,h⟩
    exact h

theorem continuous_natSwitch {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℕ} {g : ℕ → X → Y} (hf : Continuous f) (hg : ∀ n, Continuous (g n)) :
    Continuous (fun x => g (f x) x) := by
  refine continuous_def.mpr (fun U hU => ?_)
  rw [natSwitch_preimage]
  exact isOpen_iUnion (fun n => ((isOpen_discrete _).preimage hf).inter (hU.preimage (hg n)))

theorem measurable_natSwitch {X : Type v} {Y : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℕ} {g : ℕ → X → Y} (hf : Measurable f) (hg : ∀ n, Measurable (g n)) :
    Measurable (fun x => g (f x) x) := by
  intro U hU
  rw [natSwitch_preimage]
  exact MeasurableSet.iUnion (fun n => (hf (measurableSet_singleton _)).inter (hg n hU))

theorem RawReindexing.variable_entry_continuous {a : Ordinal.{u}} {D : DiagramSpec a}
    {X : Type v} [TopologicalSpace X] (R : X → RawReindexing D)
    (hp : ∀ r i, Continuous (fun x => (R x).perm r i))
    (hq : ∀ r i, Continuous (fun x => ((R x).perm r).symm i))
    (r : Rank a) (s : Shape r) (e : D.shape r=s) (z : X→s.Entry) (hz : Continuous z) :
    Continuous (fun x => (R x).entry r s e (z x)) := by
  cases s with
  | base => exact hz
  | successor p hp' pa =>
    exact continuous_pi (fun j => continuous_natSwitch (hq p.1 j)
      (fun k => (continuous_apply k).comp hz))
  | limit hl ladder code =>
    refine continuous_pi (fun n => ?_)
    have idz : Continuous (fun x => prefixRead n (code n) (z x)) :=
      (continuous_of_discreteTopology (f:=code n)).comp
        (continuous_pi fun i => (continuous_apply i.1).comp hz)
    have hdis : Continuous (fun k : ℕ => (code n).symm k (Fin.last n)) := continuous_of_discreteTopology
    convert hdis.comp (continuous_natSwitch idz (hp (ladder n).1)) using 1
    funext x
    exact congrFun ((R x).path_eq_rankPermutationPath r hl ladder code e (z x)) n

theorem RawReindexing.variable_entry_measurable {a : Ordinal.{u}} {D : DiagramSpec a}
    {X : Type v} [MeasurableSpace X] (R : X → RawReindexing D)
    (hp : ∀ r i, Measurable (fun x => (R x).perm r i))
    (hq : ∀ r i, Measurable (fun x => ((R x).perm r).symm i))
    (r : Rank a) (s : Shape r) (e : D.shape r=s) (z : X→s.Entry) (hz : Measurable z) :
    Measurable (fun x => (R x).entry r s e (z x)) := by
  cases s with
  | base => exact hz
  | successor p hp' pa =>
    exact measurable_pi_iff.mpr (fun j => measurable_natSwitch (hq p.1 j)
      (fun k => (measurable_pi_apply k).comp hz))
  | limit hl ladder code =>
    refine measurable_pi_iff.mpr (fun n => ?_)
    have idz : Measurable (fun x => prefixRead n (code n) (z x)) :=
      (prefixRead_measurable n (code n)).comp hz
    have hdis : Measurable (fun k : ℕ => (code n).symm k (Fin.last n)) := measurable_of_countable _
    convert hdis.comp (measurable_natSwitch idz (hp (ladder n).1)) using 1
    funext x
    exact congrFun ((R x).path_eq_rankPermutationPath r hl ladder code e (z x)) n

/-- No measurability of a choice of whole permutations or path maps is
assumed. The first finite certificate assigning each index suffices;
the displayed maps are read only at those discrete values. -/
theorem RawReindexing.variable_map_continuous {a : Ordinal.{u}} {D : DiagramSpec a}
    {X : Type v} [TopologicalSpace X] (R : X → RawReindexing D)
    (hp : ∀ r i, Continuous (fun x => (R x).perm r i))
    (hq : ∀ r i, Continuous (fun x => ((R x).perm r).symm i))
    (z : X → Diagram D) (hz : Continuous z) : Continuous (fun x => (R x).map (z x)) := by
  refine continuous_pi (fun r => continuous_pi (fun i => ?_))
  exact RawReindexing.variable_entry_continuous R hp hq r (D.shape r) rfl
    _ (continuous_natSwitch (g:=fun k x => z x r k) (hq r i) fun k =>
      (continuous_apply k).comp ((continuous_apply r).comp hz))

theorem RawReindexing.variable_map_measurable {a : Ordinal.{u}} {D : DiagramSpec a}
    {X : Type v} [MeasurableSpace X] (R : X → RawReindexing D)
    (hp : ∀ r i, Measurable (fun x => (R x).perm r i))
    (hq : ∀ r i, Measurable (fun x => ((R x).perm r).symm i))
    (z : X → Diagram D) (hz : Measurable z) : Measurable (fun x => (R x).map (z x)) := by
  refine measurable_pi_iff.mpr (fun r => measurable_pi_iff.mpr (fun i => ?_))
  exact RawReindexing.variable_entry_measurable R hp hq r (D.shape r) rfl
    _ (measurable_natSwitch (g:=fun k x => z x r k) (hq r i) fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply r).comp hz))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.RawReindexing.variable_map_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.RawReindexing.variable_map_continuous

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

/-- A certificate chain with exact indices in all ranks of the printed
raw diagram. Finite certificates are allowed to carry additional data;
only their matched index graphs enter the union. -/
structure RawMatchingChain {a : Ordinal.{u}} (D : DiagramSpec a) where
  matched : ℕ → Rank a → ℕ → ℕ → Prop
  mono : ∀ {n m}, n≤m → ∀ {r i j}, matched n r i j → matched m r i j
  completion : ∀ n, ∃ F : RawReindexing D, ∀ r i j, matched n r i j → F.perm r i=j
  sourceCovered : ∀ r i, ∃ n j, matched n r i j
  targetCovered : ∀ r j, ∃ n i, matched n r i j

def RawMatchingChain.partialCompletion {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (n : ℕ) : RawReindexing D := (A.completion n).choose

theorem RawMatchingChain.partialCompletion_matches {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) {n r i j} (h : A.matched n r i j) :
    (A.partialCompletion n).perm r i=j := (A.completion n).choose_spec r i j h

theorem RawMatchingChain.eventually_match {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) {n r i j} (h : A.matched n r i j) :
    ∀ᶠ m in atTop, (A.partialCompletion m).perm r i=j :=
  Filter.eventually_atTop.mpr ⟨n,fun _ hnm => A.partialCompletion_matches (A.mono hnm h)⟩

def RawMatchingChain.forward {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (r : Rank a) (i : ℕ) : ℕ := (A.sourceCovered r i).choose_spec.choose

def RawMatchingChain.backward {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (r : Rank a) (j : ℕ) : ℕ := (A.targetCovered r j).choose_spec.choose

theorem RawMatchingChain.forward_eventual {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (r : Rank a) (i : ℕ) :
    ∀ᶠ n in atTop, (A.partialCompletion n).perm r i = A.forward r i :=
  A.eventually_match (A.sourceCovered r i).choose_spec.choose_spec

theorem RawMatchingChain.backward_eventual {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (r : Rank a) (j : ℕ) :
    ∀ᶠ n in atTop, ((A.partialCompletion n).perm r).symm j = A.backward r j := by
  filter_upwards [A.eventually_match (A.targetCovered r j).choose_spec.choose_spec] with n h
  exact ((A.partialCompletion n).perm r).symm_apply_eq.mpr h.symm

def RawMatchingChain.finish {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) : RawReindexing D :=
  RawReindexing.ofPointwiseStable A.partialCompletion A.forward A.backward A.forward_eventual A.backward_eventual

theorem RawMatchingChain.finish_matches {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) {n r i j} (h : A.matched n r i j) : A.finish.perm r i = j := by
  obtain ⟨m,hf,hj⟩ := ((A.forward_eventual r i).and (A.eventually_match h)).exists
  exact hf.symm.trans hj

theorem RawMatchingChain.finish_perm_iff {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (r : Rank a) (i j : ℕ) :
    A.finish.perm r i = j ↔ ∃ n, A.matched n r i j := by
  constructor
  · intro h
    obtain ⟨n,k,hk⟩ := A.sourceCovered r i
    exact ⟨n,(h.symm.trans (A.finish_matches hk)).symm ▸ hk⟩
  · rintro ⟨n,h⟩
    exact A.finish_matches h

theorem RawMatchingChain.finish_symm_iff {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (r : Rank a) (i j : ℕ) :
    (A.finish.perm r).symm j = i ↔ ∃ n, A.matched n r i j :=
  (Equiv.symm_apply_eq (A.finish.perm r)).trans (eq_comm.trans (A.finish_perm_iff r i j))

theorem RawMatchingChain.finish_meets_certified_test {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (z : Diagram D) (C : Set (Diagram D)) 
    (h : ∃ n, ∀ R : RawReindexing D,
      (∀ r i j, A.matched n r i j → R.perm r i=j) → R.map z∈C) : A.finish.map z∈C := by
  obtain ⟨n,hn⟩ := h
  exact hn A.finish (fun _ _ _ hm => A.finish_matches hm)

theorem RawMatchingChain.family_continuous {X : Type v} [TopologicalSpace X]
    {a : Ordinal.{u}} {D : DiagramSpec a} (A : X→RawMatchingChain D) (z : X→Diagram D)
    (hz : Continuous z)
    (hOpen : ∀ n r i j, IsOpen {x | (A x).matched n r i j}) :
    Continuous (fun x => (A x).finish.map (z x)) := by
  refine RawReindexing.variable_map_continuous (fun x => (A x).finish) ?_ ?_ z hz
  · intro r i
    refine continuous_discrete_rng.mpr (fun j => ?_)
    change IsOpen {x | (A x).finish.perm r i=j}
    have e : {x | (A x).finish.perm r i=j} = ⋃ n, {x | (A x).matched n r i j} := by
      ext x
      simpa only [mem_iUnion,mem_ofPred_eq] using (A x).finish_perm_iff r i j
    rw [e]
    exact isOpen_iUnion fun n=>hOpen n r i j
  · intro r j
    refine continuous_discrete_rng.mpr (fun i => ?_)
    change IsOpen {x | ((A x).finish.perm r).symm j=i}
    have e : {x | ((A x).finish.perm r).symm j=i} = ⋃ n, {x | (A x).matched n r i j} := by
      ext x
      simpa only [mem_iUnion,mem_ofPred_eq] using (A x).finish_symm_iff r i j
    rw [e]
    exact isOpen_iUnion fun n=>hOpen n r i j

theorem RawMatchingChain.family_measurable {X : Type v} [MeasurableSpace X]
    {a : Ordinal.{u}} {D : DiagramSpec a} (A : X→RawMatchingChain D) (z : X→Diagram D)
    (hz : Measurable z)
    (hMeas : ∀ n r i j, MeasurableSet {x | (A x).matched n r i j}) :
    Measurable (fun x => (A x).finish.map (z x)) := by
  refine RawReindexing.variable_map_measurable (fun x => (A x).finish) ?_ ?_ z hz
  · intro r i
    refine measurable_to_countable' (fun j => ?_)
    change MeasurableSet {x | (A x).finish.perm r i=j}
    have e : {x | (A x).finish.perm r i=j} = ⋃ n, {x | (A x).matched n r i j} := by
      ext x
      simpa only [mem_iUnion,mem_ofPred_eq] using (A x).finish_perm_iff r i j
    rw [e]
    exact MeasurableSet.iUnion fun n=>hMeas n r i j
  · intro r j
    refine measurable_to_countable' (fun i => ?_)
    change MeasurableSet {x | ((A x).finish.perm r).symm j=i}
    have e : {x | ((A x).finish.perm r).symm j=i} = ⋃ n, {x | (A x).matched n r i j} := by
      ext x
      simpa only [mem_iUnion,mem_ofPred_eq] using (A x).finish_symm_iff r i j
    rw [e]
    exact MeasurableSet.iUnion fun n=>hMeas n r i j

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.RawMatchingChain.family_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.RawMatchingChain.family_continuous

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

section
variable {a : Ordinal.{u}}

theorem shapeEntry_cast_continuous {r : Rank a} {c c' : Shape r} (h : c=c') :
    Continuous (Eq.mp (congrArg Shape.Entry h)) := by
  subst c'
  exact continuous_id

theorem ownerFibre_cast_continuous {c c' : PrintedPairOwner a} (h : c=c') :
    Continuous (Eq.mp (congrArg PrintedPairOwner.Fibre h)) := by
  subst c'
  exact continuous_id

instance (u : PrintedPairOwner a) : T2Space u.Fibre := by
  cases u <;> exact inferInstanceAs (T2Space _)

variable {L : LadderSystem.{u}}

theorem occurrenceReadRaw_continuous (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (x : PrintedPairOccurrence a) :
    Continuous (fun z : Bool → Diagram (printedDiagramSpec S) => occurrenceReadRaw P S k z x) := by
  have H (s : Bool) (r : Rank a) (i : ℕ) :
      Continuous (fun z : Bool → Diagram (printedDiagramSpec S) => z s r i) :=
    (continuous_apply i).comp ((continuous_apply r).comp (continuous_apply s))
  cases x with
  | base s r h i => exact (shapeEntry_cast_continuous
      (shape_at_base ((printedDiagramSpec S).shape r) h)).comp (H s r i)
  | path s r h i => exact (shapeEntry_cast_continuous (scheduleShape_limit S r h)).comp (H s r i)
  | bit s q r h i j =>
    let e := shape_at_successor h ((printedDiagramSpec S).shape r)
    exact (continuous_apply j).comp ((shapeEntry_cast_continuous e.choose_spec.choose_spec).comp
      (H s r i))

theorem PairWindowSpec.chartFromCompatible_continuous (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) : Continuous (P.chartFromCompatible S k) :=
  continuous_pi fun j => (ownerFibre_cast_continuous j.2.choose_spec).comp
    (occurrenceReadRaw_continuous P S k j.2.choose)

theorem PairWindowSpec.physicalPairCompatible_isClosed (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) : IsClosed {z | P.PhysicalPairCompatible S k z} := by
  let U :=
    ⋂ x : PrintedPairOccurrence a, ⋂ y : PrintedPairOccurrence a,
      ⋂ e : P.occurrenceOwner S k x = P.occurrenceOwner S k y,
        {z | Eq.mp (congrArg PrintedPairOwner.Fibre e) (occurrenceReadRaw P S k z x) =
          occurrenceReadRaw P S k z y}
  have hU : {z | P.PhysicalPairCompatible S k z} = U := by
    ext z
    simp [U,PhysicalPairCompatible]
  rw [hU]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun e =>
    isClosed_eq ((ownerFibre_cast_continuous e).comp (occurrenceReadRaw_continuous P S k x))
      (occurrenceReadRaw_continuous P S k y)

/-- The actual chart is homeomorphic, with its exact product topology,
to the closed raw paired-diagram space of the prescribed physical
identifications. This is a two-diagram carrier statement, not
openness of projections from a three-diagram donor. -/
def PairWindowSpec.chartRawHomeomorph (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) : P.ExactPairChart S k ≃ₜ {z // P.PhysicalPairCompatible S k z} where
  toFun d := ⟨fun s => P.exactChartDiagram S k s d,P.rawPairCompatible_of_chart S k d⟩
  invFun z := P.chartFromCompatible S k z.1
  left_inv d := P.exactChartDiagram_injective S k <|
    funext (P.chartFromCompatible_reads S k _ (P.rawPairCompatible_of_chart S k d))
  right_inv z := Subtype.ext (funext (P.chartFromCompatible_reads S k z.1 z.2))
  continuous_toFun := (continuous_pi fun s => P.exactChartDiagram_continuous S k s).subtype_mk _
  continuous_invFun := (P.chartFromCompatible_continuous S k).comp continuous_subtype_val

end

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.chartRawHomeomorph
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.physicalPairCompatible_isClosed
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section


end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

structure FiniteIndexMatching where
  graph : Finset (ℕ × ℕ)
  forward_unique : ∀ a b c, (a,b)∈graph → (a,c)∈graph → b=c
  backward_unique : ∀ a b c, (a,c)∈graph → (b,c)∈graph → a=b

def FiniteIndexMatching.domain (M : FiniteIndexMatching) : Finset ℕ := M.graph.image Prod.fst
def FiniteIndexMatching.range (M : FiniteIndexMatching) : Finset ℕ := M.graph.image Prod.snd

theorem FiniteIndexMatching.hasRange (M : FiniteIndexMatching) (a : ↥M.domain) :
    ∃ b, (a.1,b)∈M.graph := by
  obtain ⟨⟨i,j⟩,hm,e⟩ := Finset.mem_image.mp a.2
  exact ⟨j,e ▸ hm⟩

def FiniteIndexMatching.baseMap (M : FiniteIndexMatching) (a : ↥M.domain) : ↥M.range :=
  ⟨(M.hasRange a).choose,Finset.mem_image.mpr ⟨(a.1,(M.hasRange a).choose),
    (M.hasRange a).choose_spec,rfl⟩⟩

theorem FiniteIndexMatching.baseMap_matches (M : FiniteIndexMatching) (a : ↥M.domain)
    (b : ℕ) (h : (a.1,b)∈M.graph) : (M.baseMap a).1=b :=
  M.forward_unique _ _ _ (M.hasRange a).choose_spec h

def FiniteIndexMatching.asEquiv (M : FiniteIndexMatching) : ↥M.domain ≃ ↥M.range :=
  Equiv.ofBijective M.baseMap ⟨by
    intro i j h
    apply Subtype.ext
    have e : (M.hasRange i).choose = (M.hasRange j).choose := congrArg Subtype.val h
    have hj : (j.1,(M.hasRange i).choose)∈M.graph := by rw [e]; exact (M.hasRange j).choose_spec
    exact M.backward_unique _ _ _ (M.hasRange i).choose_spec hj,
    by
    intro b
    obtain ⟨⟨i,j⟩,h,e⟩ := Finset.mem_image.mp b.2
    let a : ↥M.domain := ⟨i,Finset.mem_image.mpr ⟨(i,j),h,rfl⟩⟩
    exact ⟨a,Subtype.ext ((M.baseMap_matches a j h).trans e)⟩⟩

def FiniteIndexMatching.perm (M : FiniteIndexMatching) : ℕ ≃ ℕ := M.asEquiv.extendSubtype

theorem FiniteIndexMatching.perm_matches (M : FiniteIndexMatching)
    {i j : ℕ} (h : (i,j)∈M.graph) : M.perm i=j := by
  have hi : i∈M.domain := Finset.mem_image.mpr ⟨(i,j),h,rfl⟩
  rw [FiniteIndexMatching.perm,Equiv.extendSubtype_apply_of_mem _ _ hi]
  exact M.baseMap_matches ⟨i,hi⟩ j h

structure FiniteAddressMatching where
  graph : ∀ n, Finset (Word n × Word n)
  forward_unique : ∀ n a b c, (a,b)∈graph n → (a,c)∈graph n → b=c
  backward_unique : ∀ n a b c, (a,c)∈graph n → (b,c)∈graph n → a=b
  down : ∀ n a b, (a,b)∈graph (n+1) →
    ((wordSplit n a).1,(wordSplit n b).1)∈graph n

def FiniteAddressMatching.childPairs (M : FiniteAddressMatching) (n : ℕ) (p : Word n) :
    Finset (ℕ × ℕ) :=
  ((M.graph (n+1)).filter (fun x => (wordSplit n x.1).1=p)).image
    (fun x => ((wordSplit n x.1).2,(wordSplit n x.2).2))

theorem FiniteAddressMatching.childPairs_iff (M : FiniteAddressMatching) (n : ℕ) (p : Word n)
    (i j : ℕ) :
    (i,j)∈M.childPairs n p ↔
      ∃ q : Word n, ((wordSplit n).symm (p,i),(wordSplit n).symm (q,j))∈M.graph (n+1) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,he⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    change (wordSplit n a).1=p at hp
    change (wordSplit n a).2=i at hi
    change (wordSplit n b).2=j at hj
    exact ⟨(wordSplit n b).1,by
      rw [←hp,←hi,←hj]
      simpa only [Prod.eta,Equiv.symm_apply_apply] using hm⟩
  · rintro ⟨q,h⟩
    apply Finset.mem_image.mpr
    refine ⟨((wordSplit n).symm (p,i),(wordSplit n).symm (q,j)),Finset.mem_filter.mpr ⟨h,?_⟩,?_⟩
    · simp only [Equiv.apply_symm_apply]
    · simp only [Equiv.apply_symm_apply]

def FiniteAddressMatching.childMatching (M : FiniteAddressMatching) (n : ℕ) (p : Word n) :
    FiniteIndexMatching where
  graph := M.childPairs n p
  forward_unique i j k hj hk := by
    obtain ⟨q,hq⟩ := (M.childPairs_iff n p i j).mp hj
    obtain ⟨r,hr⟩ := (M.childPairs_iff n p i k).mp hk
    have H := M.forward_unique (n+1) _ _ _ hq hr
    exact congrArg Prod.snd ((wordSplit n).symm.injective H)
  backward_unique i j k hi hj := by
    obtain ⟨q,hq⟩ := (M.childPairs_iff n p i k).mp hi
    obtain ⟨r,hr⟩ := (M.childPairs_iff n p j k).mp hj
    have hp : (p,q)∈M.graph n := by simpa only [Equiv.apply_symm_apply] using M.down n _ _ hq
    have hs : (p,r)∈M.graph n := by simpa only [Equiv.apply_symm_apply] using M.down n _ _ hr
    have H : q=r := M.forward_unique n p q r hp hs
    subst r
    exact congrArg Prod.snd ((wordSplit n).symm.injective (M.backward_unique (n+1) _ _ _ hq hr))

def FiniteAddressMatching.warp (M : FiniteAddressMatching) (n : ℕ) (p : Word n) : ℕ ≃ ℕ :=
  (M.childMatching n p).perm

theorem FiniteAddressMatching.wordWarp_matches (M : FiniteAddressMatching)
    (n : ℕ) (p q : Word n) (h : (p,q)∈M.graph n) : wordWarp M.warp n p=q := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let p' := (wordSplit n p).1
    let i := (wordSplit n p).2
    let q' := (wordSplit n q).1
    let j := (wordSplit n q).2
    have hp : (wordSplit n).symm (p',i)=p := (wordSplit n).symm_apply_apply p
    have hq : (wordSplit n).symm (q',j)=q := (wordSplit n).symm_apply_apply q
    have hc : (i,j)∈(M.childMatching n p').graph := (M.childPairs_iff n p' i j).mpr
      ⟨q',by rw [hp,hq]; exact h⟩
    have hd : M.warp n p' i=j := (M.childMatching n p').perm_matches hc
    have hf : wordWarp M.warp n p'=q' := ih p' q' (M.down n p q h)
    rw [←hp]
    change wordWarp M.warp (n+1) (Fin.snoc p' i) = q
    rw [wordWarp_snoc,hf,hd]
    exact hq

/-- The data-free completion line of printed Lemma 4.1.2 for a single
tower: every finite ancestor-closed matching of the actual named words,
plus arbitrary finite matchings on the free rosters, extends to one
literal whole-diagram reindex. -/
theorem exists_printed_raw_reindex_of_finite_matchings {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (T : Rank a → FiniteAddressMatching) (U : Rank a → FiniteIndexMatching) :
    ∃ R : RawReindexing (printedDiagramSpec S),
      (∀ r, ¬Nonempty (Occurrence L r) → ∀ i j,
        (i,j)∈(U r).graph → R.perm r i=j) ∧
      (∀ (r : Rank a) (o : Occurrence L r) (p q : Word (o.index+1)),
        (p,q)∈(T o.limit).graph (o.index+1) →
        R.perm r (S.words o.limit o.index p)=S.words o.limit o.index q) := by
  let g := fun r => (T r).warp
  refine ⟨freePrintedReindexing (S:=S) g (fun r => (U r).perm),?_,?_⟩
  · intro r hr i j h
    change freeWarpIndex (S:=S) g (fun r => (U r).perm) r i=j
    rw [freeWarpIndex,dite_eq_right hr]
    exact (U r).perm_matches h
  · intro r o p q h
    change freeWarpIndex (S:=S) g (fun r => (U r).perm) r (S.words o.limit o.index p) =
      S.words o.limit o.index q
    rw [freeWarpIndex_occurrence _ _ o]
    change S.words o.limit o.index
       (wordWarp (T o.limit).warp (o.index+1) ((S.words o.limit o.index).symm
         (S.words o.limit o.index p))) = _
    rw [Equiv.symm_apply_apply,(T o.limit).wordWarp_matches _ p q h]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.exists_printed_raw_reindex_of_finite_matchings

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def typedSplitChildPermutation (b : Bool) (C M : FiniteIndexMatching) : Equiv.Perm (SplitChildDigit b) where
  toFun x := ⟨Sum.map C.perm M.perm x.1,by rcases x with ⟨x,h⟩; cases x <;> exact h⟩
  invFun x := ⟨Sum.map C.perm.symm M.perm.symm x.1,by rcases x with ⟨x,h⟩; cases x <;> exact h⟩
  left_inv := by rintro ⟨x,h⟩; apply Subtype.ext; cases x <;> simp
  right_inv := by rintro ⟨x,h⟩; apply Subtype.ext; cases x <;> simp

theorem typedSplitChildPermutation_common (b : Bool) (C M : FiniteIndexMatching) (i j : ℕ)
    (h : (i,j)∈C.graph) :
    typedSplitChildPermutation b C M ⟨Sum.inl i,trivial⟩ = ⟨Sum.inl j,trivial⟩ := by
  apply Subtype.ext
  change Sum.inl (C.perm i) = Sum.inl j
  rw [C.perm_matches h]

theorem typedSplitChildPermutation_private (C M : FiniteIndexMatching) (i j : ℕ)
    (h : (i,j)∈M.graph) :
    typedSplitChildPermutation true C M ⟨Sum.inr i,rfl⟩ = ⟨Sum.inr j,rfl⟩ := by
  apply Subtype.ext
  change Sum.inr (M.perm i) = Sum.inr j
  rw [M.perm_matches h]

def typedClassMemberPermutation
    (k : SplitClassKind) (sing : Bool → Bool) (s : Bool) (h : k.incident s = true)
    (M : FiniteIndexMatching) : Equiv.Perm (printedMemberOnSide k sing s) :=
  if hh : sing s = true then Equiv.refl _ else
    let e : ℕ ≃ printedMemberOnSide k sing s := Equiv.cast (by simp [printedMemberOnSide,h,hh])
    e.symm.trans (M.perm.trans e)

def classMemberRaw (k : SplitClassKind) (sing : Bool → Bool) (s : Bool)
    (h : k.incident s = true) (hp : sing s = false) : ℕ ≃ printedMemberOnSide k sing s :=
  Equiv.cast (by simp [printedMemberOnSide,h,hp])

theorem typedClassMemberPermutation_matches (k : SplitClassKind) (sing : Bool → Bool) (s : Bool)
    (h : k.incident s = true) (hp : sing s = false) (M : FiniteIndexMatching) {i j : ℕ}
    (hm : (i,j)∈M.graph) :
    typedClassMemberPermutation k sing s h M (classMemberRaw k sing s h hp i) =
      classMemberRaw k sing s h hp j := by
  have hh : ¬sing s = true := by simp [hp]
  rw [typedClassMemberPermutation,dite_eq_right hh]
  change classMemberRaw k sing s h hp (M.perm ((classMemberRaw k sing s h hp).symm
    (classMemberRaw k sing s h hp i))) = _
  rw [Equiv.symm_apply_apply,M.perm_matches hm]

/-- The class graph is shared by both sides, whereas the member graph
is specific to a side and a source class. This is the data-free type
restriction including a forced singleton on a nonprivate side. -/
def typedFibrePermutation {B : Type} (f : ℕ ≃ ℕ) (g : ℕ → Equiv.Perm B) :
    Equiv.Perm (ℕ × B) where
  toFun x := (f x.1,g x.1 x.2)
  invFun y := (f.symm y.1,(g (f.symm y.1)).symm y.2)
  left_inv := by rintro ⟨x,z⟩; simp
  right_inv := by rintro ⟨y,z⟩; simp

def typedClassChildPermutation (o : SplitClassKind → Prop) (sing : Bool → Bool) (s : Bool)
    (K : SplitClassKind → FiniteIndexMatching)
    (M : SplitClassKind → ℕ → FiniteIndexMatching) :
    Equiv.Perm (FirstSuccessorChildDigit o sing s) :=
  Equiv.sigmaCongrRight (fun k => typedFibrePermutation ((K k.1).perm)
    (fun n => typedClassMemberPermutation k.1 sing s k.2.2 (M k.1 n)))

theorem typedClassChildPermutation_tracks_class (o : SplitClassKind → Prop)
    (sing : Bool → Bool) (s : Bool) (K : SplitClassKind → FiniteIndexMatching)
    (M : SplitClassKind → ℕ → FiniteIndexMatching) (z : FirstSuccessorChildDigit o sing s) :
    firstSuccessorClassOwner (typedClassChildPermutation o sing s K M z) =
      (z.1.1,(K z.1.1).perm z.2.1) := rfl

theorem typedClassChildPermutation_tracks_forcedSingleton (o : SplitClassKind → Prop)
    (sing : Bool → Bool) (s : Bool) (K : SplitClassKind → FiniteIndexMatching)
    (M : SplitClassKind → ℕ → FiniteIndexMatching) (k : ActiveClassKind o s)
    (n m : ℕ) (hs : sing s = true) (h : (n,m)∈(K k.1).graph)
    (z : printedMemberOnSide k.1 sing s) :
    typedClassChildPermutation o sing s K M ⟨k,n,z⟩ = ⟨k,m,z⟩ := by
  change (⟨k,(K k.1).perm n,typedClassMemberPermutation k.1 sing s k.2.2 (M k.1 n) z⟩ :
    FirstSuccessorChildDigit o sing s) = ⟨k,m,z⟩
  rw [(K k.1).perm_matches h,typedClassMemberPermutation,dite_eq_left hs]
  rfl

theorem typedClassChildPermutation_tracks_member (o : SplitClassKind → Prop)
    (sing : Bool → Bool) (s : Bool) (K : SplitClassKind → FiniteIndexMatching)
    (M : SplitClassKind → ℕ → FiniteIndexMatching) (k : ActiveClassKind o s)
    (n m i j : ℕ) (hp : sing s = false) (hk : (n,m)∈(K k.1).graph)
    (hm : (i,j)∈(M k.1 n).graph) :
    typedClassChildPermutation o sing s K M ⟨k,n,classMemberRaw k.1 sing s k.2.2 hp i⟩ =
      ⟨k,m,classMemberRaw k.1 sing s k.2.2 hp j⟩ := by
  change (⟨k,(K k.1).perm n,typedClassMemberPermutation k.1 sing s k.2.2 (M k.1 n)
    (classMemberRaw k.1 sing s k.2.2 hp i)⟩ : FirstSuccessorChildDigit o sing s) =
    ⟨k,m,classMemberRaw k.1 sing s k.2.2 hp j⟩
  rw [(K k.1).perm_matches hk,typedClassMemberPermutation_matches _ _ _ _ hp _ hm]

def typedExtraChildPermutation (K : FiniteIndexMatching) (M : ℕ→FiniteIndexMatching) :
    Equiv.Perm (ℕ × ℕ) := warpPair K.perm (fun k => (M k).perm)

theorem typedExtraChildPermutation_tracks (K : FiniteIndexMatching) (M : ℕ→FiniteIndexMatching)
    (k l i j : ℕ) (hk : (k,l)∈K.graph) (hm : (i,j)∈(M k).graph) :
    typedExtraChildPermutation K M (k,i)=(l,j) := by
  change (K.perm k,(M k).perm i) = (l,j)
  rw [K.perm_matches hk,(M k).perm_matches hm]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.typedClassChildPermutation_tracks_forcedSingleton
#print axioms InvariantsUniversality.Chapter4.Interval.typedClassChildPermutation_tracks_member

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

def PairWindowSpec.normalizedOccurrenceRead {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S))
    (x : PrintedPairOccurrence a) : PrintedPairFibre :=
  (P.occurrenceOwner S k x).fill (occurrenceReadRaw P S k z x)

theorem PairWindowSpec.physicalPairCompatible_normalized {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) :
    P.PhysicalPairCompatible S k z ↔
      ∀ x y, P.occurrenceOwner S k x = P.occurrenceOwner S k y →
        P.normalizedOccurrenceRead S k z x = P.normalizedOccurrenceRead S k z y := by
  have e (u v : PrintedPairOwner a) (h : u=v) (x : u.Fibre) (y : v.Fibre) :
      Eq.mp (congrArg PrintedPairOwner.Fibre h) x = y ↔ u.fill x = v.fill y := by
    cases h
    change x=y ↔ u.fill x=u.fill y
    refine ⟨congrArg u.fill,fun h => ?_⟩
    simpa only [PrintedPairOwner.active_fill] using congrArg u.active h
  exact ⟨fun h x y hh => (e _ _ hh _ _).mp (h x y hh),
    fun h x y hh => (e _ _ hh _ _).mpr (h x y hh)⟩

def actualPairOccurrenceWarp {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (F : Bool→RawReindexing (printedDiagramSpec S)) : PrintedPairOccurrence a → PrintedPairFibre ≃ₜ PrintedPairFibre
  | .base .. | .bit .. => Homeomorph.refl _
  | .path s r h _ => (Homeomorph.refl _).prodCongr
      (((F s).paths r h (scheduleLadder L r h) (S.words r) (scheduleShape_limit S r h)).prodCongr
        (Homeomorph.refl _))

theorem RawReindexing.cast_map_entry {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (e : D.shape r=s) (x : Diagram D) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) (F.map x r (F.perm r i)) =
      F.entry r s e (Eq.mp (congrArg Shape.Entry e) (x r i)) := by
  subst s
  change F.map x r (F.perm r i) = F.entry r (D.shape r) rfl (x r i)
  simp only [RawReindexing.map,Equiv.symm_apply_apply]

theorem PairWindowSpec.normalizedOccurrenceRead_reindex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (F : Bool→RawReindexing (printedDiagramSpec S)) (x : PrintedPairOccurrence a) :
    P.normalizedOccurrenceRead S k (fun s => (F s).map (z s))
        (PrintedPairOccurrence.reindex (fun s => (F s).perm) x) =
      actualPairOccurrenceWarp S F x (P.normalizedOccurrenceRead S k z x) := by
  cases x with
  | base s r h i =>
    let e := shape_at_base ((printedDiagramSpec S).shape r) h
    change (occurrenceReadRaw P S k (fun s => (F s).map (z s)) (.base s r h ((F s).perm r i)),
      fun _ => 0,false) = (occurrenceReadRaw P S k z (.base s r h i),fun _ => 0,false)
    rw [occurrenceReadRaw_base P S k _ s r h _ e,occurrenceReadRaw_base P S k z s r h _ e,
      (F s).cast_map_entry r _ e]
    rfl
  | path s r h i =>
    let e := scheduleShape_limit S r h
    change (fun _=>false,occurrenceReadRaw P S k (fun s => (F s).map (z s)) (.path s r h ((F s).perm r i)),false) =
      (fun _=>false,(F s).paths r h _ _ e (occurrenceReadRaw P S k z (.path s r h i)),false)
    rw [occurrenceReadRaw_path P S k _ s r h _ _ _ e,occurrenceReadRaw_path P S k z s r h _ _ _ e,
      (F s).cast_map_entry r _ e]
    rfl
  | bit s q r h i j =>
    obtain ⟨par,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
    change (fun _=>false,fun _=>0,occurrenceReadRaw P S k (fun s => (F s).map (z s))
      (.bit s q r h ((F s).perm r i) ((F s).perm q j))) =
      (fun _=>false,fun _=>0,occurrenceReadRaw P S k z (.bit s q r h i j))
    rw [occurrenceReadRaw_bit P S k _ s r ⟨q,hq⟩ h _ _ par e,
      occurrenceReadRaw_bit P S k z s r ⟨q,hq⟩ h _ _ par e,
      (F s).cast_map_entry r _ e]
    change (fun _ : ℕ => false,fun _ : ℕ => 0,
      (Eq.mp (congrArg Shape.Entry e) (z s r i) : ℕ→Bool)
        ((F s).perm q |>.symm ((F s).perm q j))) = _
    rw [Equiv.symm_apply_apply]
    all_goals rfl

theorem PairWindowSpec.actualPairOccurrenceWarp_constant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (hPre : ∀ r : Rank a, r.1<k.1 → (F false).perm r = (F true).perm r)
    (x y : PrintedPairOccurrence a) (h : P.occurrenceOwner S k x = P.occurrenceOwner S k y) :
    actualPairOccurrenceWarp S F x = actualPairOccurrenceWarp S F y := by
  cases x <;> cases y <;> simp only [occurrenceOwner,reduceCtorEq,PrintedPairOwner.base.injEq,
    PrintedPairOwner.path.injEq,PrintedPairOwner.bit.injEq] at h
  · rfl
  · rename_i s r hl i t q hq j
    obtain ⟨e,he⟩ := h
    subst q
    have h' : hl = hq := Subsingleton.elim _ _
    subst hq
    by_cases hs : s=t
    · subst t
      rfl
    have hr : r.1≤k.1 := P.vertexOwner_rank_le_of_cross S k r s t i j hs he
    apply Homeomorph.ext
    intro z
    change (z.1,(F s).paths r hl _ _ _ z.2.1,z.2.2) =
      (z.1,(F t).paths r hl _ _ _ z.2.1,z.2.2)
    rw [(F s).path_eq_rankPermutationPath,(F t).path_eq_rankPermutationPath]
    apply congrArg (fun path : ℕ→ℕ => (z.1,path,z.2.2))
    funext n
    have hp := hPre (scheduleLadder L r hl n).1 ((scheduleLadder L r hl n).2.trans_le hr)
    cases s <;> cases t <;> simp_all [rankPermutationPath]
  · rfl

/-- This is the exact bridge from a typed pair index motion to its
chart action: preserve owner identifications, and agree on genuinely
shared lower address trees. Neither open raw projections nor a
same-path assumption beyond the shared rank is used. -/
theorem PairWindowSpec.rawPairCompatible_reindex_of_owners {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (hPre : ∀ r : Rank a, r.1<k.1 → (F false).perm r = (F true).perm r)
    (owner : ∀ x y,
      P.occurrenceOwner S k (PrintedPairOccurrence.reindex (fun s => (F s).perm) x) =
        P.occurrenceOwner S k (PrintedPairOccurrence.reindex (fun s => (F s).perm) y) →
          P.occurrenceOwner S k x = P.occurrenceOwner S k y)
    (z : Bool→Diagram (printedDiagramSpec S)) (h : P.PhysicalPairCompatible S k z) :
    P.PhysicalPairCompatible S k (fun s => (F s).map (z s)) := by
  refine (P.physicalPairCompatible_normalized S k _).mpr (fun x y hxy => ?_)
  obtain ⟨x,rfl⟩ := (PrintedPairOccurrence.reindex (fun s => (F s).perm)).surjective x
  obtain ⟨y,rfl⟩ := (PrintedPairOccurrence.reindex (fun s => (F s).perm)).surjective y
  have ho := owner x y hxy
  have hW := P.actualPairOccurrenceWarp_constant S k F hPre x y ho
  have hZ := (P.physicalPairCompatible_normalized S k z).mp h x y ho
  rw [P.normalizedOccurrenceRead_reindex S k z F x,P.normalizedOccurrenceRead_reindex S k z F y,hW,hZ]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.rawPairCompatible_reindex_of_owners

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The finite set of concrete comparisons a full raw motion must
respect. All of these use the printed typed slots and actual parent
indices, not abstract equalities of their semantic values. -/
structure PairWindowSpec.PhysicalPairMotion {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) where
  side : Bool → RawReindexing (printedDiagramSpec S)
  sharedPrefix : ∀ r : Rank a, r.1<k.1 → (side false).perm r = (side true).perm r
  vertex : ∀ r s t i j,
    P.vertexOwner S k r s ((side s).perm r i) = P.vertexOwner S k r t ((side t).perm r j) ↔
      P.vertexOwner S k r s i = P.vertexOwner S k r t j
  split : ∀ s j,
    P.splitCommonRaw S k s ((side s).perm k j) ↔ P.splitCommonRaw S k s j
  first : ∀ r (hr : r.1=k.1+1) s t i j,
    P.firstClassKey S k r hr s ((side s).perm r i) =
      P.firstClassKey S k r hr t ((side t).perm r j) ↔
        P.firstClassKey S k r hr s i = P.firstClassKey S k r hr t j
  twoSided : ∀ q (hq : q.1=k.1+1) s j,
    (P.classDigitRaw S k q hq s ((side s).perm q j)).1.1 = .twoSided ↔
      (P.classDigitRaw S k q hq s j).1.1 = .twoSided
  extra : ∀ r (hr : r.1=k.1+2) s (hs : P.extra s = true) i j,
    P.extraClassKey S k r hr s hs ((side s).perm r i) =
      P.extraClassKey S k r hr s hs ((side s).perm r j) ↔
        P.extraClassKey S k r hr s hs i = P.extraClassKey S k r hr s hs j

theorem PairWindowSpec.PhysicalPairMotion.bit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (F : P.PhysicalPairMotion S k) (q r : Rank a) (m : PrintedPairEdgeMode k q r)
    (s t : Bool) (i j u v : ℕ) :
    P.bitOwner S k q r m s ((F.side s).perm r i) ((F.side s).perm q j) =
      P.bitOwner S k q r m t ((F.side t).perm r u) ((F.side t).perm q v) ↔
    P.bitOwner S k q r m s i j = P.bitOwner S k q r m t u v := by
  cases m with
  | ordinary => simp [PairWindowSpec.bitOwner,F.vertex]
  | first h hq =>
    subst q
    have hL := F.split s j
    have hR := F.split t v
    by_cases hs : P.splitCommonRaw S k s j <;> by_cases ht : P.splitCommonRaw S k t v <;>
      simp [PairWindowSpec.bitOwner,F.vertex,F.first,hs,ht,hL,hR]
  | extra h hq =>
    have hL := F.twoSided q hq s j
    have hR := F.twoSided q hq t v
    by_cases hs : P.extra s = true ∧ (P.classDigitRaw S k q hq s j).1.1 = .twoSided
    <;> by_cases ht : P.extra t = true ∧ (P.classDigitRaw S k q hq t v).1.1 = .twoSided
    <;> simp [PairWindowSpec.bitOwner,hL,hR,hs,ht,F.vertex]
    by_cases he : s=t
    · subst t
      simp [F.extra,F.vertex]
    · simp [he]

theorem PairWindowSpec.PhysicalPairMotion.owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (F : P.PhysicalPairMotion S k) (x y : PrintedPairOccurrence a) :
    P.occurrenceOwner S k (PrintedPairOccurrence.reindex (fun s => (F.side s).perm) x) =
      P.occurrenceOwner S k (PrintedPairOccurrence.reindex (fun s => (F.side s).perm) y) ↔
    P.occurrenceOwner S k x = P.occurrenceOwner S k y := by
  cases x <;> cases y <;> simp only [PrintedPairOccurrence.reindex,Equiv.coe_fn_mk,
    PairWindowSpec.occurrenceOwner,reduceCtorEq,PrintedPairOwner.base.injEq,
    PrintedPairOwner.path.injEq,PrintedPairOwner.bit.injEq]
  · rename_i r _ _ _ r' _ _
    by_cases h : r=r'
    · subst r'
      simp [F.vertex]
    · simp [h]
  · rename_i r _ _ _ r' _ _
    by_cases h : r=r'
    · subst r'
      simp [F.vertex]
    · simp [h]
  · rename_i s q r h i j t q' r' h' u v
    by_cases e : r=r'
    · subst r'
      have eq : q=q' := occurrencePredUnique h h'
      subst q'
      simp [F.bit]
    · simp [e]

theorem PairWindowSpec.PhysicalPairMotion.keeps_chart {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (F : P.PhysicalPairMotion S k)
    (z : Bool→Diagram (printedDiagramSpec S)) (h : P.PhysicalPairCompatible S k z) :
    P.PhysicalPairCompatible S k (fun s => (F.side s).map (z s)) :=
  P.rawPairCompatible_reindex_of_owners S k F.side F.sharedPrefix
    (fun x y => (F.owner x y).mp) z h

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.keeps_chart

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedTreeParentCode {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (v : Rank a) : ∀ n, Word n → ℕ
  | 0,_ => 0
  | n+1,w => S.words v n w

def printedParentChildMoves {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (A : Rank a→ℕ→Equiv.Perm ℕ) (v : Rank a) (n : ℕ) (w : Word n) : Equiv.Perm ℕ :=
  if h : IsSuccLimit v.1 then
    A (scheduleLadder L v h n).1 (printedTreeParentCode S v n w)
  else Equiv.refl _

def parentwisePrintedReindex {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (A : Rank a→ℕ→Equiv.Perm ℕ) : RawReindexing (printedDiagramSpec S) :=
  freePrintedReindexing (S:=S) (printedParentChildMoves S A) (fun r => A r 0)

theorem wordWarp_last_digit (g : ∀ n, Word n → ℕ ≃ ℕ) (n : ℕ) (w : Word (n+1)) :
    wordWarp g (n+1) w (Fin.last n) = g n (Fin.init w) (w (Fin.last n)) := by
  conv_lhs => rw [←Fin.snoc_init_self w,wordWarp_snoc,Fin.snoc_last]

/-- Feed an arbitrary child permutation at each *actual source
parent*. Its action at the roster is provably the stated local move,
including parents that are themselves moved at earlier ranks. -/
theorem parentwisePrintedReindex_child {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (A : Rank a→ℕ→Equiv.Perm ℕ) (r : Rank a) (i : ℕ) :
    (scheduleNode S r).slot ((parentwisePrintedReindex S A).perm r i) =
      A r ((scheduleNode S r).physicalParentCode ((scheduleNode S r).parentSlot i))
        ((scheduleNode S r).slot i) := by
  change (scheduleNode S r).slot (freeWarpIndex (S:=S) (printedParentChildMoves S A)
    (fun r => A r 0) r i) = _
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o,scheduleNode_occurrence S o]
    obtain ⟨l,hl,n,hn⟩ := o
    have hr : (scheduleLadder L l hl n).1=r := Subtype.ext hn
    cases n with
    | zero =>
      simp only [occurrenceChart,NodeChart.slot,NodeChart.parentSlot,NodeChart.physicalParentCode,
        Function.Embedding.coeFn_mk,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [wordWarp_last_digit]
      simp only [printedParentChildMoves,dite_eq_left hl,hr]
      rfl
    | succ n =>
      simp only [occurrenceChart,NodeChart.slot,NodeChart.parentSlot,NodeChart.physicalParentCode,
        Function.Embedding.refl_apply,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [wordWarp_last_digit]
      simp only [printedParentChildMoves,dite_eq_left hl,hr]
      rfl
  · rw [freeWarpIndex,dite_eq_right he]
    have hN : scheduleNode S r = .plain := dite_eq_right he
    rw [hN]
    rfl

theorem wordWarp_congr_before {g g' : ∀ n, Word n → ℕ ≃ ℕ} (n : ℕ)
    (h : ∀ j<n, g j=g' j) : wordWarp g n = wordWarp g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordWarp,wordWarp,ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),h n (Nat.lt_succ_self n)]

theorem parentwisePrintedReindex_agrees_below {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    {A B : Rank a→ℕ→Equiv.Perm ℕ} (k : Rank a)
    (h : ∀ r : Rank a, r.1<k.1 → A r=B r)
    (r : Rank a) (hr : r.1<k.1) :
    (parentwisePrintedReindex S A).perm r = (parentwisePrintedReindex S B).perm r := by
  change freeWarpIndex (S:=S) (printedParentChildMoves S A) (fun s => A s 0) r =
    freeWarpIndex (S:=S) (printedParentChildMoves S B) (fun s => B s 0) r
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o,freeWarpIndex_occurrence _ _ o,freeLadderWarpIndex,freeLadderWarpIndex]
    apply congrArg (fun e : Word (o.index+1) ≃ Word (o.index+1) =>
      (S.words o.limit o.index).symm.trans (e.trans (S.words o.limit o.index)))
    apply wordWarp_congr_before
    intro j hj
    have hle : j≤o.index := Nat.le_of_lt_succ hj
    have hw₀ := (L.increasing _ o.isLimit).monotone hle
    have hw : (scheduleLadder L o.limit o.isLimit j).1.1 ≤ r.1 := by
      change (L.stages _ o.isLimit j).1 ≤ _
      rw [←o.atRank]
      exact hw₀
    funext w
    simp only [printedParentChildMoves,dite_eq_left o.isLimit,h _ (hw.trans_lt hr)]
  · rw [freeWarpIndex,dite_eq_right he,freeWarpIndex,dite_eq_right he,h r hr]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.parentwisePrintedReindex_child
#print axioms InvariantsUniversality.Chapter4.Interval.parentwisePrintedReindex_agrees_below

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem RawMatchingChain.any_completions_tendsto {a : Ordinal.{u}} {D : DiagramSpec a}
    (A : RawMatchingChain D) (F : ℕ → RawReindexing D)
    (hF : ∀ n r i j, A.matched n r i j → (F n).perm r i=j)
    (z : Diagram D) : Tendsto (fun n => (F n).map z) atTop (𝓝 (A.finish.map z)) := by
  apply RawReindexing.map_tendsto_of_stable
  intro r i
  obtain ⟨n,j,h⟩ := A.sourceCovered r i
  exact Filter.eventually_atTop.mpr ⟨n,fun m hn =>
    (hF m r i j (A.mono hn h)).trans (A.finish_matches h).symm⟩

def PairWindowSpec.legalPairStage {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S))
    (A : Bool→RawMatchingChain (printedDiagramSpec S)) (n : ℕ)
    (F : Bool→RawReindexing (printedDiagramSpec S)) : Prop :=
  (∀ s r i j, (A s).matched n r i j → (F s).perm r i=j) ∧
  P.PhysicalPairCompatible S k (fun s => (F s).map (z s))

/-- Passing to the limit of legal simultaneous finite completions keeps
the exact owner equalities on the physical pair. This is closure of a
carrier, not openness of a common-middle projection. -/
theorem PairWindowSpec.finished_pair_compatible {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (A : Bool→RawMatchingChain (printedDiagramSpec S))
    (h : ∀ n, ∃ F, P.legalPairStage S k z A n F) :
    P.PhysicalPairCompatible S k (fun s => (A s).finish.map (z s)) := by
  choose F hF using h
  have ht : Tendsto (fun n s => (F n s).map (z s)) atTop
      (𝓝 (fun s => (A s).finish.map (z s))) :=
    tendsto_pi_nhds.mpr (fun s => (A s).any_completions_tendsto (fun n => F n s)
      (fun n => (hF n).1 s) (z s))
  exact (P.physicalPairCompatible_isClosed S k).mem_of_tendsto ht
    (Filter.Eventually.of_forall fun n => (hF n).2)

theorem PairWindowSpec.finish_pair_certificate_tests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (A : Bool→RawMatchingChain (printedDiagramSpec S))
    (h : ∀ n, ∃ F, P.legalPairStage S k z A n F)
    (U : ℕ → Set (P.ExactPairChart S k))
    (tested : ∀ m, ∃ n, ∀ F, P.legalPairStage S k z A n F →
      P.chartFromCompatible S k (fun s => (F s).map (z s)) ∈ U m) :
    ∃ d : P.ExactPairChart S k,
      (∀ s, P.exactChartDiagram S k s d = (A s).finish.map (z s)) ∧
      (∀ m,d ∈ U m) := by
  let F := fun s => (A s).finish
  have hP := P.finished_pair_compatible S k z A h
  have hStage (n : ℕ) : P.legalPairStage S k z A n F :=
    ⟨fun s _ _ _ hm => (A s).finish_matches hm,hP⟩
  refine ⟨P.chartFromCompatible S k (fun s => (F s).map (z s)),
    P.chartFromCompatible_reads S k _ hP,fun m => ?_⟩
  obtain ⟨n,hn⟩ := tested m
  exact hn F (hStage n)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.finish_pair_certificate_tests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.raw_motion_parentKey_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (hPre : ∀ q : Rank a, q.1<k.1 → (F false).perm q = (F true).perm q)
    (hBelow : ∀ p : ParentSpec r, (scheduleNode S r).parent = some p → p.rank.1.1<k.1)
    (s t : Bool) (i j : ℕ) :
    (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r s ((F s).perm r i)).1 =
      (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r t ((F t).perm r j)).1 ↔
    (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r s i).1 =
      (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r t j).1 := by
  let N := scheduleNode S r
  simp only [actualPairRankPosition,NodeChart.pairPosition_parentSlot]
  change N.physicalParentCode (N.parentSlot ((F s).perm r i)) =
    N.physicalParentCode (N.parentSlot ((F t).perm r j)) ↔
    N.physicalParentCode (N.parentSlot i) = N.physicalParentCode (N.parentSlot j)
  cases hN : N with
  | plain => rfl
  | first _ => rfl
  | later n p code old =>
    let q : ParentSpec r := ⟨p,fun i => old (Fin.init (code.symm i))⟩
    have hq : (scheduleNode S r).parent = some q := by change N.parent = _; rw [hN]; rfl
    have hshape : parentSpec ((printedDiagramSpec S).shape r) = some q := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hq
    have h₀ := hBelow q hq
    change q.parent ((F s).perm r i) = q.parent ((F t).perm r j) ↔ q.parent i = q.parent j
    rw [(F s).parent r q hshape,(F t).parent r q hshape]
    have hes (e : Bool) : (F e).perm p.1=(F false).perm p.1 := by
      cases e <;> [rfl;exact (hPre p.1 h₀).symm]
    rw [hes s,hes t,Equiv.apply_eq_iff_eq]

structure TypedPairFinitePackets (a : Ordinal.{u}) where
  commonPrefix : Rank a→ℕ→FiniteIndexMatching
  commonSplit : ℕ→FiniteIndexMatching
  privateSplit : Bool→ℕ→FiniteIndexMatching
  firstClasses : ℕ→SplitClassKind→FiniteIndexMatching
  firstMembers : Bool→ℕ→SplitClassKind→ℕ→FiniteIndexMatching
  extraClasses : Bool→ℕ→FiniteIndexMatching
  extraMembers : Bool→ℕ→ℕ→FiniteIndexMatching
  ordinary : Bool→Rank a→ℕ→FiniteIndexMatching

def TypedPairFinitePackets.childPerm {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (parent : ℕ) :
    Equiv.Perm (P.childAt k r s).Digit :=
  if h₀ : r.1<k.1 then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s h₀))
    e.trans (((B.commonPrefix r parent).perm).trans e.symm)
  else if h₁ : r=k then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r s = .split (P.privatePart s) from by
      subst r; simp [PairWindowSpec.childAt]))
    e.trans ((typedSplitChildPermutation (P.privatePart s)
      (B.commonSplit parent) (B.privateSplit s parent)).trans e.symm)
  else if h₂ : r.1=k.1+1 then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))
    e.trans ((typedClassChildPermutation P.occurs (fun e=> !(P.privatePart e)) s
      (B.firstClasses parent) (B.firstMembers s parent)).trans e.symm)
  else if h₃ : r.1=k.1+2 ∧ P.extra s=true then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))
    e.trans ((typedExtraChildPermutation (B.extraClasses s parent) (B.extraMembers s parent)).trans e.symm)
  else
    let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r s=.plain from by
      have ne : r.1≠k.1 := fun e => h₁ (Subtype.ext e)
      simp [PairWindowSpec.childAt,ne,h₂,h₃]))
    e.trans ((B.ordinary s r parent).perm.trans e.symm)

def TypedPairFinitePackets.rawMove {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (P : PairWindowSpec) (k : Rank a) (s : Bool) (r : Rank a) (p : ℕ) : Equiv.Perm ℕ :=
  let e := (P.childAt k r s).numbering
  e.trans ((B.childPerm P k r s p).trans e.symm)

def TypedPairFinitePackets.installedReindex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) : RawReindexing (printedDiagramSpec S) :=
  parentwisePrintedReindex S (B.rawMove P k s)

theorem TypedPairFinitePackets.rawMove_prefix {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (P : PairWindowSpec) (k r : Rank a) (h : r.1<k.1) (p : ℕ) :
    B.rawMove P k false r p = B.rawMove P k true r p := by
  unfold rawMove childPerm
  simp only [dite_eq_left h]
  have aux (C : PairChildSpec) (h' : C = .plain) (M : Equiv.Perm ℕ) :
      let e := Equiv.cast (congrArg PairChildSpec.Digit h')
      C.numbering.trans ((e.trans (M.trans e.symm)).trans C.numbering.symm) =
        PairChildSpec.plain.numbering.trans (M.trans PairChildSpec.plain.numbering.symm) := by
    subst C
    rfl
  exact (aux _ (P.childAt_belowSplit k r false h) _).trans
    (aux _ (P.childAt_belowSplit k r true h) _).symm

theorem TypedPairFinitePackets.installedReindex_prefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (hr : r.1<k.1) :
    (B.installedReindex P S k false).perm r = (B.installedReindex P S k true).perm r :=
  parentwisePrintedReindex_agrees_below S k (fun r h=>funext (B.rawMove_prefix P k r h)) r hr

theorem TypedPairFinitePackets.installedReindex_child {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (s : Bool) (i : ℕ) :
    (actualPairRankPosition S P k r s ((B.installedReindex P S k s).perm r i)).2 =
      B.childPerm P k r s ((scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r s i).1)
        (actualPairRankPosition S P k r s i).2 := by
  simp only [actualPairRankPosition,NodeChart.pairPosition_slot,NodeChart.pairPosition_parentSlot,
    installedReindex,parentwisePrintedReindex_child,rawMove,Equiv.trans_apply,Equiv.apply_symm_apply]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installedReindex_child

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def pairRawParentKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ) : ℕ :=
  (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r s i).1

theorem equiv_apply_conjugate {X Y : Type} (e : X≃Y) (f : Equiv.Perm Y) (x : X) :
    e ((e.trans (f.trans e.symm)) x) = f (e x) := e.apply_symm_apply _

theorem TypedPairFinitePackets.split_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) (i : ℕ) :
    P.splitDigitRaw S k s ((B.installedReindex P S k s).perm k i) =
      typedSplitChildPermutation (P.privatePart s) (B.commonSplit (pairRawParentKey P S k k s i))
        (B.privateSplit s (pairRawParentKey P S k k s i)) (P.splitDigitRaw S k s i) := by
  unfold PairWindowSpec.splitDigitRaw
  rw [B.installedReindex_child]
  simp only [TypedPairFinitePackets.childPerm,dite_eq_right (lt_irrefl _),dite_eq_left (rfl : k=k),
    pairRawParentKey]
  exact equiv_apply_conjugate _ _ _

theorem TypedPairFinitePackets.first_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (s : Bool) (i : ℕ) :
    P.classDigitRaw S k r hr s ((B.installedReindex P S k s).perm r i) =
      typedClassChildPermutation P.occurs (fun e=> !(P.privatePart e)) s
        (B.firstClasses (pairRawParentKey P S k r s i)) (B.firstMembers s (pairRawParentKey P S k r s i))
        (P.classDigitRaw S k r hr s i) := by
  unfold PairWindowSpec.classDigitRaw
  rw [B.installedReindex_child]
  have h₀ : ¬r.1<k.1 := by rw [hr]; exact (lt_add_one _).not_gt
  have h₁ : r≠k := fun e=> (lt_add_one k.1).ne ((congrArg Subtype.val e.symm).trans hr)
  simp only [TypedPairFinitePackets.childPerm,dite_eq_right h₀,dite_eq_right h₁,dite_eq_left hr,
    pairRawParentKey]
  exact equiv_apply_conjugate _ _ _

theorem TypedPairFinitePackets.extra_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+2) (s : Bool) (hS : P.extra s=true) (i : ℕ) :
    P.extraDigitRaw S k r hr s hS ((B.installedReindex P S k s).perm r i) =
      typedExtraChildPermutation (B.extraClasses s (pairRawParentKey P S k r s i))
        (B.extraMembers s (pairRawParentKey P S k r s i)) (P.extraDigitRaw S k r hr s hS i) := by
  unfold PairWindowSpec.extraDigitRaw
  rw [B.installedReindex_child]
  have hBefore : k.1+1<r.1 := by rw [hr,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
  have hAfter : k.1<r.1 := (lt_add_one _).trans hBefore
  have h₀ : ¬r.1<k.1 := hAfter.not_gt
  have h₁ : r≠k := fun e=> hAfter.ne (congrArg Subtype.val e.symm)
  have h₂ : r.1≠k.1+1 := hBefore.ne.symm
  simp only [TypedPairFinitePackets.childPerm,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,
    dite_eq_left (And.intro hr hS),pairRawParentKey]
  exact equiv_apply_conjugate _ _ _

theorem parentedPermutation_pair_eq {X : Type} (f : ℕ→Equiv.Perm X)
    (p q p' q' : ℕ) (x y : X) (h : p'=q' ↔ p=q) :
    (p',f p x)=(q',f q y) ↔ (p,x)=(q,y) := by
  simp only [Prod.mk.injEq,h]
  constructor
  · rintro ⟨rfl,e⟩
    exact ⟨rfl,(f p).injective e⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

def typedFirstClassPerm (F : SplitClassKind→FiniteIndexMatching) :
    Equiv.Perm (SplitClassKind × ℕ) where
  toFun x := (x.1,(F x.1).perm x.2)
  invFun y := (y.1,(F y.1).perm.symm y.2)
  left_inv := by rintro ⟨k,i⟩; simp
  right_inv := by rintro ⟨k,i⟩; simp

theorem TypedPairFinitePackets.firstKey_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (hr : r.1=k.1+1) (s t : Bool) (i j : ℕ) :
    P.firstClassKey S k r hr s ((B.installedReindex P S k s).perm r i) =
      P.firstClassKey S k r hr t ((B.installedReindex P S k t).perm r j) ↔
    P.firstClassKey S k r hr s i = P.firstClassKey S k r hr t j := by
  have hp := P.raw_motion_parentKey_iff S k r (B.installedReindex P S k)
    (B.installedReindex_prefix P S k)
    (printedParent_below_window S gap k r (windowFirst_le_second k r hr)) s t i j
  unfold PairWindowSpec.firstClassKey
  rw [B.first_read,B.first_read,typedClassChildPermutation_tracks_class,typedClassChildPermutation_tracks_class]
  exact parentedPermutation_pair_eq (fun p => typedFirstClassPerm (B.firstClasses p)) _ _ _ _
    (firstSuccessorClassOwner (P.classDigitRaw S k r hr s i))
    (firstSuccessorClassOwner (P.classDigitRaw S k r hr t j)) hp

theorem TypedPairFinitePackets.extraKey_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (hr : r.1=k.1+2) (s : Bool) (hS : P.extra s=true)
    (i j : ℕ) :
    P.extraClassKey S k r hr s hS ((B.installedReindex P S k s).perm r i) =
      P.extraClassKey S k r hr s hS ((B.installedReindex P S k s).perm r j) ↔
    P.extraClassKey S k r hr s hS i = P.extraClassKey S k r hr s hS j := by
  have hp := P.raw_motion_parentKey_iff S k r (B.installedReindex P S k)
    (B.installedReindex_prefix P S k)
    (printedParent_below_window S gap k r hr.le) s s i j
  unfold PairWindowSpec.extraClassKey
  rw [B.extra_read,B.extra_read]
  exact parentedPermutation_pair_eq (fun p => (B.extraClasses s p).perm) _ _ _ _ _ _ hp

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.firstKey_iff

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem TypedPairFinitePackets.splitCommon_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (s : Bool) (i : ℕ) :
    P.splitCommonRaw S k s ((B.installedReindex P S k s).perm k i) ↔
      P.splitCommonRaw S k s i := by
  unfold PairWindowSpec.splitCommonRaw
  rw [B.split_read]
  change (∃ j : ℕ, Sum.map _ _ (P.splitDigitRaw S k s i).1 = (Sum.inl j : ℕ⊕ℕ)) ↔ _
  cases (P.splitDigitRaw S k s i).1 <;> simp

theorem TypedPairFinitePackets.splitCross_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k : Rank a) (i j : ℕ) :
    P.vertexOwner S k k false ((B.installedReindex P S k false).perm k i) =
      P.vertexOwner S k k true ((B.installedReindex P S k true).perm k j) ↔
    P.vertexOwner S k k false i = P.vertexOwner S k k true j := by
  let F := B.installedReindex P S k
  have hp := P.raw_motion_parentKey_iff S k k F (B.installedReindex_prefix P S k)
    (fun p _ => p.rank.2) false true i j
  simp only [P.vertexOwner_atSplit_cross,←(scheduleNode S k).physicalParentCode.injective.eq_iff,
    splitChildOwner_shared]
  rw [B.split_read,B.split_read]
  let p := pairRawParentKey P S k k false i
  let q := pairRawParentKey P S k k true j
  let p' := pairRawParentKey P S k k false ((F false).perm k i)
  let q' := pairRawParentKey P S k k true ((F true).perm k j)
  have hLocal : p'=q' ↔ p=q := hp
  let d := (P.splitDigitRaw S k false i).1
  let e := (P.splitDigitRaw S k true j).1
  change (p'=q' ∧ ∃ n : ℕ,
    Sum.map (B.commonSplit p).perm (B.privateSplit false p).perm d=(Sum.inl n : ℕ⊕ℕ) ∧
    Sum.map (B.commonSplit q).perm (B.privateSplit true q).perm e=(Sum.inl n : ℕ⊕ℕ)) ↔
    (p=q ∧ ∃ n : ℕ, d=(Sum.inl n : ℕ⊕ℕ) ∧ e=(Sum.inl n : ℕ⊕ℕ))
  cases d with
  | inr x => cases e <;> simp
  | inl x =>
    cases e with
    | inr y => simp
    | inl y =>
      have he := parentedPermutation_pair_eq (fun p => (B.commonSplit p).perm) p q p' q' x y hLocal
      simpa [Prod.mk.injEq,eq_comm] using he

theorem TypedPairFinitePackets.vertexKey_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (s t : Bool) (i j : ℕ) :
    P.vertexOwner S k r s ((B.installedReindex P S k s).perm r i) =
      P.vertexOwner S k r t ((B.installedReindex P S k t).perm r j) ↔
    P.vertexOwner S k r s i = P.vertexOwner S k r t j := by
  let F := B.installedReindex P S k
  have hsame (s : Bool) (i j : ℕ) :
      P.vertexOwner S k r s ((F s).perm r i) =
        P.vertexOwner S k r s ((F s).perm r j) ↔
      P.vertexOwner S k r s i = P.vertexOwner S k r s j := by
    simp only [(P.vertexOwner_injectiveOnSide S k r s).eq_iff,Equiv.apply_eq_iff_eq]
  have hcross (i j : ℕ) :
      P.vertexOwner S k r false ((F false).perm r i) =
        P.vertexOwner S k r true ((F true).perm r j) ↔
      P.vertexOwner S k r false i = P.vertexOwner S k r true j := by
    by_cases hr : r.1<k.1
    · change P.vertexOwner S k r false ((B.installedReindex P S k false).perm r i) =
          P.vertexOwner S k r true ((B.installedReindex P S k true).perm r j) ↔ _
      rw [B.installedReindex_prefix P S k r hr]
      simp [PairWindowSpec.vertexOwner,hr]
    · by_cases e : r=k
      · subst r
        exact B.splitCross_iff P S k i j
      · simp [PairWindowSpec.vertexOwner,hr,e]
  cases s <;> cases t
  · exact hsame false i j
  · exact hcross i j
  · rw [eq_comm (b:=P.vertexOwner S k r false ((B.installedReindex P S k false).perm r j)),
      eq_comm (b:=P.vertexOwner S k r false j)]
    exact hcross j i
  · exact hsame true i j

/-- The independent finite per-parent match packets determine actual
chart motions. Their type guards include cross-side shared vertices,
whole shared prefix trees, class kinds and confined extra classes. -/
def TypedPairFinitePackets.installedMotion {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) :
    P.PhysicalPairMotion S k where
  side := B.installedReindex P S k
  sharedPrefix := B.installedReindex_prefix P S k
  vertex := B.vertexKey_iff P S k
  split := B.splitCommon_iff P S k
  first := B.firstKey_iff P S gap k
  twoSided q hq s j := by
    rw [B.first_read]
    rfl
  extra := B.extraKey_iff P S gap k

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installedMotion

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem TypedPairFinitePackets.installedReindex_matches_rosters {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (G : Bool→Rank a→ℕ→ℕ→Prop)
    (hAncestor : ∀ s r i j, G s r i j →
      ∀ p : ParentSpec r, (scheduleNode S r).parent=some p → G s p.rank.1 (p.parent i) (p.parent j))
    (hChild : ∀ s r i j, G s r i j →
      B.childPerm P k r s (pairRawParentKey P S k r s i) (actualPairRankPosition S P k r s i).2 =
        (actualPairRankPosition S P k r s j).2) :
    ∀ s r i j, G s r i j → (B.installedReindex P S k s).perm r i=j := by
  intro s
  have wf : WellFounded (fun r q : Rank a => r.1<q.1) :=
    InvImage.wf Subtype.val (wellFounded_lt (α:=Ordinal.{u}))
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro i j hm
    let N := scheduleNode S r
    let F := B.installedReindex P S k s
    apply (actualPairRankPosition S P k r s).injective
    refine Prod.ext ?_ ((B.installedReindex_child P S k r s i).trans (hChild s r i j hm))
    apply N.physicalParentCode.injective
    show pairRawParentKey P S k r s (F.perm r i) = pairRawParentKey P S k r s j
    cases hN : (scheduleNode S r).parent with
    | none =>
      have same (C : NodeChart r) (he : C.parent=none) (i j : ℕ) : C.parentSlot i=C.parentSlot j := by
        cases C <;> simp_all [NodeChart.parent,NodeChart.parentSlot] <;> rfl
      unfold pairRawParentKey
      exact congrArg (scheduleNode S r).physicalParentCode
        ((NodeChart.pairPosition_parentSlot _ _ _).trans
          ((same (scheduleNode S r) hN _ _).trans
            (NodeChart.pairPosition_parentSlot _ _ _).symm))
    | some p =>
      have hshape : parentSpec ((printedDiagramSpec S).shape r)=some p := by
        rw [(printedDiagramAddressData S).nodeParent]
        exact hN
      unfold pairRawParentKey
      rw [actualPairRankPosition_parent S P k r s p hshape,
        actualPairRankPosition_parent S P k r s p hshape,
        F.parent r p hshape,
        ih p.rank.1 p.rank.2 _ _ (hAncestor s r i j hm p hN)]

/-- A covered finite paired roster certificate can be completed by one
motion on each raw diagram which preserves precisely the legal
pair-owner equalities, including actual address parents. -/
theorem TypedPairFinitePackets.exists_chart_motion_matching {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (G : Bool→Rank a→ℕ→ℕ→Prop)
    (hAncestor : ∀ s r i j, G s r i j →
      ∀ p : ParentSpec r, (scheduleNode S r).parent=some p → G s p.rank.1 (p.parent i) (p.parent j))
    (hChild : ∀ s r i j, G s r i j →
      B.childPerm P k r s (pairRawParentKey P S k r s i) (actualPairRankPosition S P k r s i).2 =
        (actualPairRankPosition S P k r s j).2)
    (z : Bool→Diagram (printedDiagramSpec S)) (hZ : P.PhysicalPairCompatible S k z) :
    ∃ F : Bool→RawReindexing (printedDiagramSpec S),
      (∀ s r i j, G s r i j → (F s).perm r i=j) ∧
      P.PhysicalPairCompatible S k (fun s => (F s).map (z s)) :=
  ⟨B.installedReindex P S k,
    B.installedReindex_matches_rosters P S k G hAncestor hChild,
    (B.installedMotion P S gap k).keeps_chart z hZ⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.exists_chart_motion_matching

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def finiteTypedSplitGraph {b : Bool} (C M : FiniteIndexMatching) (u v : SplitChildDigit b) : Prop :=
  match u.1,v.1 with
  | .inl i,.inl j => (i,j)∈C.graph
  | .inr i,.inr j => (i,j)∈M.graph
  | _,_ => False

theorem finiteTypedSplitGraph_matches {b : Bool} (C M : FiniteIndexMatching) (u v : SplitChildDigit b)
    (h : finiteTypedSplitGraph C M u v) : typedSplitChildPermutation b C M u=v := by
  apply Subtype.ext
  change Sum.map C.perm M.perm u.1=v.1
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  cases u <;> cases v <;> simp only [finiteTypedSplitGraph] at h
  · exact congrArg Sum.inl (C.perm_matches h)
  · exact congrArg Sum.inr (M.perm_matches h)

/-- Finite local child match requests. These are tests of membership
in the selected finite class/member graphs, not applications of an
unverified whole-roster permutation. -/
def TypedPairFinitePackets.legalLocalGraph {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (p : ℕ)
    (u v : (P.childAt k r s).Digit) : Prop :=
  if h₀ : r.1<k.1 then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s h₀))
    (e u,e v) ∈ (B.commonPrefix r p).graph
  else if h₁ : r=k then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r s=.split (P.privatePart s) by
      subst r; simp [PairWindowSpec.childAt]))
    finiteTypedSplitGraph (B.commonSplit p) (B.privateSplit s p) (e u) (e v)
  else if h₂ : r.1=k.1+1 then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))
    let G := B.firstClasses p
    let H := B.firstMembers s p
    let sig := fun b => !(P.privatePart b)
    ∃ t : ActiveClassKind P.occurs s, ∃ i j : ℕ, (i,j)∈(G t.1).graph ∧
      ((∃ h : sig s=true, ∃ m : printedMemberOnSide t.1 sig s,
          e u=⟨t,i,m⟩ ∧ e v=⟨t,j,m⟩) ∨
        ∃ h : sig s=false, ∃ l m, (l,m)∈(H t.1 i).graph ∧
          e u=⟨t,i,classMemberRaw t.1 sig s t.2.2 h l⟩ ∧
          e v=⟨t,j,classMemberRaw t.1 sig s t.2.2 h m⟩)
  else if h₃ : r.1=k.1+2 ∧ P.extra s=true then
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))
    ((e u).1,(e v).1)∈(B.extraClasses s p).graph ∧
      ((e u).2,(e v).2)∈(B.extraMembers s p (e u).1).graph
  else
    let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r s=.plain by
      have ne : r.1≠k.1 := fun e=>h₁ (Subtype.ext e)
      simp [PairWindowSpec.childAt,ne,h₂,h₃]))
    (e u,e v)∈(B.ordinary s r p).graph

theorem TypedPairFinitePackets.legalLocalGraph_matches {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (p : ℕ) (u v : (P.childAt k r s).Digit)
    (h : B.legalLocalGraph P k r s p u v) :
    B.childPerm P k r s p u=v := by
  unfold legalLocalGraph at h
  unfold childPerm
  by_cases h₀ : r.1<k.1
  · rw [dite_eq_left h₀] at h ⊢
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s h₀))
    apply e.injective
    exact (equiv_apply_conjugate e (B.commonPrefix r p).perm u).trans ((B.commonPrefix r p).perm_matches h)
  rw [dite_eq_right h₀] at h ⊢
  by_cases h₁ : r=k
  · rw [dite_eq_left h₁] at h ⊢
    let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r s=.split (P.privatePart s) by
      subst r; simp [PairWindowSpec.childAt]))
    apply e.injective
    exact (equiv_apply_conjugate e _ u).trans (finiteTypedSplitGraph_matches _ _ _ _ h)
  rw [dite_eq_right h₁] at h ⊢
  by_cases h₂ : r.1=k.1+1
  · rw [dite_eq_left h₂] at h ⊢
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))
    apply e.injective
    refine (equiv_apply_conjugate e _ u).trans ?_
    obtain ⟨t,i,j,hK,⟨hs,m,hu,hv⟩ | ⟨hs,l,m,hm,hu,hv⟩⟩ := h
    · rw [hu,hv]
      exact typedClassChildPermutation_tracks_forcedSingleton _ _ _ _ _ t i j hs hK m
    · rw [hu,hv]
      exact typedClassChildPermutation_tracks_member _ _ _ _ _ t i j l m hs hK hm
  rw [dite_eq_right h₂] at h ⊢
  by_cases h₃ : r.1=k.1+2 ∧ P.extra s=true
  · rw [dite_eq_left h₃] at h ⊢
    let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))
    apply e.injective
    refine (equiv_apply_conjugate e _ u).trans ?_
    exact typedExtraChildPermutation_tracks _ _ _ _ _ _ h.1 h.2
  · rw [dite_eq_right h₃] at h ⊢
    let e := Equiv.cast (congrArg PairChildSpec.Digit (show P.childAt k r s=.plain by
      have ne : r.1≠k.1 := fun e=>h₁ (Subtype.ext e)
      simp [PairWindowSpec.childAt,ne,h₂,h₃]))
    apply e.injective
    exact (equiv_apply_conjugate e (B.ordinary s r p).perm u).trans ((B.ordinary s r p).perm_matches h)

theorem TypedPairFinitePackets.chart_matching_of_local_graphs {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) (G : Bool→Rank a→ℕ→ℕ→Prop)
    (hAncestor : ∀ s r i j, G s r i j →
      ∀ p : ParentSpec r, (scheduleNode S r).parent=some p → G s p.rank.1 (p.parent i) (p.parent j))
    (hChild : ∀ s r i j, G s r i j →
      B.legalLocalGraph P k r s (pairRawParentKey P S k r s i)
        (actualPairRankPosition S P k r s i).2 (actualPairRankPosition S P k r s j).2)
    (z : Bool→Diagram (printedDiagramSpec S)) (hZ : P.PhysicalPairCompatible S k z) :
    ∃ F : Bool→RawReindexing (printedDiagramSpec S),
      (∀ s r i j, G s r i j → (F s).perm r i=j) ∧
      P.PhysicalPairCompatible S k (fun s => (F s).map (z s)) :=
  B.exists_chart_motion_matching P S gap k G hAncestor
    (fun s r i j h => B.legalLocalGraph_matches P k r s _ _ _ (hChild s r i j h)) z hZ

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.chart_matching_of_local_graphs

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedRawReaderSpec : PairWindowSpec := ⟨fun _=>true,Or.inl rfl,(· = .twoSided),rfl⟩

inductive PrintedRawFiniteRead {a : Ordinal.{u}} (L : LadderSystem.{u}) (S : PrintedSchedule L a) where
  | base (r : Rank a) (hr : r.1=0) (source dest digit : ℕ) (val : Bool)
  | bit (q r : Rank a) (hr : q.1+1=r.1)
      (sourceRow destRow sourceCol destCol : ℕ) (val : Bool)
  | path (r : Rank a) (hr : IsSuccLimit r.1)
      (source dest depth sourcePrefix destPrefix : ℕ)

def PrintedRawFiniteRead.respectsMatch {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (C : PrintedRawFiniteRead L S) (G : Rank a→ℕ→ℕ→Prop) : Prop :=
  match C with
  | .base r _ i j _ _ => G r i j
  | .bit q r _ i j l m _ => G r i j ∧ G q l m
  | .path r h i j n l m => G r i j ∧ G (scheduleLadder L r h n).1 l m

def PrintedRawFiniteRead.sourceHolds {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (C : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S)) : Prop :=
  match C with
  | .base r h i _ n b =>
    occurrenceReadRaw printedRawReaderSpec S r (fun _ => x) (.base false r h i) n=b
  | .bit q r h i _ l _ b =>
    occurrenceReadRaw printedRawReaderSpec S r (fun _ => x) (.bit false q r h i l)=b
  | .path r h i _ n l _ =>
    prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S r (fun _ => x) (.path false r h i))=l

def PrintedRawFiniteRead.targetHolds {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (C : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S)) : Prop :=
  match C with
  | .base r h _ j n b =>
    occurrenceReadRaw printedRawReaderSpec S r (fun _ => x) (.base false r h j) n=b
  | .bit q r h _ j _ m b =>
    occurrenceReadRaw printedRawReaderSpec S r (fun _ => x) (.bit false q r h j m)=b
  | .path r h _ j n _ m =>
    prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S r (fun _ => x) (.path false r h j))=m

/-- All three finite observations in the source proof certify the
same open target cylinder for every infinite index completion.
In the path case the matched node is the actual rung prefix of
the source path, not merely a matched index at the limit roster. -/
theorem PrintedRawFiniteRead.forces_target {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (C : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S))
    (G : Rank a→ℕ→ℕ→Prop) (hC : C.respectsMatch G) (hX : C.sourceHolds x)
    (F : RawReindexing (printedDiagramSpec S)) (hF : ∀ r i j, G r i j → F.perm r i=j) :
    C.targetHolds (F.map x) := by
  let P : PairWindowSpec := printedRawReaderSpec
  cases C with
  | base r h i j n b =>
    let e := shape_at_base ((printedDiagramSpec S).shape r) h
    have hm := hF r i j hC
    change occurrenceReadRaw P S r (fun _ => F.map x) (.base false r h j) n=b
    change occurrenceReadRaw P S r (fun _ => x) (.base false r h i) n=b at hX
    rw [←hm,occurrenceReadRaw_base P S r _ false r h _ e,F.cast_map_entry r _ e]
    rw [occurrenceReadRaw_base P S r _ false r h _ e] at hX
    exact hX
  | bit q r h i j l m b =>
    obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
    have hm := hF r i j hC.1
    have hn := hF q l m hC.2
    change occurrenceReadRaw P S r (fun _ => F.map x) (.bit false q r h j m)=b
    change occurrenceReadRaw P S r (fun _ => x) (.bit false q r h i l)=b at hX
    rw [←hm,←hn,occurrenceReadRaw_bit P S r _ false r ⟨q,hq⟩ h _ _ p e,F.cast_map_entry r _ e]
    rw [occurrenceReadRaw_bit P S r _ false r ⟨q,hq⟩ h _ _ p e] at hX
    change (Eq.mp (congrArg Shape.Entry e) (x r i) : ℕ→Bool)
      ((F.perm q).symm (F.perm q l)) = b
    rwa [Equiv.symm_apply_apply]
  | path r h i j n l m =>
    let e := scheduleShape_limit S r h
    have hm := hF r i j hC.1
    have hn := hF (scheduleLadder L r h n).1 l m hC.2
    change prefixRead n (S.words r n) (occurrenceReadRaw P S r (fun _ => F.map x) (.path false r h j))=m
    change prefixRead n (S.words r n) (occurrenceReadRaw P S r (fun _ => x) (.path false r h i))=l at hX
    rw [←hm,occurrenceReadRaw_path P S r _ false r h _ _ _ e,F.cast_map_entry r _ e]
    rw [occurrenceReadRaw_path P S r _ false r h _ _ _ e] at hX
    change prefixRead n (S.words r n) (F.paths r h (scheduleLadder L r h) (S.words r) e
      (Eq.mp (congrArg Shape.Entry e) (x r i)))=m
    rw [F.path, hX, hn]

theorem PrintedRawFiniteRead.sourceHolds_isClopen {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (C : PrintedRawFiniteRead L S) :
    IsClopen {x : Diagram (printedDiagramSpec S) | C.sourceHolds x} := by
  let P : PairWindowSpec := printedRawReaderSpec
  have hn : Continuous (fun x : Diagram (printedDiagramSpec S) => fun _ : Bool => x) :=
    continuous_pi fun _=>continuous_id
  cases C with
  | base r h i j n b =>
    have hc := (occurrenceReadRaw_continuous P S r (.base false r h i)).comp hn
    exact (isClopen_discrete {b}).preimage ((continuous_apply n).comp hc)
  | bit q r h i j l m b =>
    have hc := (occurrenceReadRaw_continuous P S r (.bit false q r h i l)).comp hn
    exact (isClopen_discrete {b}).preimage hc
  | path r h i j n l m =>
    have hc := (occurrenceReadRaw_continuous P S r (.path false r h i)).comp hn
    have hd : Continuous (prefixRead n (S.words r n)) :=
      (continuous_of_discreteTopology (f:=S.words r n)).comp
        (continuous_pi fun i : Fin (n+1) => continuous_apply i.1)
    exact (isClopen_discrete {l}).preimage (hd.comp hc)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedRawFiniteRead.forces_target
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedRawFiniteRead.sourceHolds_isClopen

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedPhysicalChildSlotEquiv {a : Ordinal.{u}} {r : Rank a}
    (N : NodeChart r) (parent : N.physicalParent) :
    {i : ℕ // N.parentSlot i=parent} ≃ ℕ where
  toFun i := N.slot i.1
  invFun n := ⟨(N.pairPosition .plain).symm (parent,(PairChildSpec.plain).numbering n),by
    rw [←NodeChart.pairPosition_parentSlot N .plain,Equiv.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    apply (N.pairPosition .plain).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (i.2.symm.trans (N.pairPosition_parentSlot .plain _).symm)
      (N.pairPosition_slot .plain _).symm
  right_inv n := by
    apply (PairChildSpec.plain).numbering.injective
    rw [←N.pairPosition_slot,Equiv.apply_symm_apply]

def printedSortMoveAtParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (roster : ∀ r : Rank a, (scheduleNode S r).physicalParent→ℕ ≃ (P.childAt k r b).Digit)
    (r : Rank a) (n : ℕ) : Equiv.Perm ℕ :=
  if h : ∃ p, (scheduleNode S r).physicalParentCode p=n then
    (roster r h.choose).trans (P.childAt k r b).numbering.symm
  else Equiv.refl _

theorem printedSortMoveAtParent_actual {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (roster : ∀ r : Rank a, (scheduleNode S r).physicalParent→ℕ ≃ (P.childAt k r b).Digit)
    (r : Rank a) (p : (scheduleNode S r).physicalParent) :
    printedSortMoveAtParent S P k b roster r ((scheduleNode S r).physicalParentCode p)=
    (roster r p).trans (P.childAt k r b).numbering.symm := by
  have h : ∃ u, (scheduleNode S r).physicalParentCode u=(scheduleNode S r).physicalParentCode p := ⟨p,rfl⟩
  rw [printedSortMoveAtParent,dite_eq_left h,(scheduleNode S r).physicalParentCode.injective h.choose_spec]

def printedSortReindex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (roster : ∀ r : Rank a, (scheduleNode S r).physicalParent→ℕ ≃ (P.childAt k r b).Digit) :
    RawReindexing (printedDiagramSpec S) :=
  parentwisePrintedReindex S (printedSortMoveAtParent S P k b roster)

theorem printedSortReindex_reads_actual_child {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (roster : ∀ r : Rank a, (scheduleNode S r).physicalParent→ℕ ≃ (P.childAt k r b).Digit)
    (r : Rank a) (i : ℕ) :
    (actualPairRankPosition S P k r b ((printedSortReindex S P k b roster).perm r i)).2=
      roster r ((scheduleNode S r).parentSlot i) ((scheduleNode S r).slot i) := by
  rw [actualPairRankPosition,NodeChart.pairPosition_slot,printedSortReindex,parentwisePrintedReindex_child,
    printedSortMoveAtParent_actual,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem printedSortReindex_agrees_below {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    {roster roster' : ∀ r : Rank a, (scheduleNode S r).physicalParent→ℕ ≃ (P.childAt k r b).Digit}
    (h : ∀ r : Rank a, r.1<k.1 → roster r=roster' r) (r : Rank a) (hr : r.1<k.1) :
    (printedSortReindex S P k b roster).perm r=(printedSortReindex S P k b roster').perm r := by
  apply parentwisePrintedReindex_agrees_below S k _ r hr
  intro t ht
  funext n
  simp only [printedSortMoveAtParent,h t ht]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortReindex_reads_actual_child
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortReindex_agrees_below

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.physicalPairCompatible_of_sorted_aliases {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (rows : ∀ (r : Rank a) b c i j, P.vertexOwner S k r b i=P.vertexOwner S k r c j →
      z b r i=z c r j)
    (first : ∀ (r : Rank a) (hr : r.1=k.1+1) b c i j u v,
      P.splitCommonRaw S k b u→P.splitCommonRaw S k c v→
      P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j →
      P.vertexOwner S k k b u=P.vertexOwner S k k c v →
      occurrenceReadRaw P S k z (.bit b k r hr.symm i u)=
        occurrenceReadRaw P S k z (.bit c k r hr.symm j v))
    (extra : ∀ (r q : Rank a) (hr : r.1=k.1+2) (hq : q.1=k.1+1) (heq : q.1+1=r.1)
      b i j u v (hb : P.extra b=true),
      (P.classDigitRaw S k q hq b u).1.1=.twoSided →
      (P.classDigitRaw S k q hq b v).1.1=.twoSided →
      P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j →
      P.vertexOwner S k q b u=P.vertexOwner S k q b v →
      occurrenceReadRaw P S k z (.bit b q r heq i u)=
        occurrenceReadRaw P S k z (.bit b q r heq j v)) :
    P.PhysicalPairCompatible S k z := by
  let D := printedDiagramSpec S
  have ord (r q : Rank a) (hq : q.1+1=r.1) (b c : Bool) (i j u v : ℕ)
      (hi : P.vertexOwner S k r b i=P.vertexOwner S k r c j)
      (hu : P.vertexOwner S k q b u=P.vertexOwner S k q c v) :
      occurrenceReadRaw P S k z (.bit b q r hq i u)=
        occurrenceReadRaw P S k z (.bit c q r hq j v) := by
    have huv : u=v := by
      by_cases he : b=c
      · subst c
        exact P.vertexOwner_injectiveOnSide S k q b hu
      · have hBound : r.1≤k.1 := by
          by_contra hNot
          have hr : k.1<r.1 := lt_of_not_ge hNot
          have hrn : ¬r.1<k.1 := not_lt_of_ge hr.le
          have heq : r≠k := fun hEq => (ne_of_gt hr) (congrArg Subtype.val hEq)
          have hh : PrintedVertexOwner.side b i=PrintedVertexOwner.side c j := by
            simpa [PairWindowSpec.vertexOwner,hrn,heq] using hi
          exact he (PrintedVertexOwner.side.inj hh).1
        have hq' : q.1<k.1 := by
          have hh := lt_add_one q.1
          rw [hq] at hh
          exact hh.trans_le hBound
        exact PrintedVertexOwner.prefix.inj (by simpa only [PairWindowSpec.vertexOwner,hq',if_true] using hu)
    subst v
    obtain ⟨par,hq',e⟩ := shape_at_successor hq (D.shape r)
    rw [occurrenceReadRaw_bit P S k z b r ⟨q,hq'⟩ hq i u par e,
      occurrenceReadRaw_bit P S k z c r ⟨q,hq'⟩ hq j u par e,rows r b c i j hi]
  have bit (r q : Rank a) (hq : q.1+1=r.1) (b c : Bool) (i j u v : ℕ)
      (hm : P.bitOwner S k q r (printedPairEdgeMode k q r hq) b i u=
        P.bitOwner S k q r (printedPairEdgeMode k q r hq) c j v) :
      occurrenceReadRaw P S k z (.bit b q r hq i u)=
        occurrenceReadRaw P S k z (.bit c q r hq j v) := by
    cases hmode : printedPairEdgeMode k q r hq with
    | ordinary =>
      rw [hmode] at hm
      obtain ⟨h₁,h₂⟩ := PrintedPairBitOwner.ordinary.inj (show
        PrintedPairBitOwner.ordinary (P.vertexOwner S k r b i) (P.vertexOwner S k q b u)=
        PrintedPairBitOwner.ordinary (P.vertexOwner S k r c j) (P.vertexOwner S k q c v) from hm)
      exact ord r q hq b c i j u v h₁ h₂
    | first hr eq =>
      subst q
      rw [hmode] at hm
      by_cases hu : P.splitCommonRaw S k b u <;> by_cases hv : P.splitCommonRaw S k c v <;>
        simp [PairWindowSpec.bitOwner,hu,hv] at hm
      · exact first r hr b c i j u v hu hv hm.1 hm.2
      · exact ord r k hq b c i j u v hm.1 hm.2
    | extra hr he =>
      rw [hmode] at hm
      by_cases hu : P.extra b = true ∧ (P.classDigitRaw S k q he b u).1.1=.twoSided <;>
        by_cases hv : P.extra c = true ∧ (P.classDigitRaw S k q he c v).1.1=.twoSided <;>
        simp [PairWindowSpec.bitOwner,hu,hv] at hm
      · obtain ⟨hbc,hKey,hLow⟩ := hm
        subst c
        exact extra r q hr he hq b i j u v hu.1 hu.2 hv.2 hKey hLow
      · exact ord r q hq b c i j u v hm.1 hm.2
  apply (P.physicalPairCompatible_normalized S k z).mpr
  intro x y he
  cases x <;> cases y <;> simp only [PairWindowSpec.occurrenceOwner] at he <;> try contradiction
  · rename_i b r hr i c r' hr' j
    have h := PrintedPairOwner.base.inj he
    obtain ⟨rfl,hEq⟩ := h
    let e := shape_at_base (D.shape r) hr
    change (occurrenceReadRaw P S k z (.base b r hr i),fun _=>0,false)=
      (occurrenceReadRaw P S k z (.base c r hr' j),fun _=>0,false)
    rw [occurrenceReadRaw_base P S k z b r hr i e,occurrenceReadRaw_base P S k z c r hr' j e,
      rows r b c i j hEq]
    rfl
  · rename_i b r hr i c r' hr' j
    have h := PrintedPairOwner.path.inj he
    obtain ⟨rfl,hEq⟩ := h
    let e := scheduleShape_limit S r hr
    change (fun _=>false,occurrenceReadRaw P S k z (.path b r hr i),false)=
      (fun _=>false,occurrenceReadRaw P S k z (.path c r hr' j),false)
    rw [occurrenceReadRaw_path P S k z b r hr i _ _ e,occurrenceReadRaw_path P S k z c r hr' j _ _ e,
      rows r b c i j hEq]
    rfl
  · rename_i b q r hq i u c q' r' hq' j v
    have h := PrintedPairOwner.bit.inj he
    obtain ⟨rfl,hEq⟩ := h
    have hj : q=q' := occurrencePredUnique hq hq'
    subst q'
    change (fun _=>false,fun _=>0,occurrenceReadRaw P S k z (.bit b q r hq i u))=
      (fun _=>false,fun _=>0,occurrenceReadRaw P S k z (.bit c q r hq' j v))
    rw [bit r q hq b c i j u v hEq]
    rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.physicalPairCompatible_of_sorted_aliases

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedWordWarp_refl (n : ℕ) :
    wordWarp (fun _ _=>Equiv.refl _) n=Equiv.refl _ := by
  induction n with
  | zero =>
    ext w j
    exact Fin.elim0 j
  | succ n ih =>
    ext w j
    have h := wordWarp_snoc (fun _ _=>Equiv.refl ℕ) n (Fin.init w) (w (Fin.last n))
    rw [Fin.snoc_init_self,ih,Equiv.refl_apply,Equiv.refl_apply,Fin.snoc_init_self] at h
    exact congrFun h j

theorem parentwisePrintedReindex_refl {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) :
    (parentwisePrintedReindex S (fun _ _=>Equiv.refl _)).perm r=Equiv.refl _ := by
  change freeWarpIndex (S:=S) (printedParentChildMoves S (fun _ _=>Equiv.refl _))
    (fun _=>Equiv.refl _) r=Equiv.refl _
  by_cases he : Nonempty (Occurrence L r)
  · obtain ⟨o⟩ := he
    rw [freeWarpIndex_occurrence _ _ o]
    unfold freeLadderWarpIndex
    have H := funext fun v=>funext fun n=>funext fun w=>
      (show printedParentChildMoves S (fun _ _=>Equiv.refl _) v n w=Equiv.refl ℕ from by
        simp [printedParentChildMoves])
    rw [H,printedWordWarp_refl]
    ext i
    simp
  · rw [freeWarpIndex,dite_eq_right he]

theorem printedSortMoveAtParent_default {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (r : Rank a) (n : ℕ) :
    printedSortMoveAtParent S P k b (fun r _=>(P.childAt k r b).numbering) r n=Equiv.refl _ := by
  by_cases h : ∃ p, (scheduleNode S r).physicalParentCode p=n
  · rw [printedSortMoveAtParent,dite_eq_left h,Equiv.self_trans_symm]
  · rw [printedSortMoveAtParent,dite_eq_right h]

theorem printedSortReindex_fixes_earlier {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (roster : ∀ r : Rank a, (scheduleNode S r).physicalParent→ℕ ≃ (P.childAt k r b).Digit)
    (h : ∀ (r : Rank a), r.1<k.1→∀ p, roster r p=(P.childAt k r b).numbering)
    (r : Rank a) (hr : r.1<k.1) :
    (printedSortReindex S P k b roster).perm r=Equiv.refl _ := by
  rw [printedSortReindex_agrees_below S P k b (roster':=fun t _=>(P.childAt k t b).numbering)
    (fun t ht=>funext (h t ht)) r hr]
  have he := funext fun t=>funext fun n=>printedSortMoveAtParent_default S P k b t n
  unfold printedSortReindex
  rw [he,parentwisePrintedReindex_refl]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortReindex_fixes_earlier

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

abbrev PrintedChartLocalEnumeration {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool) :=
  ∀ r : Rank a, ∀ par : (scheduleNode S r).physicalParent,
    (P.childAt k r b).Digit ≃ {i : ℕ // (scheduleNode S r).parentSlot i=par}

def printedLocalEnumeration_default {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool) :
    PrintedChartLocalEnumeration S P k b :=
  fun r par=>((P.childAt k r b).numbering.symm).trans (printedPhysicalChildSlotEquiv (scheduleNode S r) par).symm

def printedSortFromLocalEnumeration {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (R : PrintedChartLocalEnumeration S P k b) : RawReindexing (printedDiagramSpec S) :=
  printedSortReindex S P k b
    (fun r par=>(printedPhysicalChildSlotEquiv (scheduleNode S r) par).symm.trans (R r par).symm)

theorem printedSortFromLocalEnumeration_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (R : PrintedChartLocalEnumeration S P k b) (r : Rank a) (i : ℕ) :
    (actualPairRankPosition S P k r b ((printedSortFromLocalEnumeration S P k b R).perm r i)).2=
      (R r ((scheduleNode S r).parentSlot i)).symm ⟨i,rfl⟩ := by
  rw [printedSortFromLocalEnumeration,printedSortReindex_reads_actual_child,Equiv.trans_apply]
  have H := (printedPhysicalChildSlotEquiv (scheduleNode S r) ((scheduleNode S r).parentSlot i)).symm_apply_apply ⟨i,rfl⟩
  exact congrArg (R r ((scheduleNode S r).parentSlot i)).symm H

theorem printedSortFromLocalEnumeration_fixes_before {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (R : PrintedChartLocalEnumeration S P k b)
    (h : ∀ r : Rank a, r.1<k.1→R r=printedLocalEnumeration_default S P k b r)
    (r : Rank a) (hr : r.1<k.1) :
    (printedSortFromLocalEnumeration S P k b R).perm r=Equiv.refl _ := by
  apply printedSortReindex_fixes_earlier S P k b _ _ r hr
  intro t ht p
  rw [h t ht]
  ext n
  simp [printedLocalEnumeration_default,Equiv.symm_trans_apply]

theorem printedSort_preserves_local_window_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (F : RawReindexing (printedDiagramSpec S))
    (hFixed : ∀ t : Rank a,t.1<k.1→F.perm t=Equiv.refl _)
    (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (hr : r.1≤k.1+2) (i : ℕ) :
    (actualPairRankPosition S P k r b (F.perm r i)).1=(scheduleNode S r).parentSlot i := by
  rw [actualPairRankPosition,NodeChart.pairPosition_parentSlot]
  let N := scheduleNode S r
  cases e : N.parent with
  | none =>
    change N.parentSlot (F.perm r i)=N.parentSlot i
    have same (G : NodeChart r) (hG : G.parent=none) (i j : ℕ) : G.parentSlot i=G.parentSlot j := by
      cases G with
      | plain => rfl
      | first c => rfl
      | later t hl c old => simp [NodeChart.parent] at hG
    exact same N e _ _
  | some q =>
    change (scheduleNode S r).parent=some q at e
    have hQ : parentSpec ((printedDiagramSpec S).shape r)=some q :=
      (printedDiagramAddressData S).nodeParent r |>.trans e
    apply (scheduleNode S r).physicalParentCode.injective
    rw [(scheduleNode S r).parentSlot_isParent e,(scheduleNode S r).parentSlot_isParent e,F.parent r q hQ]
    rw [hFixed q.rank.1 (printedParent_below_window S gap k r hr q e)]
    rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortFromLocalEnumeration_reads
#print axioms InvariantsUniversality.Chapter4.Interval.printedSortFromLocalEnumeration_fixes_before
#print axioms InvariantsUniversality.Chapter4.Interval.printedSort_preserves_local_window_parent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

abbrev PrintedTrialString := List (ℕ ⊕ ℕ)
abbrev PrintedTrialPattern := List (PrintedTrialString × Bool)

def printedTrialEval (n : ℕ) (s : PrintedTrialString) : List ℕ :=
  s.map (fun e=> e.elim id (n+·))

def PrintedTrialLegal (p : PrintedTrialPattern) : Prop :=
  (∀ t∈p, ∃ c, Sum.inr c∈t.1) ∧
    ∃ n₀, ∀ n≥n₀, (p.map (fun t=>printedTrialEval n t.1)).Nodup

theorem printedTrialEval_injective (s : PrintedTrialString)
    (h : ∃ c, Sum.inr c∈s) : Injective (fun n=>printedTrialEval n s) := by
  obtain ⟨c,hc⟩ := h
  intro n m he
  have H := List.map_inj_left.mp he (.inr c) hc
  exact Nat.add_right_cancel H

theorem printedLookup_unique_bit {K : Type*} {l : List (K×Bool)}
    (hn : (l.map Prod.fst).Nodup) {k : K} {b c : Bool}
    (hb : (k,b)∈l) (hc : (k,c)∈l) : b=c := by
  have f := (List.nodup_map_iff_inj_on (l:=l) (f:=Prod.fst) (List.Nodup.of_map Prod.fst hn)).mp hn
  exact congrArg Prod.snd (f _ hb _ hc rfl)

def PrintedTrialOpen (M : Set ℕ) (p : PrintedTrialPattern) (b : ℕ) :
    Set ((List ℕ)→Bool) :=
  {T | ∃ n∈M, b≤n ∧ ∀ t∈p, T (printedTrialEval n t.1)=t.2}

theorem printedTrialOpen_isOpen (M : Set ℕ) (p : PrintedTrialPattern) (b : ℕ) :
    IsOpen (PrintedTrialOpen M p b) := by
  have e : PrintedTrialOpen M p b =
      ⋃ n : {n // n∈M ∧ b≤n}, ⋂ q : {t // t∈p}, {T | T (printedTrialEval n.1 q.1.1)=q.1.2} := by
    ext T
    simp only [PrintedTrialOpen,mem_setOf_eq,mem_iUnion,mem_iInter,Subtype.exists,Subtype.forall]
    constructor
    · rintro ⟨n,hn,hb,h⟩
      exact ⟨n,⟨hn,hb⟩,h⟩
    · rintro ⟨n,⟨hn,hb⟩,h⟩
      exact ⟨n,hn,hb,h⟩
  rw [e]
  apply isOpen_iUnion
  intro n
  haveI : Finite {t // t∈p} := List.finite_toSet p
  apply isOpen_iInter_of_finite
  intro q
  change IsOpen ((fun T : List ℕ→Bool=>T (printedTrialEval n.1 q.1.1)) ⁻¹' ({q.1.2} : Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply (printedTrialEval n.1 q.1.1))

theorem printedTrialOpen_dense (M : Set ℕ) (hM : M.Infinite)
    (p : PrintedTrialPattern) (hp : PrintedTrialLegal p) (b : ℕ) :
    Dense (PrintedTrialOpen M p b) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨T,hTU⟩ := hne
  obtain ⟨F,V,hV,hVU⟩ := isOpen_pi_iff.mp hU T hTU
  let bad (t : PrintedTrialString × Bool) : Set ℕ := (fun n=>printedTrialEval n t.1)⁻¹' (F : Set (List ℕ))
  have finiteBad : (⋃ t : {q // q∈p}, bad t.1).Finite := by
    haveI : Finite {t // t∈p} := List.finite_toSet p
    exact Set.finite_iUnion (fun t=>(Finset.finite_toSet F).preimage
      (printedTrialEval_injective t.1.1 (hp.1 t.1 t.2)).injOn)
  obtain ⟨n₀,hN⟩ := hp.2
  have hinf := hM.diff finiteBad
  obtain ⟨n,hn,hG⟩ := hinf.exists_gt (max b n₀)
  let R := p.map (fun t=>(printedTrialEval n t.1,t.2))
  have hR : (R.map Prod.fst).Nodup := by
    simpa only [R,List.map_map,Function.comp_def] using hN n ((le_max_right _ _).trans hG.le)
  let A : List ℕ→Bool := fun s=>if ∃ v, (s,v)∈R then if (s,true)∈R then true else false else T s
  have hMem : A ∈ U := by
    apply hVU
    intro s hs
    have he : ¬ ∃ v, (s,v)∈R := by
      rintro ⟨bit,hb⟩
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hb
      have hs' : printedTrialEval n q.1∈F := by
        have hh : printedTrialEval n q.1=s := congrArg Prod.fst he
        rwa [hh]
      exact hn.2 (Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hs'⟩)
    rw [show A s=T s by simp only [A,if_neg he]]
    exact (hV s hs).2
  refine ⟨A,?_ ,?_⟩
  · exact hMem
  · refine ⟨n,hn.1,(le_max_left _ _).trans hG.le,fun t ht=>?_⟩
    have he : (printedTrialEval n t.1,t.2)∈R := List.mem_map_of_mem ht
    change (if ∃ v, (printedTrialEval n t.1,v)∈R then
      if (printedTrialEval n t.1,true)∈R then true else false else T (printedTrialEval n t.1))=t.2
    rw [if_pos ⟨_,he⟩]
    by_cases hh : (printedTrialEval n t.1,true)∈R
    · rw [if_pos hh]
      exact printedLookup_unique_bit hR hh he
    · rw [if_neg hh]
      cases ht' : t.2
      · rfl
      · exact False.elim (hh (ht' ▸ he))

/-- One table handles every eventually distinct finite prescription
of delimited integer strings, with a visible varying entry in each
string, infinitely often in every designated part. -/
theorem printedStrongLookupTable_exists (parts : ℕ→Set ℕ) (hParts : ∀ i, (parts i).Infinite) :
    ∃ T : List ℕ→Bool, ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, T (printedTrialEval n t.1)=t.2 := by
  let Q := {p : PrintedTrialPattern // PrintedTrialLegal p}
  let F := fun q : ℕ × Q × ℕ => PrintedTrialOpen (parts q.1) q.2.1.1 q.2.2
  have hd : Dense (⋂ q, F q) := dense_iInter_of_isOpen
    (fun q=>printedTrialOpen_isOpen _ _ _)
    (fun q=>printedTrialOpen_dense _ (hParts _) _ q.2.1.2 _)
  obtain ⟨T,hT⟩ := hd.nonempty
  exact ⟨T,fun i p k hp=>Set.mem_iInter.mp hT (i,⟨p,hp⟩,k)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedStrongLookupTable_exists
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedLookupFrame (l : List ℕ) : List ℕ := l.length::l

def printedLookupFrames (L : List (List ℕ)) : List ℕ :=
  L.flatMap printedLookupFrame

theorem printedLookupFrames_injective : Injective printedLookupFrames := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp [printedLookupFrames,printedLookupFrame] at h
  | cons a as ih =>
    cases b with
    | nil => simp [printedLookupFrames,printedLookupFrame] at h
    | cons b bs =>
      change a.length::(a++printedLookupFrames as)=b.length::(b++printedLookupFrames bs) at h
      obtain ⟨hl,he⟩ := List.cons.inj h
      have e₁ := congrArg (List.take a.length) he
      have e₂ := congrArg (List.drop a.length) he
      rw [List.take_left,hl,List.take_left] at e₁
      rw [List.drop_left,hl,List.drop_left] at e₂
      exact congrArg₂ List.cons e₁ (ih e₂)

theorem printedListMap_injective {α β : Type*} (f : α→β) (hf : Injective f) :
    Injective (List.map f) := by
  intro U V h
  induction U generalizing V with
  | nil => simpa using h
  | cons x xs ih =>
    cases V with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨he,ht⟩ := List.cons.inj h
      exact congrArg₂ List.cons (hf he) (ih ht)

def printedLookupVector (V : PrintedLetterVector) : List ℕ :=
  printedLookupFrames (V.map (fun p=>p.1::p.2))

theorem printedLookupVector_injective : Injective printedLookupVector := by
  apply printedLookupFrames_injective.comp
  apply printedListMap_injective
  intro p q h
  obtain ⟨h₁,h₂⟩ := List.cons.inj h
  exact Prod.ext h₁ h₂

def printedLookupTriples (S : List (List ℕ × ℕ × PrintedLetterVector)) : List ℕ :=
  printedLookupFrames (S.map (fun p=>printedLookupFrames [p.1,[p.2.1],printedLookupVector p.2.2]))

theorem printedLookupTriples_injective : Injective printedLookupTriples := by
  apply printedLookupFrames_injective.comp
  apply printedListMap_injective
  intro p q he
  have h : [p.1,[p.2.1],printedLookupVector p.2.2]=[q.1,[q.2.1],printedLookupVector q.2.2] :=
    printedLookupFrames_injective he
  simp only [List.cons.injEq,and_true,eq_self] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (printedLookupVector_injective h.2.2))

def printedLookupRestriction (R : PrintedRestrictionCode) : List ℕ :=
  printedLookupFrames [[R.1],R.2.1,printedLookupVector R.2.2.1,printedLookupVector R.2.2.2.1,
    printedLookupTriples R.2.2.2.2]

theorem printedLookupRestriction_injective : Injective printedLookupRestriction := by
  intro A B h
  have e := printedLookupFrames_injective h
  simp only [List.cons.injEq,and_true,eq_self] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext (printedLookupVector_injective e.2.2.1)
    (Prod.ext (printedLookupVector_injective e.2.2.2.1) (printedLookupTriples_injective e.2.2.2.2))))

/-- Literal field-wise encoding: ranks, indices, lengths, parent
data and kept triples all remain visible as integers, with no hash
or hidden nonuniform operation between lookup arguments and codes. -/
def printedLookupKey {a : Ordinal.{u}} (tag : Rank a↪ℕ)
    (r : Rank a) (label : List ℕ) (R : PrintedRestrictionCode) : List ℕ :=
  printedLookupFrames [[tag r],label,printedLookupRestriction R]

theorem printedLookupKey_injective {a : Ordinal.{u}} (tag : Rank a↪ℕ) :
    Injective (fun args : Rank a × List ℕ × PrintedRestrictionCode=>printedLookupKey tag args.1 args.2.1 args.2.2) := by
  intro A B h
  have e := printedLookupFrames_injective h
  simp only [List.cons.injEq,and_true,eq_self] at e
  exact Prod.ext (tag.injective e.1) (Prod.ext e.2.1 (printedLookupRestriction_injective e.2.2))

def printedLookupVariableLabel {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r : Rank a)
    (tail : List ℕ) (R : PrintedRestrictionCode) : PrintedTrialString :=
  [Sum.inl 1,Sum.inl (tag r),Sum.inl (tail.length+1),Sum.inr 0] ++
    (tail ++ printedLookupFrame (printedLookupRestriction R)).map Sum.inl

theorem printedLookupVariableLabel_eval {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r : Rank a)
    (tail : List ℕ) (R : PrintedRestrictionCode) (n : ℕ) :
    printedTrialEval n (printedLookupVariableLabel tag r tail R)=printedLookupKey tag r (n::tail) R := by
  simp [printedTrialEval,printedLookupVariableLabel,printedLookupKey,printedLookupFrames,printedLookupFrame,
    List.map_map,Function.comp_def]

/-- The stronger, countably prescribed table can be used in the
actual corpus without exchanging it for a simpler semantic-only
table: its concrete two-entry trial is one of the admitted requests. -/
theorem printedStrongLookup_gives_actualTable {a : Ordinal.{u}} (tag : Rank a↪ℕ)
    (parts : ℕ→Set ℕ) (hParts : ∀ i, (parts i).Infinite) :
    ∃ A : List ℕ→Bool,
      (∀ i p k, PrintedTrialLegal p → ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2) ∧
      let T := fun r ℓ R=>A (printedLookupKey tag r ℓ R)
      ∀ r ℓ (R S : PrintedRestrictionCode), R≠S → ∃ n, T r (n::ℓ) R≠T r (n::ℓ) S := by
  obtain ⟨A,hA⟩ := printedStrongLookupTable_exists parts hParts
  refine ⟨A,hA,?_⟩
  dsimp only
  intro r ℓ R S hn
  let p := printedLookupVariableLabel tag r ℓ R
  let q := printedLookupVariableLabel tag r ℓ S
  let U : PrintedTrialPattern := [(p,false),(q,true)]
  have hLegal : PrintedTrialLegal U := by
    constructor
    · intro t ht
      have H : t=(p,false) ∨ t=(q,true) := by simpa [U] using ht
      rcases H with rfl|rfl <;> exact ⟨0,by simp [p,q,printedLookupVariableLabel]⟩
    · refine ⟨0,fun n _=>?_⟩
      have hE : printedTrialEval n p≠printedTrialEval n q := by
        simp only [p,q,printedLookupVariableLabel_eval]
        intro he
        have e : (r,n::ℓ,R)=(r,n::ℓ,S) := printedLookupKey_injective tag he
        exact hn (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.2) e)
      simpa [U,hE]
  obtain ⟨n,_,_,hh⟩ := hA 0 U 0 hLegal
  have h1 := hh (p,false) (by simp [U])
  have h2 := hh (q,true) (by simp [U])
  simp only [p,printedLookupVariableLabel_eval] at h1
  simp only [q,printedLookupVariableLabel_eval] at h2
  exact ⟨n,by rw [h1,h2]; decide⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedStrongLookup_gives_actualTable
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedRenderLength_of_successor_label {a : Ordinal.{u}} {D : DiagramSpec a}
    {r s : Rank a} (h : printedAllowsMarker D r s) (b c : PrintedLiteralSuccessorFields D r s)
    (H : (printedRenderLiteralSuccessor h b).label=(printedRenderLiteralSuccessor h c).label) :
    (printedRenderLiteralSuccessor h b).word.length=(printedRenderLiteralSuccessor h c).word.length := by
  let X := b.2.2.2.2
  let Y := c.2.2.2.2
  let desc := fun t : PrintedUpperFieldTriples D r s => [t.2.1,t.2.2.length]
  let body := fun t : PrintedUpperFieldTriples D r s => PrintedAlphabetName.marker h t.1 :: t.2.2
  change [b.1,b.2.1.length,b.2.2.1.length,b.2.2.2.1.length,X.length] ++
    b.2.1 ++ X.flatMap desc =
    [c.1,c.2.1.length,c.2.2.1.length,c.2.2.2.1.length,Y.length] ++
    c.2.1 ++ Y.flatMap desc at H
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at H
  obtain ⟨_,hLabelLen,hParentLen,hMainLen,_,hRest⟩ := H
  have hDesc := congrArg (List.drop b.2.1.length) hRest
  rw [List.drop_left,hLabelLen,List.drop_left] at hDesc
  have hT := printedEqualBlockLists (by decide : (2:ℕ)≠0) desc desc (fun _=>rfl) (fun _=>rfl)
    X Y hDesc
  have hTL : ∀ {U V : List (PrintedUpperFieldTriples D r s)},
      List.Forall₂ (fun a b=>desc a=desc b) U V → (U.flatMap body).length=(V.flatMap body).length := by
    intro U V hh
    induction hh with
    | nil => rfl
    | cons e _ ih =>
      have h : _ ∧ _ := List.cons.inj e
      have hW := (List.cons.inj h.2).1
      simp [body,List.flatMap_cons,List.length_append,hW,ih]
  change ((b.2.2.1++b.2.2.2.1)++X.flatMap body).length=
    ((c.2.2.1++c.2.2.2.1)++Y.flatMap body).length
  simp only [List.length_append,hParentLen,hMainLen,hTL hT]

theorem printedRenderFlatten_length_of_forall₂ {α β : Type*} {U : List (List α)} {V : List (List β)}
    (h : List.Forall₂ (fun a b=>a.length=b.length) U V) : U.flatten.length=V.flatten.length := by
  induction h with
  | nil => rfl
  | cons h₁ _ ih => simp only [List.flatten_cons,List.length_append,h₁,ih]

set_option maxHeartbeats 1600000 in
/-- Literal output labels determine all word lengths, at every raw
rank. A limit label carries the full finite sequence of earlier
labels, not merely the number of earlier vertices. -/
theorem printedRenderedOutput_length_of_label {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) :
    ∀ (r : Rank a) (x y : Diagram (printedDiagramSpec S)) (i j : ℕ),
      (renderedPrintedOutput S hc E x r i).label=(renderedPrintedOutput S hc E y r j).label →
      (renderedPrintedOutput S hc E x r i).word.length=(renderedPrintedOutput S hc E y r j).word.length := by
  let D := printedDiagramSpec S
  intro r
  induction r using (InvImage.wf (fun q : Rank a => q.1) wellFounded_lt).induction with
  | h r ih =>
    intro x y i j e
    cases hsh : D.shape r with
    | base hr =>
      rw [renderedPrintedOutput_base_data S hc E r hr hsh x i,
          renderedPrintedOutput_base_data S hc E r hr hsh y j] at e ⊢
      simp [renderPrintedBottom] at e ⊢
      exact e.2
    | @successor s hs p =>
      have hM : printedAllowsMarker D r s.1 := by
        rw [printedAllowsMarker,hsh]
      rw [renderedPrintedOutput_exact_successor_fields S hc E r s.1 hs s.2 p hsh hM x i,
          renderedPrintedOutput_exact_successor_fields S hc E r s.1 hs s.2 p hsh hM y j] at e ⊢
      exact printedRenderLength_of_successor_label hM _ _ e
    | limit hr ladder code =>
      rw [renderedPrintedOutput_limit_data S hc E r hr x i,renderedPrintedOutput_limit_data S hc E r hr y j] at e ⊢
      let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
      let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
      let A := fun n : Fin b.1.length => renderedPrintedOutput S hc E x (scheduleLadder L r hr n.1).1
        (renderedFinitePrefixNode b.1 n (S.words r))
      let B := fun n : Fin c.1.length => renderedPrintedOutput S hc E y (scheduleLadder L r hr n.1).1
        (renderedFinitePrefixNode c.1 n (S.words r))
      let W₁ := fun n : Fin b.1.length => (A n).word.map
        (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le)
      let W₂ := fun n : Fin c.1.length => (B n).word.map
        (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le)
      change [b.2.1,b.2.2.length,b.1.length] ++ printedLookupFrames (List.ofFn (fun n=>(A n).label)) =
        [c.2.1,c.2.2.length,c.1.length] ++ printedLookupFrames (List.ofFn (fun n=>(B n).label)) at e
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
      obtain ⟨_,hW,hP,hFrame⟩ := e
      have hL := printedLookupFrames_injective hFrame
      have hWL : List.Forall₂ (fun a b => a.length=b.length) (List.ofFn W₁) (List.ofFn W₂) := by
        refine List.forall₂_iff_get.mpr ⟨by simpa only [List.length_ofFn] using hP,fun n hd hd'=>?_⟩
        have hxd : n<b.1.length := by simpa only [List.length_ofFn] using hd
        have hyd : n<c.1.length := by simpa only [List.length_ofFn] using hd'
        have hL' := List.getElem_of_eq hL (i:=n) (by simpa only [List.length_ofFn] using hxd)
        have hh : (A ⟨n,hxd⟩).label=(B ⟨n,hyd⟩).label := by simpa only [List.getElem_ofFn] using hL'
        have he := ih (scheduleLadder L r hr n).1 (scheduleLadder L r hr n).2 x y _ _ hh
        simpa only [List.get_eq_getElem,List.getElem_ofFn,W₁,W₂,List.length_map] using he
      change ((List.ofFn W₁).flatten++b.2.2.map (E.read r)).length =
        ((List.ofFn W₂).flatten++c.2.2.map (E.read r)).length
      simp only [List.length_append,List.length_map,printedRenderFlatten_length_of_forall₂ hWL,hW]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRenderedOutput_length_of_label
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedRenderLiteralSuccessor_semantic_inverse {a : Ordinal.{u}} {D : DiagramSpec a}
    {r s : Rank a} (h : printedAllowsMarker D r s) (x y : Diagram D)
    (b c : PrintedLiteralSuccessorFields D r s)
    (hRender : let A := printedRenderLiteralSuccessor h b
      let B := printedRenderLiteralSuccessor h c
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq D x y) A.word B.word) :
    PrintedLiteralFieldsCorrespond D x y b c := by
  obtain ⟨hL,hW⟩ := hRender
  let X := b.2.2.2.2
  let Y := c.2.2.2.2
  let desc := fun t : PrintedUpperFieldTriples D r s => [t.2.1,t.2.2.length]
  let body := fun t : PrintedUpperFieldTriples D r s => PrintedAlphabetName.marker h t.1 :: t.2.2
  change [b.1,b.2.1.length,b.2.2.1.length,b.2.2.2.1.length,X.length] ++
    b.2.1 ++ X.flatMap desc =
    [c.1,c.2.1.length,c.2.2.1.length,c.2.2.2.1.length,Y.length] ++
    c.2.1 ++ Y.flatMap desc at hL
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hL
  obtain ⟨hm,hLabelLen,hParentLen,hMainLen,_,hRest⟩ := hL
  have hLabel := congrArg (List.take b.2.1.length) hRest
  have hDesc := congrArg (List.drop b.2.1.length) hRest
  rw [List.take_left,hLabelLen,List.take_left] at hLabel
  rw [List.drop_left,hLabelLen,List.drop_left] at hDesc
  have hT := printedEqualBlockLists (by decide : (2:ℕ)≠0) desc desc (fun _=>rfl) (fun _=>rfl)
    X Y hDesc
  change List.Forall₂ (AlphabetNameEq D x y)
    ((b.2.2.1++b.2.2.2.1)++X.flatMap body) ((c.2.2.1++c.2.2.2.1)++Y.flatMap body) at hW
  have hLen : (b.2.2.1++b.2.2.2.1).length=(c.2.2.1++c.2.2.2.1).length := by
    simp only [List.length_append,hParentLen,hMainLen]
  obtain ⟨hUpper,hBody⟩ := printedForall₂_split _ _ _ _ hLen hW
  obtain ⟨hParentWord,hMainWord⟩ := printedForall₂_split _ _ _ _ hParentLen hUpper
  have pack : ∀ {X Y : List (PrintedUpperFieldTriples D r s)},
      List.Forall₂ (fun a b=>desc a=desc b) X Y →
      List.Forall₂ (AlphabetNameEq D x y) (X.flatMap body) (Y.flatMap body) →
      List.Forall₂ (PrintedLiteralTriplesCorrespond D x y) X Y := by
    intro X Y hc hWord
    induction hc with
    | nil => exact .nil
    | @cons u v us vs hd _ ih =>
      have hh : u.2.1=v.2.1 ∧ u.2.2.length=v.2.2.length := by
        simp only [desc,List.cons.injEq,and_true,eq_self] at hd
        exact hd
      have hLen : (body u).length=(body v).length := by
        simp only [body,List.length_cons,hh.2]
      simp only [List.flatMap_cons] at hWord
      obtain ⟨hU,hU₁⟩ := printedForall₂_split _ _ _ _ hLen hWord
      change List.Forall₂ (AlphabetNameEq D x y) (.marker h u.1::u.2.2) (.marker h v.1::v.2.2) at hU
      cases hU with
      | cons hk hw =>
        exact .cons ⟨(alphabetNameEq_marker_iff D x y h h _ _).mp hk,hh.1,hw⟩ (ih hU₁)
  exact ⟨hm,hLabel,hParentWord,hMainWord,pack hT hBody⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRenderLiteralSuccessor_semantic_inverse
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedCanonicalNumbers_eq_of_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D)
    (r : Rank a) (x : Diagram D) {U V : List ℕ}
    (hU : ∀ i∈U, firstAlphabetOccurrence D L hc (E.read r) x i=i)
    (hV : ∀ i∈V, firstAlphabetOccurrence D L hc (E.read r) x i=i)
    (h : List.Forall₂ (fun m n=>AlphabetNameEq D x x (E.read r m) (E.read r n)) U V) : U=V := by
  refine List.ext_get_iff.mpr ⟨h.length_eq,fun n hn hn' => ?_⟩
  let i := U.get ⟨n,hn⟩
  let j := V.get ⟨n,hn'⟩
  have hE := (firstAlphabetOccurrence_eq_iff D L hc (E.read r) x i j).mpr (h.get hn hn')
  exact (hU i (List.get_mem _ _)).symm.trans (hE.trans (hV j (List.get_mem _ _)))

theorem printedNode_slot_injective_with_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (i j : ℕ)
    (hSlot : (printedDiagramAddressData S).atlas.slot r i=(printedDiagramAddressData S).atlas.slot r j)
    (hParent : ∀ p : ParentSpec r, (scheduleNode S r).parent=some p → p.parent i=p.parent j) :
    i=j := by
  change (scheduleNode S r).slot i=(scheduleNode S r).slot j at hSlot
  cases h : scheduleNode S r with
  | plain => simpa [h,NodeChart.slot] using hSlot
  | first code =>
    apply code.symm.injective
    funext k
    have e : k=Fin.last 0 := by
      apply Fin.ext
      have hl := k.2
      simp only [Fin.val_last]
      omega
    subst k
    simpa [h,NodeChart.slot] using hSlot
  | later d p code old =>
    let q : ParentSpec r := ⟨p,fun k=>old (Fin.init (code.symm k))⟩
    have hm : (scheduleNode S r).parent=some q := by rw [h]; rfl
    have he : Fin.init (code.symm i)=Fin.init (code.symm j) := old.injective (hParent q hm)
    apply code.symm.injective
    funext k
    refine Fin.lastCases (motive:=fun k=>code.symm i k=code.symm j k) ?_ (fun n=>congrFun he n) k
    simpa [h,NodeChart.slot] using hSlot

theorem printedNumberedBodiesCorrespond_eq {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (r s : Rank a) (A B : NumberedSuccessorBody)
    (ha : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A)
    (hb : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x B)
    (he : PrintedNumberedBodiesCorrespond D E x x r s A B) : A=B := by
  have hM : A.2.1=B.2.1 := printedCanonicalNumbers_eq_of_semantic D L hc E r x
    (fun i hi=>ha.2.2 i (List.mem_append_left _ hi))
    (fun i hi=>hb.2.2 i (List.mem_append_left _ hi)) he.2.1
  refine Prod.ext he.1 (Prod.ext hM ?_)
  refine List.ext_get_iff.mpr ⟨he.2.2.length_eq,fun k hk hk' => ?_⟩
  let u := A.2.2.get ⟨k,hk⟩
  let v := B.2.2.get ⟨k,hk'⟩
  have hu : u∈A.2.2 := List.get_mem _ _
  have hv : v∈B.2.2 := List.get_mem _ _
  obtain ⟨hku,hInt,hWord⟩ := he.2.2.get hk hk'
  have hKu := ha.2.1 u.1 (List.mem_map_of_mem hu)
  have hKv := hb.2.1 v.1 (List.mem_map_of_mem hv)
  have hKey : u.1=v.1 := hKu.symm.trans
    (((firstAlphabetOccurrence_eq_iff D L hc (E.read s) x _ _).mpr hku).trans hKv)
  have H₁ (j : ℕ) (hj : j∈u.2.2) :
      firstAlphabetOccurrence D L hc (E.read r) x j=j :=
    ha.2.2 j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,hj⟩))
  have H₂ (j : ℕ) (hj : j∈v.2.2) :
      firstAlphabetOccurrence D L hc (E.read r) x j=j :=
    hb.2.2 j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hj⟩))
  exact Prod.ext hKey (Prod.ext hInt (printedCanonicalNumbers_eq_of_semantic D L hc E r x H₁ H₂ hWord))

theorem printedLiteralFields_same_index_of_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hp : ∀ q : ParentSpec r, p=some q → q.parent i=q.parent j)
    (he : PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x x
        (printedLiteralSuccessorFields_at S hc E r s p x i)
        (printedLiteralSuccessorFields_at S hc E r s p x j)) : i=j := by
  let D := printedDiagramSpec S
  let px := (p.map (fun q=>q.parent i)).getD 0
  let py := (p.map (fun q=>q.parent j)).getD 0
  have hi : printedHasParent (D:=D) p px i := by cases hp : p <;> simp [hp,px,printedHasParent]
  have hj : printedHasParent (D:=D) p py j := by cases hp : p <;> simp [hp,py,printedHasParent]
  rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x px i hi,
    printedLiteralSuccessorFields_at_with_parent S hc E r s p x py j hj] at he
  have hB : PrintedNumberedBodiesCorrespond D E x x r s (printedNumberedBodyAt S hc E r s x i)
      (printedNumberedBodyAt S hc E r s x j) := by
    refine ⟨he.1,List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp he.2.2.2.1),?_⟩
    have hT := List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp he.2.2.2.2)
    exact hT.imp (fun a b hC=>⟨hC.1,hC.2.1,
      List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hC.2.2)⟩)
  have hb := printedNumberedBodiesCorrespond_eq D L hc E x r s _ _
    (printedNumberedBodyAt_legal S hc E r s x i) (printedNumberedBodyAt_legal S hc E r s x j) hB
  apply printedNode_slot_injective_with_parent S r i j
  · exact (successorBodyRoster_bijective D L hc s r (E.read s) (E.read r) x).1 hb
  · intro q hq
    have h' := ((printedDiagramAddressData S).nodeParent r).symm.trans (congrArg parentSpec h)
    change (scheduleNode S r).parent=p at h'
    exact hp q (h'.symm.trans hq)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLiteralFields_same_index_of_parent
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedForall₂_flatten_split {α β : Type*} {R : α→β→Prop}
    {U : List (List α)} {V : List (List β)}
    (hL : List.Forall₂ (fun u v=>u.length=v.length) U V)
    (hF : List.Forall₂ R U.flatten V.flatten) :
    List.Forall₂ (List.Forall₂ R) U V := by
  induction hL with
  | nil => exact .nil
  | cons hl _ ih =>
    obtain ⟨ha,hb⟩ := printedForall₂_split _ _ _ _ hl hF
    exact .cons ha (ih hb)

theorem printedLimitRung_slot_of_finitePrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (b : List ℕ) (n : Fin b.length) :
    (printedDiagramAddressData S).atlas.slot (scheduleLadder L r hr n.1).1
      (renderedFinitePrefixNode b n (S.words r)) = b.get n := by
  rw [printedFinitePrefixNode_eq_read b n.2 (S.words r),printedRungSlot_prefixRead]
  simp [List.getElem?_eq_getElem n.2,List.get_eq_getElem]

set_option maxHeartbeats 1600000 in
theorem printedLimitRendered_same_index {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hOld : ∀ t : Rank a, t.1<r.1 → ∀ k l,
      let A := renderedPrintedOutput S hc E x t k
      let B := renderedPrintedOutput S hc E x t l
      A.label=B.label → List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x x) A.word B.word → k=l)
    (hL : (renderedPrintedOutput S hc E x r i).label=(renderedPrintedOutput S hc E x r j).label)
    (hW : List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x x)
      (renderedPrintedOutput S hc E x r i).word (renderedPrintedOutput S hc E x r j).word) :
    i=j := by
  let D := printedDiagramSpec S
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let b := f i
  let c := f j
  let A := fun n : Fin b.1.length => renderedPrintedOutput S hc E x (scheduleLadder L r hr n.1).1
    (renderedFinitePrefixNode b.1 n (S.words r))
  let B := fun n : Fin c.1.length => renderedPrintedOutput S hc E x (scheduleLadder L r hr n.1).1
    (renderedFinitePrefixNode c.1 n (S.words r))
  let W₁ := fun n : Fin b.1.length => (A n).word.map
    (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le)
  let W₂ := fun n : Fin c.1.length => (B n).word.map
    (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le)
  rw [renderedPrintedOutput_limit_data S hc E r hr x i,renderedPrintedOutput_limit_data S hc E r hr x j] at hL hW
  change [b.2.1,b.2.2.length,b.1.length] ++ printedLookupFrames (List.ofFn (fun n=>(A n).label)) =
    [c.2.1,c.2.2.length,c.1.length] ++ printedLookupFrames (List.ofFn (fun n=>(B n).label)) at hL
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hL
  obtain ⟨hm,_,hl,hFrames⟩ := hL
  have hLabels := printedLookupFrames_injective hFrames
  have hLabel (n : ℕ) (ha : n<b.1.length) (hb : n<c.1.length) :
      (A ⟨n,ha⟩).label=(B ⟨n,hb⟩).label := by
    have he := List.getElem_of_eq hLabels (i:=n) (by simpa only [List.length_ofFn] using ha)
    simpa only [List.getElem_ofFn] using he
  have hWidths : List.Forall₂ (fun a b=>a.length=b.length) (List.ofFn W₁) (List.ofFn W₂) := by
    refine List.forall₂_iff_get.mpr ⟨by simpa only [List.length_ofFn] using hl,fun n hn hn'=>?_⟩
    have hh := printedRenderedOutput_length_of_label S hc E (scheduleLadder L r hr n).1 x x _ _
      (hLabel n (by simpa only [List.length_ofFn] using hn) (by simpa only [List.length_ofFn] using hn'))
    simpa only [List.get_eq_getElem,List.getElem_ofFn,W₁,W₂,List.length_map] using hh
  change List.Forall₂ (AlphabetNameEq D x x)
    ((List.ofFn W₁).flatten++b.2.2.map (E.read r)) ((List.ofFn W₂).flatten++c.2.2.map (E.read r)) at hW
  obtain ⟨hFlat,hMain⟩ := printedForall₂_split _ _ _ _ (printedRenderFlatten_length_of_forall₂ hWidths) hW
  have hBlocks := printedForall₂_flatten_split hWidths hFlat
  have hPrefix : b.1=c.1 := by
    refine List.ext_get_iff.mpr ⟨hl,fun n hn hn' =>?_⟩
    have hRead : List.Forall₂ (AlphabetNameEq D x x) (W₁ ⟨n,hn⟩) (W₂ ⟨n,hn'⟩) := by
      have he := hBlocks.get (i:=n) (by simpa only [List.length_ofFn] using hn)
        (by simpa only [List.length_ofFn] using hn')
      simpa only [List.get_eq_getElem,List.getElem_ofFn] using he
    have hWords : List.Forall₂ (AlphabetNameEq D x x) (A ⟨n,hn⟩).word (B ⟨n,hn'⟩).word := by
      simp only [W₁,W₂,List.forall₂_map_left_iff,List.forall₂_map_right_iff] at hRead
      exact hRead.imp (fun u v e=>(printedNameLift_preserves_reflects D x x
        (scheduleLadder L r hr n).1 r _ u v).mp e)
    have hEq := hOld (scheduleLadder L r hr n).1 (scheduleLadder L r hr n).2 _ _
      (hLabel n hn hn') hWords
    have hh := congrArg ((printedDiagramAddressData S).atlas.slot (scheduleLadder L r hr n).1) hEq
    exact (printedLimitRung_slot_of_finitePrefix S r hr b.1 ⟨n,hn⟩).symm.trans
      (hh.trans (printedLimitRung_slot_of_finitePrefix S r hr c.1 ⟨n,hn'⟩))
  have legal (i : ℕ) : LegalNumberedWordBody D L hc (E.read r) x (f i) := by
    have he : f i∈range f := mem_range_self _
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2] at he
    exact he
  have hMainEq : b.2.2=c.2.2 :=
    printedCanonicalNumbers_eq_of_semantic D L hc E r x (legal i) (legal j)
      (List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hMain))
  exact (printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).1
    (Prod.ext hPrefix (Prod.ext hm hMainEq))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitRendered_same_index
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 1700000 in
/-- The output label and semantic ordered word determine a literal
raw slot on one generated tower, at every rank. This applies before
any generic reindexing, including inputs with repeated occurrences. -/
theorem printedRenderedOutput_identifies_slot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) :
    ∀ (r : Rank a) (x : Diagram (printedDiagramSpec S)) (i j : ℕ),
      (renderedPrintedOutput S hc E x r i).label=(renderedPrintedOutput S hc E x r j).label →
      List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x x)
        (renderedPrintedOutput S hc E x r i).word (renderedPrintedOutput S hc E x r j).word → i=j := by
  let D := printedDiagramSpec S
  intro r
  induction r using (InvImage.wf (fun q : Rank a => q.1) wellFounded_lt).induction with
  | h r ih =>
    intro x i j hL hW
    cases hsh : D.shape r with
    | base hr =>
      rw [renderedPrintedOutput_base_data S hc E r hr hsh x i,
          renderedPrintedOutput_base_data S hc E r hr hsh x j] at hL hW
      let f := printedWordBodyRoster D L hc (E.read r) Unit x
      have legal (i : ℕ) : LegalNumberedWordBody D L hc (E.read r) x (f i) := by
        have he : f i∈range f := mem_range_self _
        rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2] at he
        exact he
      have hI : (f i).2.1=(f j).2.1 := (List.cons.inj hL).1
      change List.Forall₂ (AlphabetNameEq D x x) ((f i).2.2.map (E.read r)) ((f j).2.2.map (E.read r)) at hW
      have hW' := printedCanonicalNumbers_eq_of_semantic D L hc E r x (legal i) (legal j)
        (List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hW))
      exact (printedWordBodyRoster_bijective D L hc (E.read r) Unit x).1
        (Prod.ext (Subsingleton.elim _ _) (Prod.ext hI hW'))
    | @successor s hs p =>
      have hM : printedAllowsMarker D r s.1 := by rw [printedAllowsMarker,hsh]
      rw [renderedPrintedOutput_exact_successor_fields S hc E r s.1 hs s.2 p hsh hM x i,
          renderedPrintedOutput_exact_successor_fields S hc E r s.1 hs s.2 p hsh hM x j] at hL hW
      have hB := printedRenderLiteralSuccessor_semantic_inverse hM x x _ _ ⟨hL,hW⟩
      refine printedLiteralFields_same_index_of_parent S hc E r s.1 hs s.2 p hsh x i j (fun q hq=>?_ ) hB
      subst p
      let u := renderedPrintedOutput S hc E x q.rank.1 (q.parent i)
      let v := renderedPrintedOutput S hc E x q.rank.1 (q.parent j)
      have he : u.label=v.label := hB.2.1
      have hW : List.Forall₂ (AlphabetNameEq D x x)
          (u.word.map (fun e=>printedNameLift D q.rank.1 e r q.rank.2.le))
          (v.word.map (fun e=>printedNameLift D q.rank.1 e r q.rank.2.le)) := hB.2.2.1
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at hW
      exact ih q.rank.1 q.rank.2 x _ _ he
        (hW.imp (fun a b he=>(printedNameLift_preserves_reflects D x x q.rank.1 r _ a b).mp he))
    | limit hr l c =>
      exact printedLimitRendered_same_index S hc E r hr x i j
        (fun t ht u v e f=>ih t ht x u v e f) hL hW

theorem printedConcreteMasterCorpus_value_injective {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (i j : ℕ)
    (h : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T x) r i j) : i=j := by
  obtain ⟨hL,hW⟩ := (printedCorpusRankInterface_of_trials S hc tag E Q T hT r x x
    ((prefixEquivalence L hc (printedDiagramSpec S) r.1).refl x)).readback i j h
  exact printedRenderedOutput_identifies_slot S hc E r x i j hL hW

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRenderedOutput_identifies_slot
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_value_injective
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000 in
/-- Completeness at a successor reduces to a previously established
catalogue of matching predecessor vertices and the printed lookup
table's two-entry trials. The predecessor catalogue can insert a
finite word after a common lifted-parent word; it need not make
the test word itself the entire lower vertex. -/
theorem printedConcreteMasterCorpus_successor_fields_of_bits {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs pa)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hRead : ∀ k l, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) s k l →
      let A := renderedPrintedOutput S hc E x s k
      let B := renderedPrintedOutput S hc E y s l
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (hCatalogue : ∀ U V : List (PrintedAlphabetName (printedDiagramSpec S) s),
      List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) U V →
      ∃ K J : List (PrintedAlphabetName (printedDiagramSpec S) s), ∃ ℓ : List ℕ,
        K.length=J.length ∧
        ∃ U' V' : List (PrintedAlphabetName (printedDiagramSpec S) s),
        List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x x) U U' ∧
        List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) y y) V V' ∧ ∀ n, ∃ k l,
          vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
            (printedConcreteMasterCorpus S hc tag E Q T y) s k l ∧
          (renderedPrintedOutput S hc E x s k).label=n::ℓ ∧
          (renderedPrintedOutput S hc E y s l).label=n::ℓ ∧
          (renderedPrintedOutput S hc E x s k).word=K++U' ∧
          (renderedPrintedOutput S hc E y s l).word=J++V')
    (hT : ∀ ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (hN : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q T
      neighborEq (vertexEq D (C x) (C y) s)
        (Eq.mp (congrArg Shape.Entry h) (C x r i)) (Eq.mp (congrArg Shape.Entry h) (C y r j))) :
    PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
      (printedLiteralSuccessorFields_at S hc E r s pa x i) (printedLiteralSuccessorFields_at S hc E r s pa y j) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let b := printedLiteralSuccessorFields_at S hc E r s pa x i
  let c := printedLiteralSuccessorFields_at S hc E r s pa y j
  let X k := printedCorpusSuccessorBit S hc E T r s hs hlt pa h x i k
  let Y l := printedCorpusSuccessorBit S hc E T r s hs hlt pa h y j l
  have hnx (k : ℕ) (hk : X k=true) :
      ∃ l, Y l=true ∧ vertexEq D (C x) (C y) s k l := by
    have e := printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h x i k
    obtain ⟨l,hl,hv⟩ := hN.1 k (e.trans hk)
    exact ⟨l,(printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h y j l).symm.trans hl,hv⟩
  have hny (l : ℕ) (hl : Y l=true) :
      ∃ k, X k=true ∧ vertexEq D (C x) (C y) s k l := by
    have e := printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h y j l
    obtain ⟨k,hk,hv⟩ := hN.2 l (e.trans hl)
    exact ⟨k,(printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h x i k).symm.trans hk,hv⟩
  have sameX : Prefix D r.1 x x := (prefixEquivalence L hc D r.1).refl x
  have sameY : Prefix D r.1 y y := (prefixEquivalence L hc D r.1).refl y
  have hEqual (k l : ℕ) (hk : vertexEq D (C x) (C y) s k l) : X k=Y l := by
    cases hx : X k <;> cases hy : Y l <;> try rfl
    · obtain ⟨k',hk',hV⟩ := hny l hy
      have h₁ := hRead k l hk
      have h₂ := hRead k' l hV
      have hEq : X k=X k' :=
        printedCorpusSuccessorBit_semantic S hc E T r s hs hlt pa h x x i k i k' sameX
          (printedLiteralFieldsCorrespond_refl D L hc x b) (h₁.1.trans h₂.1.symm)
          (printedAlphabetNameEq_same_left_word D L hc h₁.2 h₂.2)
      simp [hx,hk'] at hEq
    · obtain ⟨l',hl',hV⟩ := hnx k hx
      have h₁ := hRead k l hk
      have h₂ := hRead k l' hV
      have hEq : Y l=Y l' :=
        printedCorpusSuccessorBit_semantic S hc E T r s hs hlt pa h y y j l j l' sameY
          (printedLiteralFieldsCorrespond_refl D L hc y c) (h₁.1.symm.trans h₂.1)
          (printedAlphabetNameEq_same_right_word D L hc h₁.2 h₂.2)
      simp [hy,hl'] at hEq
  refine (printedLiteralRestriction_complete D L hc r s hs hlt pa h hP b c).mpr ?_
  intro U V hU
  by_contra hn
  obtain ⟨K,J,ℓ,hLen,U',V',hUx,hVy,hC⟩ := hCatalogue U V hU
  let A := printedLiteralRestriction D r s hs hlt pa h x b (K++U')
  let B := printedLiteralRestriction D r s hs hlt pa h y c (J++V')
  have hAB : A≠B := by
    intro hEq
    apply hn
    have hE := congrArg (printedDropRestriction K.length) hEq
    change printedDropRestriction K.length (printedLiteralRestriction D r s hs hlt pa h x b (K++U')) =
      printedDropRestriction K.length (printedLiteralRestriction D r s hs hlt pa h y c (J++V')) at hE
    have hY := printedRestriction_drop D r s hs hlt pa h y c J V'
    rw [←hLen] at hY
    rw [printedRestriction_drop D r s hs hlt pa h x b K U',hY] at hE
    exact (printedLiteralRestriction_semantic D L hc r s hs hlt pa h sameX
      (printedLiteralFieldsCorrespond_refl D L hc x b) hUx).trans
      (hE.trans (printedLiteralRestriction_semantic D L hc r s hs hlt pa h sameY
        (printedLiteralFieldsCorrespond_refl D L hc y c) hVy).symm)
  obtain ⟨n,hTest⟩ := hT ℓ A B hAB
  obtain ⟨k,l,hV,hLx,hLy,hWx,hWy⟩ := hC n
  have H := hEqual k l hV
  change printedCorpusSuccessorBit S hc E T r s hs hlt pa h x i k =
    printedCorpusSuccessorBit S hc E T r s hs hlt pa h y j l at H
  apply hTest
  unfold printedCorpusSuccessorBit at H
  dsimp only at H
  rwa [hLx,hLy,hWx,hWy] at H

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_successor_fields_of_bits

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- The generated corpus already has distinct literal bottom values,
binary rows and paths. Distinct raw rows at successor levels is
verified separately from semantic vertex injectivity. -/
theorem printedConcreteMasterCorpus_mem_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (x : Diagram (printedDiagramSpec S)) :
    printedConcreteMasterCorpus S hc tag E Q T x∈printedGenericDiagrams (printedDiagramSpec S) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  intro r i j he
  cases hsh : D.shape r with
  | base hr =>
    apply printedConcreteMasterCorpus_value_injective S hc tag E Q T hT x r i j
    exact (vertexEq_shapeCast D (C x) (C x) r _ hsh i j).mpr
      (congrArg (Eq.mp (congrArg Shape.Entry hsh)) he)
  | @successor s hs p =>
    have hP : Prefix D r.1 x x := (prefixEquivalence L hc D r.1).refl x
    have hI := printedCorpusRankInterface_of_trials S hc tag E Q T hT s.1 x x
      ((prefixEquivalence L hc D s.1.1).refl x)
    have hn : neighborEq (vertexEq D (C x) (C x) s.1)
      (Eq.mp (congrArg Shape.Entry hsh) (C x r i)) (Eq.mp (congrArg Shape.Entry hsh) (C x r j)) := by
      have e := congrArg (Eq.mp (congrArg Shape.Entry hsh)) he
      refine ⟨?_,?_⟩
      · intro k hk
        exact ⟨k,e ▸ hk,(readsFullVertex L hc D s.1).equivalence.refl (C x,k)⟩
      · intro k hk
        exact ⟨k,e.symm ▸ hk,(readsFullVertex L hc D s.1).equivalence.refl (C x,k)⟩
    have hF := printedConcreteMasterCorpus_successor_fields_of_bits S hc tag E Q T r s.1 hs s.2 p hsh
      x x i j hP hI.readback hI.catalogue (hT r) hn
    refine printedLiteralFields_same_index_of_parent S hc E r s.1 hs s.2 p hsh x i j (fun q hq=>?_ ) hF
    subst p
    let u := renderedPrintedOutput S hc E x q.rank.1 (q.parent i)
    let v := renderedPrintedOutput S hc E x q.rank.1 (q.parent j)
    have hL : u.label=v.label := hF.2.1
    have hW : List.Forall₂ (AlphabetNameEq D x x)
          (u.word.map (fun e=>printedNameLift D q.rank.1 e r q.rank.2.le))
          (v.word.map (fun e=>printedNameLift D q.rank.1 e r q.rank.2.le)) := hF.2.2.1
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at hW
    exact printedRenderedOutput_identifies_slot S hc E q.rank.1 x _ _ hL
      (hW.imp (fun a b he=>(printedNameLift_preserves_reflects D x x q.rank.1 r _ a b).mp he))
  | limit hr ladder code =>
    apply printedDirectCorpusLimitPath_injective S hc tag E r hr x
    rw [←printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr x i,
      ←printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr x j]
    exact congrArg (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))) he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_mem_generic
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem RawReindexing.preserves_printedGenericDiagrams {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : RawReindexing D) (x : Diagram D) (h : x∈printedGenericDiagrams D) :
    F.map x∈printedGenericDiagrams D := by
  intro r i j he
  change F.entry r (D.shape r) rfl (x r ((F.perm r).symm i)) =
    F.entry r (D.shape r) rfl (x r ((F.perm r).symm j)) at he
  have e := congrArg (F.inverse.entry r (D.shape r) rfl) he
  rw [F.entryInverse,F.entryInverse] at e
  exact (F.perm r).symm.injective (h r e)

/-- First literal chart normalization: below any common cut, the
right raw tower can be reindexed to be pointwise the left raw tower.
This is stronger than just preserving the equivalence of those
prefixes, and uses the actual generated corpus's raw injectivity. -/
theorem printedConcreteMasterCorpus_normalize_prior {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (x y : Diagram (printedDiagramSpec S)) (b : Ordinal.{u})
    (hP : Prefix (printedDiagramSpec S) b x y) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ F : RawReindexing D, F.map (C y)∈printedGenericDiagrams D ∧
      (∀ r : Rank a, r.1<b → F.map (C y) r=C x r) ∧
      ∀ j, Prefix D j (C x) (F.map (C y)) ↔ Prefix D j x y := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have hx := printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT x
  have hy := printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT y
  have hp := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT b x y).mpr hP
  let M := injectivePrefixMatching L hc D b (C y) (C x)
    (printedGenericDiagrams_injective D b hy) (printedGenericDiagrams_injective D b hx)
    ((prefixEquivalence L hc D b).symm hp)
  let F := printedPrefixReindexing (S:=S) M
  refine ⟨F,F.preserves_printedGenericDiagrams (C y) hy,
    F.agreesOnPrefix M (printedPrefixReindexing_extends M),fun j =>?_ ⟩
  let P := prefixEquivalence L hc D j
  have he := F.prefixRelated (C y) j
  exact Iff.trans ⟨fun h=>P.trans h (P.symm he),fun h=>P.trans h he⟩
    (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT j x y)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_normalize_prior
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- A hidden triple is genuinely invisible at every shared lower
word. Visibility is a property of semantic letters, not a choice
of representative index. -/
theorem printedPositions_empty_of_off_shared {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x : Diagram D) (H : Set (PrintedAlphabetName D s))
    (hH : ∀ {p q}, AlphabetNameEq D x x p q → q∈H → p∈H)
    (U : List (PrintedAlphabetName D s)) (hU : ∀ q∈U, q∈H)
    (p : PrintedAlphabetName D s) (hp : p∉H) :
    printedSemanticKeyPositions D x p U=[] := by
  by_contra he
  obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ he
  obtain ⟨hlt,hq⟩ := (printedSemanticKeyPositions_at D x p U n).mp hn
  exact hp (hH hq (hU _ (List.getElem_mem hlt)))

theorem printedRestriction_splice_only_hidden_triples {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x : Diagram D)
    (B : PrintedLiteralSuccessorFields D r s)
    (H : Set (PrintedAlphabetName D s))
    (hH : ∀ {p q}, AlphabetNameEq D x x p q → q∈H → p∈H)
    (U : List (PrintedAlphabetName D s)) (hU : ∀ q∈U, q∈H)
    (new : List (PrintedUpperFieldTriples D r s)) (hNew : ∀ t∈new, t.1∉H) :
    printedLiteralRestriction D r s hs hlt p h x
      (B.1,B.2.1,B.2.2.1,B.2.2.2.1,
        (B.2.2.2.2.filter (fun t=>decide (t.1∈H)))++new) U =
      printedLiteralRestriction D r s hs hlt p h x B U := by
  let wp := fun w => printedSuccessorWordProfile D r s hs hlt p h x w U
  let tr : PrintedUpperFieldTriples D r s → List ℕ × ℕ × PrintedLetterVector :=
    fun t=>(printedSemanticKeyPositions D x t.1 U,t.2.1,wp t.2.2)
  let keep : List ℕ × ℕ × PrintedLetterVector → Bool := fun t=> !t.1.isEmpty
  let vis : PrintedUpperFieldTriples D r s → Bool := fun t=>decide (t.1∈H)
  have hOff (t : PrintedUpperFieldTriples D r s) (hNo : t.1∉H) : keep (tr t)=false := by
    simp [keep,tr,printedPositions_empty_of_off_shared D x H hH U hU t.1 hNo]
  have hOld (W : List (PrintedUpperFieldTriples D r s)) :
      (((W.filter vis).map tr).filter keep) = (W.map tr).filter keep := by
    induction W with
    | nil => rfl
    | cons t W ih =>
      by_cases hv : t.1∈H
      · simp only [vis,decide_eq_true hv,List.filter_cons_of_pos,List.map_cons,List.filter_cons,ih]
      · have hOff := hOff t hv
        simp only [vis,decide_eq_false hv,Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg,
          List.map_cons,List.filter_cons,hOff,ih]
  have hNew' : ((new.map tr).filter keep)=[] := by
    refine List.filter_eq_nil_iff.mpr (fun u hu=>?_ )
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    simp [hOff t (hNew t ht)]
  unfold printedLiteralRestriction
  change (B.1,B.2.1,wp B.2.2.1,wp B.2.2.2.1,((((B.2.2.2.2.filter vis)++new).map tr).filter keep)) =
      (B.1,B.2.1,wp B.2.2.1,wp B.2.2.2.1,((B.2.2.2.2.map tr).filter keep))
  rw [List.map_append,List.filter_append,hOld,hNew',List.append_nil]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRestriction_splice_only_hidden_triples
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedSharedNamesLeft {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (s : Rank a) :
    Set (PrintedAlphabetName D s) := {p | ∃ q, AlphabetNameEq D x y p q}

def PrintedSharedNamesRight {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (s : Rank a) :
    Set (PrintedAlphabetName D s) := {q | ∃ p, AlphabetNameEq D x y p q}

/-- Equality of tag and all tests on the genuinely shared lower
alphabet. It is deliberately weaker than actual equality of the two
upper letters when one predecessor roster has private letters. -/
def PrintedSharedLetterTestEq {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (u v : PrintedAlphabetName D r) : Prop :=
  u.successorTag=v.successorTag ∧
  ∀ l k : PrintedAlphabetName D s, AlphabetNameEq D x y l k →
    printedSuccessorLetterValue D r s hs hlt p h x u l =
      printedSuccessorLetterValue D r s hs hlt p h y v k

theorem printedSharedWord_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) {W Z : List (PrintedAlphabetName D r)} {U V : List (PrintedAlphabetName D s)}
    (hW : List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h x y) W Z)
    (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
    printedSuccessorWordProfile D r s hs hlt p h x W U =
      printedSuccessorWordProfile D r s hs hlt p h y Z V := by
  have hProfile (a b : PrintedAlphabetName D r) (he : PrintedSharedLetterTestEq D r s hs hlt p h x y a b) :
      (a.successorTag,U.map (printedSuccessorLetterValue D r s hs hlt p h x a)) =
      (b.successorTag,V.map (printedSuccessorLetterValue D r s hs hlt p h y b)) := by
    apply Prod.ext he.1
    change U.map (printedSuccessorLetterValue D r s hs hlt p h x a) =
      V.map (printedSuccessorLetterValue D r s hs hlt p h y b)
    induction hU with
    | nil => rfl
    | @cons u v us vs hu _ ih => exact congrArg₂ List.cons (he.2 _ _ hu) ih
  unfold printedSuccessorWordProfile
  induction hW with
  | nil => rfl
  | cons he _ ih => exact congrArg₂ List.cons (hProfile _ _ he) ih

def PrintedSharedTriplesCorrespond {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (b c : PrintedUpperFieldTriples D r s) : Prop :=
  AlphabetNameEq D x y b.1 c.1 ∧ b.2.1=c.2.1 ∧
    List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h x y) b.2.2 c.2.2

def PrintedSharedFieldsCorrespond {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (b c : PrintedLiteralSuccessorFields D r s) : Prop :=
  b.1=c.1 ∧ b.2.1=c.2.1 ∧
  List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h x y) b.2.2.1 c.2.2.1 ∧
  List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h x y) b.2.2.2.1 c.2.2.2.1 ∧
  List.Forall₂ (PrintedSharedTriplesCorrespond D r s hs hlt p h x y)
    (b.2.2.2.2.filter (fun t=>decide (t.1∈PrintedSharedNamesLeft D x y s)))
    (c.2.2.2.2.filter (fun t=>decide (t.1∈PrintedSharedNamesRight D x y s)))

theorem printedSharedFields_read {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (b c : PrintedLiteralSuccessorFields D r s)
    (hF : PrintedSharedFieldsCorrespond D r s hs hlt p h x y b c)
    (U V : List (PrintedAlphabetName D s)) (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
    printedLiteralRestriction D r s hs hlt p h x b U =
      printedLiteralRestriction D r s hs hlt p h y c V := by
  let H := PrintedSharedNamesLeft D x y s
  let J := PrintedSharedNamesRight D x y s
  have hH : ∀ {l k}, AlphabetNameEq D x x l k → k∈H → l∈H := by
    rintro l k he ⟨m,hm⟩
    exact ⟨m,alphabetNameEq_trans D L hc he hm⟩
  have hJ : ∀ {l k}, AlphabetNameEq D y y l k → k∈J → l∈J := by
    rintro l k he ⟨m,hm⟩
    exact ⟨m,alphabetNameEq_trans D L hc hm (alphabetNameEq_symm D L hc he)⟩
  have onH {U V : List (PrintedAlphabetName D s)} (h : List.Forall₂ (AlphabetNameEq D x y) U V) :
      ∀ l∈U, l∈H := by
    induction h with
    | nil => intro l hl; cases hl
    | @cons a b as bs hB _ ih =>
      intro l hl
      rcases List.mem_cons.mp hl with ha|ht
      · subst l
        exact ⟨b,hB⟩
      · exact ih l ht
  have onJ {U V : List (PrintedAlphabetName D s)} (h : List.Forall₂ (AlphabetNameEq D x y) U V) :
      ∀ l∈V, l∈J := by
    induction h with
    | nil => intro l hl; cases hl
    | @cons a b as bs hB _ ih =>
      intro l hl
      rcases List.mem_cons.mp hl with ha|ht
      · subst l
        exact ⟨a,hB⟩
      · exact ih l ht
  have hL := printedRestriction_splice_only_hidden_triples D r s hs hlt p h x b H hH U (onH hU) [] (by simp)
  have hR := printedRestriction_splice_only_hidden_triples D r s hs hlt p h y c J hJ V (onJ hU) [] (by simp)
  simp only [List.append_nil] at hL hR
  rw [←hL,←hR]
  have lens {A : List (PrintedUpperFieldTriples D r s)} {B : List (PrintedUpperFieldTriples D r s)}
      (hX : List.Forall₂ (PrintedSharedTriplesCorrespond D r s hs hlt p h x y) A B) :
      A.map (fun t=>(printedSemanticKeyPositions D x t.1 U,
          t.2.1,printedSuccessorWordProfile D r s hs hlt p h x t.2.2 U)) =
      B.map (fun t=>(printedSemanticKeyPositions D y t.1 V,
          t.2.1,printedSuccessorWordProfile D r s hs hlt p h y t.2.2 V)) := by
    induction hX with
    | nil => rfl
    | cons e _ ih =>
      exact congrArg₂ List.cons
        (Prod.ext (printedSemanticKeyPositions_semantic D L hc e.1 hU)
          (Prod.ext e.2.1 (printedSharedWord_read D r s hs hlt p h x y e.2.2 hU))) ih
  unfold printedLiteralRestriction
  dsimp only
  rw [hF.1,hF.2.1,printedSharedWord_read D r s hs hlt p h x y hF.2.2.1 hU,
    printedSharedWord_read D r s hs hlt p h x y hF.2.2.2.1 hU,lens hF.2.2.2.2]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedFields_read
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedPairedTestBank_onShared {a : Ordinal.{u}} (D : DiagramSpec a)
    {x y : Diagram D} {s : Rank a} (K J : List (PrintedAlphabetName D s))
    (hK : ∀ p∈K, p∈PrintedSharedNamesLeft D x y s)
    (hJ : ∀ q∈J, q∈PrintedSharedNamesRight D x y s) :
    ∃ U V : List (PrintedAlphabetName D s),
      List.Forall₂ (AlphabetNameEq D x y) U V ∧
      (∀ p∈K, p∈U) ∧ (∀ q∈J, q∈V) := by
  have H (w : List (PrintedAlphabetName D s)) (hw : ∀ t∈w,t∈PrintedSharedNamesLeft D x y s) :
      ∃ z, List.Forall₂ (AlphabetNameEq D x y) w z := by
    induction w with
    | nil => exact ⟨[],.nil⟩
    | cons p ps ih =>
      obtain ⟨q,hq⟩ := hw p List.mem_cons_self
      obtain ⟨qs,hqs⟩ := ih (fun q hq=>hw q (List.mem_cons_of_mem _ hq))
      exact ⟨q::qs,.cons hq hqs⟩
  have H' (w : List (PrintedAlphabetName D s)) (hw : ∀ t∈w,t∈PrintedSharedNamesRight D x y s) :
      ∃ z, List.Forall₂ (AlphabetNameEq D x y) z w := by
    induction w with
    | nil => exact ⟨[],.nil⟩
    | cons q qs ih =>
      obtain ⟨p,hp⟩ := hw q List.mem_cons_self
      obtain ⟨ps,hps⟩ := ih (fun q hq=>hw q (List.mem_cons_of_mem _ hq))
      exact ⟨p::ps,.cons hp hps⟩
  obtain ⟨K',hK'⟩ := H K hK
  obtain ⟨J',hJ'⟩ := H' J hJ
  exact ⟨K++J',K'++J,printedForall₂_append hK' hJ',
    fun _ h=>List.mem_append.mpr (Or.inl h),fun _ h=>List.mem_append.mpr (Or.inr h)⟩

theorem printedSharedWord_finite_separation {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (x y : Diagram D)
    (b c : List (PrintedAlphabetName D r))
    (hn : ¬ List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt pa h x y) b c) :
    ∃ U V : List (PrintedAlphabetName D s), U.length≤1 ∧
      List.Forall₂ (AlphabetNameEq D x y) U V ∧
      printedSuccessorWordProfile D r s hs hlt pa h x b U ≠
        printedSuccessorWordProfile D r s hs hlt pa h y c V := by
  let w (z : Diagram D) b U := printedSuccessorWordProfile D r s hs hlt pa h z b U
  change ∃ U V, U.length≤1 ∧ List.Forall₂ (AlphabetNameEq D x y) U V ∧ w x b U≠w y c V
  induction b generalizing c with
  | nil =>
    cases c with
    | nil => exact False.elim (hn .nil)
    | cons v vs => exact ⟨[],[],by simp,.nil,by simp [w,printedSuccessorWordProfile]⟩
  | cons u us ih =>
    cases c with
    | nil => exact ⟨[],[],by simp,.nil,by simp [w,printedSuccessorWordProfile]⟩
    | cons v vs =>
      by_cases hl : PrintedSharedLetterTestEq D r s hs hlt pa h x y u v
      · obtain ⟨U,V,hLen,hU,hne⟩ := ih vs (fun htail => hn (.cons hl htail))
        refine ⟨U,V,hLen,hU,fun he => hne ?_⟩
        exact (List.cons.inj he).2
      · by_cases ht : u.successorTag=v.successorTag
        · unfold PrintedSharedLetterTestEq at hl
          push_neg at hl
          obtain ⟨p,q,hq,hd⟩ := hl ht
          refine ⟨[p],[q],by simp,.cons hq .nil,fun he => hd ?_⟩
          exact (List.cons.inj (congrArg Prod.snd (List.cons.inj he).1)).1
        · refine ⟨[],[],by simp,.nil,fun he => ht ?_⟩
          exact congrArg Prod.fst (List.cons.inj he).1

theorem printedForall₂_sharedNameLists {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x y : Diagram D) {U V : List (PrintedAlphabetName D s)}
    (h : List.Forall₂ (AlphabetNameEq D x y) U V) :
    (∀ l∈U, l∈PrintedSharedNamesLeft D x y s) ∧ (∀ k∈V, k∈PrintedSharedNamesRight D x y s) := by
  induction h with
  | nil => exact ⟨by simp,by simp⟩
  | @cons a b as bs hB _ ih =>
    refine ⟨?_,?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|ht
      · exact ⟨b,hB⟩
      · exact ih.1 l ht
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|ht
      · exact ⟨a,hB⟩
      · exact ih.2 l ht

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedWord_finite_separation
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The printed class invariant is exactly the common finite tests
even when both raw predecessor alphabets have private letters.
Only actually shared keys are retained; no global equality of
predecessor rosters is used. -/
theorem printedSharedFields_complete {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (b c : PrintedLiteralSuccessorFields D r s) :
    PrintedSharedFieldsCorrespond D r s hs hlt pa h x y b c ↔
      ∀ U V : List (PrintedAlphabetName D s), List.Forall₂ (AlphabetNameEq D x y) U V →
        printedLiteralRestriction D r s hs hlt pa h x b U =
          printedLiteralRestriction D r s hs hlt pa h y c V := by
  constructor
  · intro he U V hU
    exact printedSharedFields_read D L hc r s hs hlt pa h x y b c he U V hU
  · intro hA
    let W := fun z word U => printedSuccessorWordProfile D r s hs hlt pa h z word U
    let H := PrintedSharedNamesLeft D x y s
    let J₀ := PrintedSharedNamesRight D x y s
    let kx := b.2.2.2.2.filter (fun t=>decide (t.1∈H))
    let ky := c.2.2.2.2.filter (fun t=>decide (t.1∈J₀))
    have hH : ∀ {l k}, AlphabetNameEq D x x l k → k∈H → l∈H := by
      rintro l k he ⟨m,hm⟩
      exact ⟨m,alphabetNameEq_trans D L hc he hm⟩
    have hJ : ∀ {l k}, AlphabetNameEq D y y l k → k∈J₀ → l∈J₀ := by
      rintro l k he ⟨m,hm⟩
      exact ⟨m,alphabetNameEq_trans D L hc hm (alphabetNameEq_symm D L hc he)⟩
    have hAcut (U V : List (PrintedAlphabetName D s)) (hu : List.Forall₂ (AlphabetNameEq D x y) U V) :
        printedLiteralRestriction D r s hs hlt pa h x (b.1,b.2.1,b.2.2.1,b.2.2.2.1,kx) U =
        printedLiteralRestriction D r s hs hlt pa h y (c.1,c.2.1,c.2.2.1,c.2.2.2.1,ky) V := by
      obtain ⟨hu',hv'⟩ := printedForall₂_sharedNameLists D x y hu
      have hx := printedRestriction_splice_only_hidden_triples D r s hs hlt pa h x b H hH U hu' [] (by simp)
      have hy := printedRestriction_splice_only_hidden_triples D r s hs hlt pa h y c J₀ hJ V hv' [] (by simp)
      simpa only [kx,ky,List.append_nil] using hx.trans ((hA U V hu).trans hy.symm)
    let tr (z : Diagram D) (U : List (PrintedAlphabetName D s)) (t : PrintedUpperFieldTriples D r s) :
        List ℕ × ℕ × PrintedLetterVector :=
      (printedSemanticKeyPositions D z t.1 U,t.2.1,W z t.2.2 U)
    let keep := fun (t : List ℕ × ℕ × PrintedLetterVector) => !t.1.isEmpty
    have e₀ := hA [] [] .nil
    have hM : b.1=c.1 := congrArg (fun R : PrintedRestrictionCode=>R.1) e₀
    have hL : b.2.1=c.2.1 := congrArg (fun R : PrintedRestrictionCode=>R.2.1) e₀
    have hpar : List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt pa h x y) b.2.2.1 c.2.2.1 := by
      by_contra hn
      obtain ⟨U,V,_,hU,hne⟩ := printedSharedWord_finite_separation D r s hs hlt pa h x y _ _ hn
      exact hne (congrArg (fun R : PrintedRestrictionCode=>R.2.2.1) (hA U V hU))
    have hmain : List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt pa h x y) b.2.2.2.1 c.2.2.2.1 := by
      by_contra hn
      obtain ⟨U,V,_,hU,hne⟩ := printedSharedWord_finite_separation D r s hs hlt pa h x y _ _ hn
      exact hne (congrArg (fun R : PrintedRestrictionCode=>R.2.2.2.1) (hA U V hU))
    obtain ⟨K,J,hK,hLeft,hRight⟩ :=
      printedPairedTestBank_onShared D (kx.map Prod.fst) (ky.map Prod.fst)
        (fun p hp=>by
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
          exact of_decide_eq_true (List.mem_filter.mp hq).2)
        (fun p hp=>by
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
          exact of_decide_eq_true (List.mem_filter.mp hq).2)
    have hKeep (z : Diagram D) (a : List (PrintedUpperFieldTriples D r s)) (U : List (PrintedAlphabetName D s))
        (hU : ∀ t∈a, t.1∈U) :
        ((a.map (tr z U)).filter keep) = a.map (tr z U) := by
      refine List.filter_eq_self.mpr (fun q hq=>?_ )
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      have e := printedPositions_nonempty D L hc z t.1 U (hU t ht)
      simp only [keep,tr,e,Bool.not_false]
    have tripComparison (U V : List (PrintedAlphabetName D s)) (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
        kx.map (tr x (U++K)) = ky.map (tr y (V++J)) := by
      have he := congrArg (fun R : PrintedRestrictionCode=>R.2.2.2.2)
        (hAcut (U++K) (V++J) (printedForall₂_append hU hK))
      change ((kx.map (tr x (U++K))).filter keep) = ((ky.map (tr y (V++J))).filter keep) at he
      rw [hKeep x kx (U++K) (fun t ht => List.mem_append_right _
          (hLeft _ (List.mem_map_of_mem ht))),
          hKeep y ky (V++J) (fun t ht => List.mem_append_right _
          (hRight _ (List.mem_map_of_mem ht)))] at he
      exact he
    have hLen : kx.length=ky.length := by
      simpa only [List.length_map] using congrArg List.length (tripComparison [] [] .nil)
    refine ⟨hM,hL,hpar,hmain,List.forall₂_iff_get.mpr ⟨hLen,fun n hn hk=>?_⟩⟩
    let tx := kx.get ⟨n,hn⟩
    let ty := ky.get ⟨n,hk⟩
    have hT (U V : List (PrintedAlphabetName D s)) (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
        tr x (U++K) tx=tr y (V++J) ty := by
      have he := List.getElem_of_eq (tripComparison U V hU) (i:=n) (by simpa only [List.length_map] using hn)
      simpa only [tx,ty,List.get_eq_getElem,List.getElem_map] using he
    have hE : tr x K tx=tr y J ty := hT [] [] .nil
    have hKeyPos : printedSemanticKeyPositions D x tx.1 K=printedSemanticKeyPositions D y ty.1 J :=
      congrArg (fun t : List ℕ × ℕ × PrintedLetterVector=>t.1) hE
    have hKey : AlphabetNameEq D x y tx.1 ty.1 := by
      have hmem : tx.1∈K := hLeft _ (List.mem_map_of_mem (List.get_mem _ _))
      obtain ⟨j,hj,hp⟩ := List.mem_iff_getElem.mp hmem
      have hpos : j∈printedSemanticKeyPositions D x tx.1 K :=
        (printedSemanticKeyPositions_at D x tx.1 K j).mpr
          ⟨hj,hp ▸ alphabetNameEq_refl D L hc x tx.1⟩
      obtain ⟨hj',hQ⟩ := (printedSemanticKeyPositions_at D y ty.1 J j).mp (hKeyPos ▸ hpos)
      have hXY := hK.get hj hj'
      exact alphabetNameEq_trans D L hc (hp.symm ▸ hXY) (alphabetNameEq_symm D L hc hQ)
    have hi : tx.2.1=ty.2.1 := congrArg (fun t : List ℕ × ℕ × PrintedLetterVector=>t.2.1) hE
    change PrintedSharedTriplesCorrespond D r s hs hlt pa h x y tx ty
    refine ⟨hKey,hi,?_⟩
    by_contra hnw
    obtain ⟨U,V,_,hU,hne⟩ := printedSharedWord_finite_separation D r s hs hlt pa h x y _ _ hnw
    have hZ : W x tx.2.2 (U++K)=W y ty.2.2 (V++J) :=
      congrArg (fun t : List ℕ × ℕ × PrintedLetterVector=>t.2.2) (hT U V hU)
    have hLenU := hU.length_eq
    apply hne
    have hx := printedSuccessorWordProfile_truncate D r s hs hlt pa h x tx.2.2 U K
    have hy := printedSuccessorWordProfile_truncate D r s hs hlt pa h y ty.2.2 V J
    change printedTruncateVector U.length (W x tx.2.2 (U++K))=W x tx.2.2 U at hx
    change printedTruncateVector V.length (W y ty.2.2 (V++J))=W y ty.2.2 V at hy
    rw [hZ,hLenU] at hx
    exact hx.symm.trans hy

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedFields_complete
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

abbrev PrintedPairedFiniteWord {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (s : Rank a) :=
  {p : List (PrintedAlphabetName D s) × List (PrintedAlphabetName D s) //
    List.Forall₂ (AlphabetNameEq D x y) p.1 p.2}

def printedSharedClassKeyLeft {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i : ℕ) :
    PrintedPairedFiniteWord (printedDiagramSpec S) x y s→PrintedRestrictionCode :=
  fun U=>printedLiteralRestriction (printedDiagramSpec S) r s hs hlt p h x
    (printedLiteralSuccessorFields_at S hc E r s p x i) U.1.1

def printedSharedClassKeyRight {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i : ℕ) :
    PrintedPairedFiniteWord (printedDiagramSpec S) x y s→PrintedRestrictionCode :=
  fun U=>printedLiteralRestriction (printedDiagramSpec S) r s hs hlt p h y
    (printedLiteralSuccessorFields_at S hc E r s p y i) U.1.2

theorem printedSharedClass_left_eq_right_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    printedSharedClassKeyLeft S hc E r s hs hlt p h x y i =
      printedSharedClassKeyRight S hc E r s hs hlt p h x y j ↔
      PrintedSharedFieldsCorrespond (printedDiagramSpec S) r s hs hlt p h x y
        (printedLiteralSuccessorFields_at S hc E r s p x i) (printedLiteralSuccessorFields_at S hc E r s p y j) := by
  rw [printedSharedFields_complete (printedDiagramSpec S) L hc r s hs hlt p h _ _]
  exact ⟨fun he U V hp=>congrFun he ⟨(U,V),hp⟩,fun he=>funext (fun U=>he U.1.1 U.1.2 U.2)⟩

/-- On a singleton side (all lower letters shared), every
shared restriction class has at most one actual vertex. -/
theorem printedSharedClass_left_injective_of_no_private {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hAll : ∀ a : PrintedAlphabetName (printedDiagramSpec S) s, a∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    Injective (printedSharedClassKeyLeft S hc E r s hs hlt p h x y) := by
  let D := printedDiagramSpec S
  intro i j he
  let b := printedLiteralSuccessorFields_at S hc E r s p x i
  let c := printedLiteralSuccessorFields_at S hc E r s p x j
  have mate (U : List (PrintedAlphabetName D s)) :
      ∃ V, List.Forall₂ (AlphabetNameEq D x y) U V := by
    induction U with
    | nil => exact ⟨[],.nil⟩
    | cons q qs ih =>
      obtain ⟨m,hm⟩ := hAll q
      obtain ⟨ms,hms⟩ := ih
      exact ⟨m::ms,.cons hm hms⟩
  have hp : Prefix D r.1 x x := (prefixEquivalence L hc D r.1).refl x
  have hFields : PrintedLiteralFieldsCorrespond D x x b c := by
    apply (printedLiteralRestriction_complete D L hc r s hs hlt p h hp b c).mpr
    intro U V hUV
    obtain ⟨V₀,hV₀⟩ := mate U
    have hRow : printedLiteralRestriction D r s hs hlt p h x b U =
        printedLiteralRestriction D r s hs hlt p h x c U := congrFun he ⟨(U,V₀),hV₀⟩
    exact hRow.trans (printedLiteralRestriction_semantic D L hc r s hs hlt p h hp
      (printedLiteralFieldsCorrespond_refl D L hc x c) hUV)
  exact printedRenderedOutput_identifies_slot S hc E r x i j
    (printedConcreteMasterCorpus_successor_readback S hc E r s hs hlt p h x x i j hFields).1
    (printedConcreteMasterCorpus_successor_readback S hc E r s hs hlt p h x x i j hFields).2

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_left_injective_of_no_private
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedMoveHiddenTriples (n : ℕ) (W : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  W.map (fun p=>(p.1,n+p.2.1,p.2.2))

def printedSpliceHiddenNumbered (keep : ℕ→Bool) (n : ℕ)
    (A : NumberedSuccessorBody) (W : List (ℕ×ℕ×List ℕ)) : NumberedSuccessorBody :=
  (A.1,A.2.1,(A.2.2.filter (fun t=>keep t.1)) ++ printedMoveHiddenTriples n W)

theorem printedSpliceHiddenNumbered_legal_same {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D) (r s : Rank a)
    (x : Diagram D) (keep : ℕ→Bool) (A : NumberedSuccessorBody) (W : List (ℕ×ℕ×List ℕ))
    (n m : ℕ) :
    LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (printedSpliceHiddenNumbered keep n A W) ↔
    LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (printedSpliceHiddenNumbered keep m A W) := by
  simp only [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames,printedSpliceHiddenNumbered,
    printedMoveHiddenTriples,List.flatMap_append,List.flatMap_map,List.map_append,List.map_map,Function.comp_def]

theorem printedSpliceHiddenNumbered_injective (keep : ℕ→Bool)
    (A : NumberedSuccessorBody) (W : List (ℕ×ℕ×List ℕ)) (hW : W≠[]) :
    Injective (fun n=>printedSpliceHiddenNumbered keep n A W) := by
  intro n m he
  have hE := congrArg (fun R : NumberedSuccessorBody=>R.2.2) he
  change (A.2.2.filter (fun t=>keep t.1))++printedMoveHiddenTriples n W =
    (A.2.2.filter (fun t=>keep t.1))++printedMoveHiddenTriples m W at hE
  have hEq := congrArg (List.drop (A.2.2.filter (fun t=>keep t.1)).length) hE
  rw [List.drop_left,List.drop_left] at hEq
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons w ws =>
    exact Nat.add_right_cancel (congrArg (fun q : ℕ×ℕ×List ℕ=>q.2.1) (List.cons.inj hEq).1)

set_option maxHeartbeats 1500000 in

theorem printedActualCorpus_hidden_restriction {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent i₀ : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (W : List (ℕ×ℕ×List ℕ)) (hW : W≠[])
    (hHidden : ∀ q∈W, E.read s q.1∉H)
    (hLegal : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x
      (printedSpliceHiddenNumbered (fun n=>decide (E.read s n∈H)) 0 (printedNumberedBodyAt S hc E r s x i₀) W)) :
    let D := printedDiagramSpec S
    ∃ i : ℕ→ℕ, Injective i ∧ ∀ n, printedHasParent (D:=D) p parent (i n) ∧
    printedNumberedBodyAt S hc E r s x (i n)=
      printedSpliceHiddenNumbered (fun n=>decide (E.read s n∈H)) n (printedNumberedBodyAt S hc E r s x i₀) W ∧
    ∀ U : List (PrintedAlphabetName D s), (∀ q∈U, q∈H) →
      printedLiteralRestriction D r s hs hlt p h x (printedLiteralSuccessorFields_at S hc E r s p x (i n)) U =
      printedLiteralRestriction D r s hs hlt p h x (printedLiteralSuccessorFields_at S hc E r s p x i₀) U := by
  let D := printedDiagramSpec S
  let A := printedNumberedBodyAt S hc E r s x i₀
  let keep := fun n=>decide (E.read s n∈H)
  let V := fun n=>printedSpliceHiddenNumbered keep n A W
  have fresh (n : ℕ) : ∃ i, printedHasParent (D:=D) p parent i ∧
      printedNumberedBodyAt S hc E r s x i=V n :=
    printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent _
      ((printedSpliceHiddenNumbered_legal_same D L hc E r s x keep A W n 0).mpr hLegal)
  choose i hi using fresh
  have hI : Injective i := by
    intro n m he
    apply printedSpliceHiddenNumbered_injective keep A W hW
    exact (hi n).2.symm.trans ((congrArg (printedNumberedBodyAt S hc E r s x) he).trans (hi m).2)
  refine ⟨i,hI,fun n=>⟨(hi n).1,(hi n).2,fun U hU=>?_⟩⟩
  let orig := printedLiteralSuccessorFields_at S hc E r s p x i₀
  let rawToField := fun q : ℕ×ℕ×List ℕ => (E.read s q.1,q.2.1,q.2.2.map (E.read r))
  let new := (printedMoveHiddenTriples n W).map rawToField
  have hNew (q : PrintedUpperFieldTriples D r s) (hq : q∈new) : q.1∉H := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hHidden b hb
  have he : printedLiteralSuccessorFields_at S hc E r s p x (i n) =
      (orig.1,orig.2.1,orig.2.2.1,orig.2.2.2.1,
        (orig.2.2.2.2.filter (fun t=>decide (t.1∈H)))++new) := by
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent (i n) (hi n).1,(hi n).2]
    subst orig
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i₀ hPar]
    simp [A,V,printedSpliceHiddenNumbered,rawToField,new,keep,List.map_append,List.filter_map,Function.comp_def]
  rw [he]
  exact printedRestriction_splice_only_hidden_triples D r s hs hlt p h x orig H hH U hU new hNew


theorem printedSharedNamesLeft_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x y : Diagram D) (s : Rank a)
    {u v : PrintedAlphabetName D s} (he : AlphabetNameEq D x x u v)
    (hv : v∈PrintedSharedNamesLeft D x y s) : u∈PrintedSharedNamesLeft D x y s := by
  obtain ⟨w,hw⟩ := hv
  exact ⟨w,alphabetNameEq_trans D L hc he hw⟩

theorem printedPrivateKey_first_exists {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x : Diagram D) (s : Rank a)
    (E : PrintedAlphabetEnumerators D) (H : Set (PrintedAlphabetName D s))
    (hH : ∀ {u v}, AlphabetNameEq D x x u v → v∈H → u∈H)
    (hPrivate : ∃ q : PrintedAlphabetName D s, q∉H) :
    ∃ j, firstAlphabetOccurrence D L hc (E.read s) x j=j ∧ E.read s j∉H := by
  obtain ⟨q,hq⟩ := hPrivate
  obtain ⟨v,rfl⟩ := E.onto s q
  refine ⟨firstAlphabetOccurrence D L hc (E.read s) x v,
    firstAlphabetOccurrence_idempotent D L hc (E.read s) x v,?_⟩
  exact fun hb=>hq (hH (alphabetNameEq_symm D L hc
    (firstAlphabetOccurrence_spec D L hc (E.read s) x v)) hb)

theorem printedSplice_single_hidden_legal {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x : Diagram D) (r s : Rank a)
    (E : PrintedAlphabetEnumerators D) (H : Set (PrintedAlphabetName D s))
    (A : NumberedSuccessorBody)
    (hA : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A)
    (j : ℕ) (hj : firstAlphabetOccurrence D L hc (E.read s) x j=j) (hjP : E.read s j∉H) :
    LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x
      (printedSpliceHiddenNumbered (fun n=>decide (E.read s n∈H)) 0 A [(j,0,[])]) := by
  let B := A.2.2.filter (fun t=>decide (E.read s t.1∈H))
  have hB : (B.map Prod.fst).Nodup := by
    have hSub := ((List.filter_sublist) : B.Sublist A.2.2).map Prod.fst
    exact hSub.nodup hA.1
  have hjB : j∉B.map Prod.fst := by
    intro hh
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hh
    exact hjP (he ▸ of_decide_eq_true (List.mem_filter.mp ht).2)
  constructor
  · change (((B++[(j,0,[])]).map Prod.fst)).Nodup
    rw [List.map_append,List.nodup_append]
    refine ⟨hB,by simp,?_⟩
    intro v hv b hb he
    have hh : b=j := by simpa using hb
    exact hjB ((he.trans hh) ▸ hv)
  · constructor
    · intro k hk
      change k∈(B++[(j,0,[])]).map Prod.fst at hk
      rw [List.map_append,List.mem_append] at hk
      rcases hk with hb|hs
      · apply hA.2.1 k
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
        exact List.mem_map.mpr ⟨t,(List.mem_filter.mp ht).1,rfl⟩
      · have he : k=j := by simpa using hs
        exact he ▸ hj
    · intro k hk
      change k∈A.2.1++(B++[(j,0,[])]).flatMap (fun (t : ℕ×ℕ×List ℕ)=>t.2.2) at hk
      rw [List.flatMap_append] at hk
      have he : ([(j,0,[])] : List (ℕ×ℕ×List ℕ)).flatMap (fun (t : ℕ×ℕ×List ℕ)=>t.2.2)=[] := rfl
      rw [he,List.append_nil] at hk
      apply hA.2.2 k
      rcases List.mem_append.mp hk with hm|hs
      · exact List.mem_append_left _ hm
      · obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hs
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,(List.mem_filter.mp ht).1,hh⟩)

theorem printedSharedClass_left_infinite_at_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (parent i₀ : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (hPrivate : ∃ q : PrintedAlphabetName (printedDiagramSpec S) s,
      q∉PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    ∃ i : ℕ→ℕ, Injective i ∧ ∀ n, printedHasParent (D:=printedDiagramSpec S) p parent (i n) ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y (i n)=
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i₀ := by
  let D := printedDiagramSpec S
  let H := PrintedSharedNamesLeft D x y s
  have hH : ∀ {u v}, AlphabetNameEq D x x u v → v∈H → u∈H :=
    fun {_ _} he hv => printedSharedNamesLeft_semantic D L hc x y s he hv
  obtain ⟨j,hj,hjP⟩ := printedPrivateKey_first_exists D L hc x s E H hH hPrivate
  let A := printedNumberedBodyAt S hc E r s x i₀
  obtain ⟨i,hi,hi'⟩ := printedActualCorpus_hidden_restriction S hc E r s hs hlt p h x parent i₀ hPar H hH
      [(j,0,[])] (by simp) (by intro q hq; simp only [List.mem_singleton] at hq; subst q; exact hjP)
      (printedSplice_single_hidden_legal D L hc x r s E H A (printedNumberedBodyAt_legal S hc E r s x i₀) j hj hjP)
  refine ⟨i,hi,fun n=>⟨(hi' n).1,funext (fun U=>?_ )⟩⟩
  have paired {U V : List (PrintedAlphabetName D s)} (hp : List.Forall₂ (AlphabetNameEq D x y) U V) :
      ∀ q∈U, q∈H := by
    induction hp with
    | nil => simp
    | @cons q v l t he _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨v,he⟩
      · exact ih b hb
  exact (hi' n).2.2 U.1.1 (paired U.2)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_left_infinite_at_parent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedImmediateMarker_shared {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (e f : PrintedAlphabetName D s)
    (he : AlphabetNameEq D x y e f) :
    PrintedSharedLetterTestEq D r s hs hlt p h x y
      (.marker (show printedAllowsMarker D r s from by rw [printedAllowsMarker,h]) e)
      (.marker (show printedAllowsMarker D r s from by rw [printedAllowsMarker,h]) f) := by
  refine ⟨rfl,?_⟩
  intro u v huv
  change (if AlphabetNameEq D x x u e then 1 else 0) =
    (if AlphabetNameEq D y y v f then 1 else 0)
  exact if_congr (printedNameEq_rebase D L hc huv he) rfl rfl

theorem printedParentLift_shared {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s t : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (htr : t.1<r.1) (hts : t.1≤s.1)
    (e f : PrintedAlphabetName D t) (he : AlphabetNameEq D x y e f) :
    PrintedSharedLetterTestEq D r s hs hlt p h x y (printedNameLift D t e r htr.le)
      (printedNameLift D t f r htr.le) := by
  have hne : t≠r := fun hh=> (lt_irrefl _) (hh ▸ htr)
  rw [printedNameLift_successor D t r htr.le hne e ⟨s,hlt⟩ hs p h hts,
      printedNameLift_successor D t r htr.le hne f ⟨s,hlt⟩ hs p h hts]
  exact printedImmediateMarker_shared D L hc r s hs hlt p h x y _ _
    ((printedNameLift_preserves_reflects D x y t s hts e f).mpr he)

def PrintedPairedCatalogueParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ) : Prop :=
  let X := printedCatalogueParentData S hc E r p x i
  let Y := printedCatalogueParentData S hc E r p y j
  X.1=Y.1 ∧ List.Forall₂ (PrintedSharedLetterTestEq (printedDiagramSpec S) r s hs hlt p h x y) X.2 Y.2

theorem printedPairedCatalogueParent_of_common_records {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hCommon : ∀ q, p=some q → q.rank.1.1≤s.1 ∧
      let X := renderedPrintedOutput S hc E x q.rank.1 i
      let Y := renderedPrintedOutput S hc E y q.rank.1 j
      X.label=Y.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) X.word Y.word) :
    PrintedPairedCatalogueParent S hc E r s hs hlt p h x y i j := by
  cases p with
  | none => exact ⟨rfl,.nil⟩
  | some q =>
    obtain ⟨hq,hlabel,hword⟩ := hCommon q rfl
    refine ⟨hlabel,?_⟩
    change List.Forall₂ (PrintedSharedLetterTestEq (printedDiagramSpec S) r s hs hlt (some q) h x y)
      (((renderedPrintedOutput S hc E x q.rank.1 i).word).map
        (fun u=>printedNameLift (printedDiagramSpec S) q.rank.1 u r q.rank.2.le))
      (((renderedPrintedOutput S hc E y q.rank.1 j).word).map
        (fun u=>printedNameLift (printedDiagramSpec S) q.rank.1 u r q.rank.2.le))
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact hword.imp (fun u v he=>printedParentLift_shared (printedDiagramSpec S) L hc
      r s q.rank.1 hs hlt (some q) h x y q.rank.2 hq u v he)

theorem printedNumberedBody_retune {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (j parent m : ℕ) :
    ∃ i, printedHasParent (D:=printedDiagramSpec S) p parent i ∧
      printedNumberedBodyAt S hc E r s x i=(m,(printedNumberedBodyAt S hc E r s x j).2) := by
  apply printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h
  exact printedNumberedBodyAt_legal S hc E r s x j

def PrintedSharedBodyCorrespond {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    (b c : PrintedLiteralSuccessorFields D r s) : Prop :=
  List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h x y) b.2.2.2.1 c.2.2.2.1 ∧
  List.Forall₂ (PrintedSharedTriplesCorrespond D r s hs hlt p h x y)
    (b.2.2.2.2.filter (fun t=>decide (t.1∈PrintedSharedNamesLeft D x y s)))
    (c.2.2.2.2.filter (fun t=>decide (t.1∈PrintedSharedNamesRight D x y s)))

/-- The printed class palette: replacing paired physical parents
and the common integer preserves and reflects each incidence kind.
The comparison is on the actual corpus field restrictions. -/
theorem printedSharedClass_retune_same_incidence {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i₀ p₀ q₀ p₁ q₁ m : ℕ)
    (hi₀ : printedHasParent (D:=printedDiagramSpec S) p p₀ i₀)
    (hOld : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hNew : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁) :
    let Left := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
    let Right := printedSharedClassKeyRight S hc E r s hs hlt p h x y
    ∃ i₁, printedHasParent (D:=printedDiagramSpec S) p p₁ i₁ ∧
      printedNumberedBodyAt S hc E r s x i₁=(m,(printedNumberedBodyAt S hc E r s x i₀).2) ∧
      ((∃ j, printedHasParent (D:=printedDiagramSpec S) p q₀ j ∧ Left i₀=Right j) ↔
        (∃ j, printedHasParent (D:=printedDiagramSpec S) p q₁ j ∧ Left i₁=Right j)) := by
  let D := printedDiagramSpec S
  let field (z : Diagram D) (i : ℕ) := printedLiteralSuccessorFields_at S hc E r s p z i
  let body (z : Diagram D) (i : ℕ) := printedNumberedBodyAt S hc E r s z i
  let Left := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
  let Right := printedSharedClassKeyRight S hc E r s hs hlt p h x y
  have readBody (z : Diagram D) (par i : ℕ) (hp : printedHasParent (D:=D) p par i) :
      (field z i).1=(body z i).1 ∧
       (field z i).2.2.2.1=(body z i).2.1.map (E.read r) ∧
       (field z i).2.2.2.2=(body z i).2.2.map (fun t=>(E.read s t.1,t.2.1,t.2.2.map (E.read r))) := by
    unfold field body
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p z par i hp]
    exact ⟨rfl,rfl,rfl⟩
  have key (i j parX parY : ℕ) (hi : printedHasParent (D:=D) p parX i)
      (hj : printedHasParent (D:=D) p parY j)
      (hp : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y parX parY) :
      Left i=Right j ↔ (body x i).1=(body y j).1 ∧
        PrintedSharedBodyCorrespond D r s hs hlt p h x y (field x i) (field y j) := by
    rw [printedSharedClass_left_eq_right_iff]
    change PrintedSharedFieldsCorrespond D r s hs hlt p h x y (field x i) (field y j) ↔ _
    have hx := printedLiteralSuccessorFields_at_with_parent S hc E r s p x parX i hi
    have hy := printedLiteralSuccessorFields_at_with_parent S hc E r s p y parY j hj
    have hpx : (field x i).2.1=(printedCatalogueParentData S hc E r p x parX).1 ∧
        (field x i).2.2.1=(printedCatalogueParentData S hc E r p x parX).2 := by
      unfold field
      rw [hx]
      exact ⟨rfl,rfl⟩
    have hpy : (field y j).2.1=(printedCatalogueParentData S hc E r p y parY).1 ∧
        (field y j).2.2.1=(printedCatalogueParentData S hc E r p y parY).2 := by
      unfold field
      rw [hy]
      exact ⟨rfl,rfl⟩
    unfold PrintedSharedFieldsCorrespond PrintedSharedBodyCorrespond
    rw [(readBody x parX i hi).1,(readBody y parY j hj).1,hpx.1,hpy.1,hpx.2,hpy.2]
    exact ⟨fun he=>⟨he.1,he.2.2.2⟩,fun he=>⟨he.1,hp.1,hp.2,he.2⟩⟩
  obtain ⟨i₁,hi₁,hR⟩ := printedNumberedBody_retune S hc E r s hs hlt p h x i₀ p₁ m
  change body x i₁=(m,(body x i₀).2) at hR
  have xF : (field x i₁).2.2.2=(field x i₀).2.2.2 := by
    apply Prod.ext
    · rw [(readBody x p₁ i₁ hi₁).2.1,(readBody x p₀ i₀ hi₀).2.1,hR]
    · rw [(readBody x p₁ i₁ hi₁).2.2,(readBody x p₀ i₀ hi₀).2.2,hR]
  have yz (j₀ j₁ q₀ q₁ m₁ : ℕ) (hj₀ : printedHasParent (D:=D) p q₀ j₀)
      (hj₁ : printedHasParent (D:=D) p q₁ j₁)
      (hR : body y j₁=(m₁,(body y j₀).2)) :
      (field y j₁).2.2.2=(field y j₀).2.2.2 := by
    apply Prod.ext
    · rw [(readBody y q₁ j₁ hj₁).2.1,(readBody y q₀ j₀ hj₀).2.1,hR]
    · rw [(readBody y q₁ j₁ hj₁).2.2,(readBody y q₀ j₀ hj₀).2.2,hR]
  have transfer (j₀ j₁ : ℕ) (hj₀ : printedHasParent (D:=D) p q₀ j₀)
      (hj₁ : printedHasParent (D:=D) p q₁ j₁) {m₁}
      (hY : body y j₁=(m₁,(body y j₀).2)) :
      PrintedSharedBodyCorrespond D r s hs hlt p h x y (field x i₁) (field y j₁) ↔
      PrintedSharedBodyCorrespond D r s hs hlt p h x y (field x i₀) (field y j₀) := by
    unfold PrintedSharedBodyCorrespond
    rw [xF,yz j₀ j₁ q₀ q₁ m₁ hj₀ hj₁ hY]
  refine ⟨i₁,hi₁,hR,?_⟩
  constructor
  · rintro ⟨j₀,hj₀,hEq⟩
    obtain ⟨j₁,hj₁,hY⟩ := printedNumberedBody_retune S hc E r s hs hlt p h y j₀ q₁ m
    change body y j₁=(m,(body y j₀).2) at hY
    have hB := ((key i₀ j₀ p₀ q₀ hi₀ hj₀ hOld).mp hEq).2
    exact ⟨j₁,hj₁,(key i₁ j₁ p₁ q₁ hi₁ hj₁ hNew).mpr
      ⟨by rw [hR,hY],(transfer j₀ j₁ hj₀ hj₁ hY).mpr hB⟩⟩
  · rintro ⟨j₁,hj₁,hEq⟩
    obtain ⟨j₀,hj₀,hY⟩ := printedNumberedBody_retune S hc E r s hs hlt p h y j₁ q₀ (body x i₀).1
    change body y j₀=((body x i₀).1,(body y j₁).2) at hY
    have hB := ((key i₁ j₁ p₁ q₁ hi₁ hj₁ hNew).mp hEq).2
    have hRaw : body y j₁=((body y j₁).1,(body y j₀).2) := by rw [hY]
    exact ⟨j₀,hj₀,(key i₀ j₀ p₀ q₀ hi₀ hj₀ hOld).mpr
      ⟨by rw [hY],(transfer j₀ j₁ hj₀ hj₁ hRaw).mp hB⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_retune_same_incidence

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedSharedClasses_actual_split {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (x y : Diagram D) (s : Rank a) (hP : Prefix D s.1 x y) (hSplit : ¬ rosterEq D x y s) :
    (∃ q : PrintedAlphabetName D s, q∉PrintedSharedNamesLeft D x y s) ∨
    (∃ q : PrintedAlphabetName D s, q∉PrintedSharedNamesRight D x y s) := by
  by_contra hn
  have hL : ∀ q : PrintedAlphabetName D s, q∈PrintedSharedNamesLeft D x y s := by
    intro q
    by_contra hq
    exact hn (Or.inl ⟨q,hq⟩)
  have hR : ∀ q : PrintedAlphabetName D s, q∈PrintedSharedNamesRight D x y s := by
    intro q
    by_contra hq
    exact hn (Or.inr ⟨q,hq⟩)
  exact hSplit ((printedBothNameCounterparts_before_or_at D L hc hP).mp ⟨hL,hR⟩)

theorem printedSharedClassKeyLeft_recovers_m {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (he : printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y j) :
    (printedNumberedBodyAt S hc E r s x i).1=(printedNumberedBodyAt S hc E r s x j).1 := by
  have hKey := congrArg Prod.fst (congrFun he ⟨([],[]),.nil⟩)
  exact hKey

theorem printedSharedClass_twoSided_at_every_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ)
    (hP : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀) (m : ℕ) :
    ∃ i j, printedHasParent (D:=printedDiagramSpec S) p p₀ i ∧ printedHasParent (D:=printedDiagramSpec S) p q₀ j ∧
      (printedNumberedBodyAt S hc E r s x i).1=m ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=printedSharedClassKeyRight S hc E r s hs hlt p h x y j := by
  let D := printedDiagramSpec S
  have blank (z : Diagram D) : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) z (m,[],[]) := by
    simp [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames]
  obtain ⟨i,hi,hbi⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x p₀ _ (blank x)
  obtain ⟨j,hj,hbj⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y q₀ _ (blank y)
  refine ⟨i,j,hi,hj,congrArg Prod.fst hbi,(printedSharedClass_left_eq_right_iff S hc E r s hs hlt p h x y i j).mpr ?_⟩
  rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x p₀ i hi,hbi,
    printedLiteralSuccessorFields_at_with_parent S hc E r s p y q₀ j hj,hbj]
  exact ⟨rfl,hP.1,hP.2,.nil,.nil⟩

theorem printedSharedClass_infinitely_many_same_kind {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i₀ p₀ q₀ p₁ q₁ : ℕ)
    (hi₀ : printedHasParent (D:=printedDiagramSpec S) p p₀ i₀)
    (hOld : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hNew : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁) :
    let D := printedDiagramSpec S
    let Left := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
    let Right := printedSharedClassKeyRight S hc E r s hs hlt p h x y
    ∃ i : ℕ→ℕ, Injective (Left ∘ i) ∧ ∀ n, printedHasParent (D:=D) p p₁ (i n) ∧
      ((∃ j, printedHasParent (D:=D) p q₀ j ∧ Left i₀=Right j) ↔
        (∃ j, printedHasParent (D:=D) p q₁ j ∧ Left (i n)=Right j)) := by
  have hEach (m : ℕ) := printedSharedClass_retune_same_incidence S hc E r s hs hlt p h x y i₀ p₀ q₀ p₁ q₁ m hi₀ hOld hNew
  choose i hi using hEach
  refine ⟨i,?_ ,fun m=>⟨(hi m).1,(hi m).2.2⟩⟩
  intro m n hKey
  have he := printedSharedClassKeyLeft_recovers_m S hc E r s hs hlt p h x y (i m) (i n) hKey
  rw [(hi m).2.1,(hi n).2.1] at he
  exact he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_infinitely_many_same_kind
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_twoSided_at_every_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClasses_actual_split

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedParentLift_shared_reflect {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s t : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (hP : Prefix D s.1 x y) (ht : t.1<s.1) (htr : t.1<r.1)
    (e f : PrintedAlphabetName D t)
    (he : PrintedSharedLetterTestEq D r s hs hlt p h x y (printedNameLift D t e r htr.le)
      (printedNameLift D t f r htr.le)) :
    AlphabetNameEq D x y e f := by
  obtain ⟨g,hg⟩ := printedNameCounterpart_below_prefix D hP ht e
  let eₛ := printedNameLift D t e s ht.le
  let fₛ := printedNameLift D t f s ht.le
  let gₛ := printedNameLift D t g s ht.le
  have hp : AlphabetNameEq D x y eₛ gₛ :=
    (printedNameLift_preserves_reflects D x y t s ht.le e g).mpr hg
  have hne : t≠r := fun hh=> (lt_irrefl _) (hh ▸ htr)
  rw [printedNameLift_successor D t r htr.le hne e ⟨s,hlt⟩ hs p h ht.le,
      printedNameLift_successor D t r htr.le hne f ⟨s,hlt⟩ hs p h ht.le] at he
  have heq := he.2 eₛ gₛ hp
  change (if AlphabetNameEq D x x eₛ eₛ then 1 else 0) =
    (if AlphabetNameEq D y y gₛ fₛ then 1 else 0) at heq
  have hf : AlphabetNameEq D y y gₛ fₛ := by
    by_contra hf
    simp [alphabetNameEq_refl D L hc x eₛ,hf] at heq
  exact (printedNameLift_preserves_reflects D x y t s ht.le e f).mp
    (alphabetNameEq_trans D L hc hp hf)

theorem printedSharedClass_recovers_address_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (q : ParentSpec r)
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs (some q))
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) s.1 x y)
    (hq : q.rank.1.1<s.1) (i j : ℕ)
    (he : printedSharedClassKeyLeft S hc E r s hs hlt (some q) h x y i=
      printedSharedClassKeyRight S hc E r s hs hlt (some q) h x y j) :
    let A := renderedPrintedOutput S hc E x q.rank.1 (q.parent i)
    let B := renderedPrintedOutput S hc E y q.rank.1 (q.parent j)
    A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word := by
  let D := printedDiagramSpec S
  have hFields := (printedSharedClass_left_eq_right_iff S hc E r s hs hlt (some q) h x y i j).mp he
  rw [printedLiteralSuccessorFields_at_with_parent S hc E r s (some q) x (q.parent i) i rfl,
      printedLiteralSuccessorFields_at_with_parent S hc E r s (some q) y (q.parent j) j rfl] at hFields
  refine ⟨hFields.2.1,?_⟩
  have hword := hFields.2.2.1
  change List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt (some q) h x y)
    (((renderedPrintedOutput S hc E x q.rank.1 (q.parent i)).word).map
      (fun u=>printedNameLift D q.rank.1 u r q.rank.2.le))
    (((renderedPrintedOutput S hc E y q.rank.1 (q.parent j)).word).map
      (fun u=>printedNameLift D q.rank.1 u r q.rank.2.le)) at hword
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at hword
  exact hword.imp (fun e f hp=>printedParentLift_shared_reflect D L hc r s q.rank.1 hs hlt
    (some q) h x y hP hq q.rank.2 e f hp)

theorem printedSharedClass_compares_only_mated_address_parents {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (q : ParentSpec r)
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs (some q))
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) s.1 x y)
    (hq : q.rank.1.1<s.1) (i j mate : ℕ)
    (hMate :
      let A := renderedPrintedOutput S hc E x q.rank.1 (q.parent i)
      let B := renderedPrintedOutput S hc E y q.rank.1 mate
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (he : printedSharedClassKeyLeft S hc E r s hs hlt (some q) h x y i=
      printedSharedClassKeyRight S hc E r s hs hlt (some q) h x y j) :
    q.parent j=mate := by
  let D := printedDiagramSpec S
  have hp := printedSharedClass_recovers_address_parent S hc E r s hs hlt q h x y hP hq i j he
  apply printedRenderedOutput_identifies_slot S hc E q.rank.1 y
  · exact hp.1.symm.trans hMate.1
  · exact printedAlphabetNameEq_same_right_word D L hc hp.2 hMate.2

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_recovers_address_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_compares_only_mated_address_parents

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def PrintedNextSharedNamesLeft {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D) :
    Set (PrintedAlphabetName D r) :=
  {e | ∃ f, PrintedSharedLetterTestEq D r s hs hlt p h x y e f}

theorem printedImmediateMarker_in_next_shared {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D) (e : PrintedAlphabetName D s)
    (he : e∈PrintedSharedNamesLeft D x y s) :
    (.marker (show printedAllowsMarker D r s from by rw [printedAllowsMarker,h]) e :
      PrintedAlphabetName D r) ∈ PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  obtain ⟨f,hf⟩ := he
  exact ⟨.marker (by rw [printedAllowsMarker,h]) f,printedImmediateMarker_shared D L hc r s hs hlt p h x y e f hf⟩

def PrintedNumberedBodiesShareOnLeft {a : Ordinal.{u}} (D : DiagramSpec a)
    (E : PrintedAlphabetEnumerators D) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    (A B : NumberedSuccessorBody) : Prop :=
  A.1=B.1 ∧
  List.Forall₂ (fun i j=>PrintedSharedLetterTestEq D r s hs hlt p h x y (E.read r i) (E.read r j)) A.2.1 B.2.1 ∧
  List.Forall₂ (fun (u v : ℕ × ℕ × List ℕ) =>
    AlphabetNameEq D x y (E.read s u.1) (E.read s v.1) ∧ u.2.1=v.2.1 ∧
      List.Forall₂ (fun i j=>PrintedSharedLetterTestEq D r s hs hlt p h x y (E.read r i) (E.read r j)) u.2.2 v.2.2)
    A.2.2 B.2.2

set_option maxHeartbeats 1400000 in
theorem printedNumberedBodies_next_shared_counterpart {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    (hS : ∀ e : PrintedAlphabetName D s, e∈PrintedSharedNamesLeft D x y s)
    (A : NumberedSuccessorBody)
    (hA : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A)
    (hR : ∀ j∈numberedUpperNames A, E.read r j∈PrintedNextSharedNamesLeft D r s hs hlt p h x y) :
    ∃ B, LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) y B ∧
      PrintedNumberedBodiesShareOnLeft D E r s hs hlt p h x y A B ∧
      ∀ j∈numberedLowerNames B, E.read s j∈PrintedSharedNamesRight D x y s := by
  let pickS := fun j=>printedFirstNameIndex D L hc E y ((hS (E.read s j)).choose)
  let pickNameR := fun j=>if hj : j∈numberedUpperNames A then (hR j hj).choose else .dummy r
  let pickR := fun j=>printedFirstNameIndex D L hc E y (pickNameR j)
  have canonicalS (j : ℕ) :
      firstAlphabetOccurrence D L hc (E.read s) y (pickS j)=pickS j ∧
      AlphabetNameEq D x y (E.read s j) (E.read s (pickS j)) := by
    obtain ⟨hf,hE⟩ := printedFirstNameIndex_represents D L hc E y ((hS (E.read s j)).choose)
    exact ⟨hf,alphabetNameEq_trans D L hc ((hS (E.read s j)).choose_spec)
      (alphabetNameEq_symm D L hc hE)⟩
  have canonicalR (j : ℕ) : firstAlphabetOccurrence D L hc (E.read r) y (pickR j)=pickR j :=
    (printedFirstNameIndex_represents D L hc E y (pickNameR j)).1
  have preserveR (j : ℕ) (hj : j∈numberedUpperNames A) :
      PrintedSharedLetterTestEq D r s hs hlt p h x y (E.read r j) (E.read r (pickR j)) := by
    have hp := (hR j hj).choose_spec
    have he : pickNameR j=(hR j hj).choose := dif_pos hj
    have hAlias := (printedFirstNameIndex_represents D L hc E y (pickNameR j)).2
    change AlphabetNameEq D y y (E.read r (pickR j)) (pickNameR j) at hAlias
    rw [he] at hAlias
    have sem (v : PrintedAlphabetName D s) :=
      printedSuccessorLetterValue_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl y)
        (hR j hj).choose (E.read r (pickR j)) v v (alphabetNameEq_symm D L hc hAlias) (alphabetNameEq_refl D L hc y v)
    exact ⟨hp.1.trans (sem (.dummy s)).1,fun u v huv=>(hp.2 u v huv).trans (sem v).2⟩
  let F := fun (q : ℕ × ℕ × List ℕ) => (pickS q.1,q.2.1,q.2.2.map pickR)
  let B := (A.1,A.2.1.map pickR,A.2.2.map F)
  have hWord (w : List ℕ) (hw : ∀ j∈w, j∈numberedUpperNames A) :
      List.Forall₂ (fun i j=>PrintedSharedLetterTestEq D r s hs hlt p h x y (E.read r i) (E.read r j))
        w (w.map pickR) := by
    induction w with
    | nil => exact .nil
    | cons j w ih =>
      exact .cons (preserveR j (hw _ (List.mem_cons_self ..))) (ih (fun i hi=>hw _ (List.mem_cons_of_mem _ hi)))
  have hTrip (w : List (ℕ × ℕ × List ℕ)) (hw : ∀ q∈w, q∈A.2.2) :
      List.Forall₂ (fun (u v : ℕ × ℕ × List ℕ) =>
        AlphabetNameEq D x y (E.read s u.1) (E.read s v.1) ∧ u.2.1=v.2.1 ∧
          List.Forall₂ (fun i j=>PrintedSharedLetterTestEq D r s hs hlt p h x y (E.read r i) (E.read r j))
            u.2.2 v.2.2) w (w.map F) := by
    induction w with
    | nil => exact .nil
    | cons t w ih =>
      have hp : ∀ j∈t.2.2, j∈numberedUpperNames A := fun j hj=>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,hw _ (List.mem_cons_self ..),hj⟩)
      exact .cons ⟨(canonicalS t.1).2,rfl,hWord _ hp⟩
        (ih (fun q hq=>hw _ (List.mem_cons_of_mem _ hq)))
  have hKeys : numberedLowerNames B=(numberedLowerNames A).map pickS := by
    simp [B,numberedLowerNames,List.map_map,F,Function.comp_def]
  refine ⟨B,?_ ,⟨rfl,hWord _ (fun j hj=>List.mem_append_left _ hj),hTrip _ (fun _ hq=>hq)⟩,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [hKeys]
      refine List.Nodup.map_on (fun i hi j hj he=>?_) hA.1
      have hx := (canonicalS i).2
      have hy := (canonicalS j).2
      change pickS i=pickS j at he
      rw [he] at hx
      have hEq := alphabetNameEq_trans D L hc hx (alphabetNameEq_symm D L hc hy)
      exact (hA.2.1 i hi).symm.trans (((firstAlphabetOccurrence_eq_iff D L hc (E.read s) x i j).mpr hEq).trans (hA.2.1 j hj))
    · intro i hi
      rw [hKeys] at hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact (canonicalS j).1
    · intro i hi
      change i∈A.2.1.map pickR ++ (A.2.2.map F).flatMap (fun q=>q.2.2) at hi
      rcases List.mem_append.mp hi with hi|hi
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        exact canonicalR j
      · obtain ⟨q,hq,hI⟩ := List.mem_flatMap.mp hi
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
        change i∈p.2.2.map pickR at hI
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hI
        exact canonicalR j
  · intro j hj
    rw [hKeys] at hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨E.read s i,(canonicalS i).2⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedNumberedBodies_next_shared_counterpart

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedForall₂_exists_left {A B : Type*} {R : A→B→Prop} {U : List A} {V : List B}
    (h : List.Forall₂ R U V) : ∀ u∈U, ∃ v∈V, R u v := by
  induction h with
  | nil => simp
  | @cons u v us vs he _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hh
    · exact ⟨v,List.mem_cons_self ..,he⟩
    · obtain ⟨q,hq,hR⟩ := ih p hh
      exact ⟨q,List.mem_cons_of_mem _ hq,hR⟩

set_option maxHeartbeats 1800000 in
theorem printedSharedClass_on_singleton_side_iff_next_body {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i p₀ q₀ : ℕ)
    (hi : printedHasParent (D:=printedDiagramSpec S) p p₀ i)
    (hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hAll : ∀ q : PrintedAlphabetName (printedDiagramSpec S) s, q∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    let D := printedDiagramSpec S
    let A := printedNumberedBodyAt S hc E r s x i
    (∃ j, printedHasParent (D:=D) p q₀ j ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔
    ∀ k∈numberedUpperNames A, E.read r k∈PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  let D := printedDiagramSpec S
  let A := printedNumberedBodyAt S hc E r s x i
  let nr := E.read r
  let ns := E.read s
  let F := fun (t : ℕ×ℕ×List ℕ)=>(ns t.1,t.2.1,t.2.2.map nr)
  let px := printedCatalogueParentData S hc E r p x p₀
  let py := printedCatalogueParentData S hc E r p y q₀
  let H := PrintedSharedLetterTestEq D r s hs hlt p h x y
  have hX :
      printedLiteralSuccessorFields_at S hc E r s p x i=(A.1,px.1,px.2,A.2.1.map nr,A.2.2.map F) :=
    printedLiteralSuccessorFields_at_with_parent S hc E r s p x p₀ i hi
  have ex (j : ℕ) (hj : printedHasParent (D:=D) p q₀ j) :
      let B := printedNumberedBodyAt S hc E r s y j
      printedLiteralSuccessorFields_at S hc E r s p y j=(B.1,py.1,py.2,B.2.1.map nr,B.2.2.map F) :=
    printedLiteralSuccessorFields_at_with_parent S hc E r s p y q₀ j hj
  let lKeep := fun t : PrintedUpperFieldTriples D r s=>decide (t.1∈PrintedSharedNamesLeft D x y s)
  let rKeep := fun t : PrintedUpperFieldTriples D r s=>decide (t.1∈PrintedSharedNamesRight D x y s)
  have leftFilter : (A.2.2.map F).filter lKeep=A.2.2.map F := by
    apply List.filter_eq_self.mpr
    intro q hq
    exact decide_eq_true (hAll q.1)
  constructor
  · rintro ⟨j,hj,he⟩ k hk
    have hF := (printedSharedClass_left_eq_right_iff S hc E r s hs hlt p h x y i j).mp he
    rw [hX,ex j hj] at hF
    change k∈A.2.1++A.2.2.flatMap (fun t : ℕ×ℕ×List ℕ=>t.2.2) at hk
    rcases List.mem_append.mp hk with hm|ht
    · have hw : List.Forall₂ H (A.2.1.map nr) ((printedNumberedBodyAt S hc E r s y j).2.1.map nr) := hF.2.2.2.1
      obtain ⟨q,_,hq⟩ := printedForall₂_exists_left hw _ (List.mem_map.mpr ⟨k,hm,rfl⟩)
      exact ⟨q,hq⟩
    · obtain ⟨u,hu,hk⟩ := List.mem_flatMap.mp ht
      have hTrip : List.Forall₂ (PrintedSharedTriplesCorrespond D r s hs hlt p h x y)
          ((A.2.2.map F).filter lKeep) (((printedNumberedBodyAt S hc E r s y j).2.2.map F).filter rKeep) :=
        hF.2.2.2.2
      rw [leftFilter] at hTrip
      obtain ⟨v,_,hv⟩ := printedForall₂_exists_left hTrip (F u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
      have hw : List.Forall₂ H (u.2.2.map nr) v.2.2 := hv.2.2
      obtain ⟨q,_,hq⟩ := printedForall₂_exists_left hw _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
      exact ⟨q,hq⟩
  · intro hNext
    obtain ⟨B,hLeg,hBody,hShared⟩ := printedNumberedBodies_next_shared_counterpart D L hc E r s hs hlt p h x y hAll A
      (printedNumberedBodyAt_legal S hc E r s x i) hNext
    obtain ⟨j,hj,hBj⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y q₀ B hLeg
    refine ⟨j,hj,(printedSharedClass_left_eq_right_iff S hc E r s hs hlt p h x y i j).mpr ?_⟩
    rw [hX,ex j hj,hBj]
    refine ⟨hBody.1,hPar.1,hPar.2,?_ ,?_⟩
    · change List.Forall₂ H (A.2.1.map nr) (B.2.1.map nr)
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      exact hBody.2.1
    · have rightFilter : (B.2.2.map F).filter rKeep=B.2.2.map F := by
        apply List.filter_eq_self.mpr
        intro q hq
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
        exact decide_eq_true (hShared t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩))
      change List.Forall₂ (PrintedSharedTriplesCorrespond D r s hs hlt p h x y)
        ((A.2.2.map F).filter lKeep) ((B.2.2.map F).filter rKeep)
      rw [leftFilter,rightFilter,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      refine hBody.2.2.imp (fun u v huv=>⟨huv.1,huv.2.1,?_⟩)
      change List.Forall₂ H (u.2.2.map nr) (v.2.2.map nr)
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      exact huv.2.2

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_on_singleton_side_iff_next_body

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedNextSharedNamesLeft_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    {e f : PrintedAlphabetName D r} (he : AlphabetNameEq D x x e f)
    (hf : f∈PrintedNextSharedNamesLeft D r s hs hlt p h x y) :
    e∈PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  obtain ⟨g,hg⟩ := hf
  have sem (w : PrintedAlphabetName D s) := printedSuccessorLetterValue_semantic D L hc r s hs hlt p h
    ((prefixEquivalence L hc D r.1).refl x) e f w w he (alphabetNameEq_refl D L hc x w)
  exact ⟨g,(sem (.dummy s)).1.trans hg.1,fun u v huv=>(sem u).2.trans (hg.2 u v huv)⟩

set_option maxHeartbeats 1700000 in
theorem printedSharedClass_singleton_twoSided_iff_word {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i p₀ q₀ : ℕ)
    (hi : printedHasParent (D:=printedDiagramSpec S) p p₀ i)
    (hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hAll : ∀ q : PrintedAlphabetName (printedDiagramSpec S) s, q∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    let D := printedDiagramSpec S
    (∃ j, printedHasParent (D:=D) p q₀ j ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔
    ∀ e∈(renderedPrintedOutput S hc E x r i).word, e∈PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  let D := printedDiagramSpec S
  let B' := PrintedNextSharedNamesLeft D r s hs hlt p h x y
  let A := printedNumberedBodyAt S hc E r s x i
  let P := printedCatalogueParentData S hc E r p x p₀
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  have hWord : (renderedPrintedOutput S hc E x r i).word =
      P.2++A.2.1.map (E.read r)++A.2.2.flatMap (fun t : ℕ×ℕ×List ℕ=>
        (.marker mark (E.read s t.1) : PrintedAlphabetName D r)::t.2.2.map (E.read r)) := by
    rw [renderedPrintedOutput_exact_successor_fields S hc E r s hs hlt p h mark x i,
      printedLiteralSuccessorFields_at_with_parent S hc E r s p x p₀ i hi]
    simp only [printedRenderLiteralSuccessor,List.flatMap_map,Function.comp_def,A,P,List.append_assoc]
  have hk :
      (∃ j, printedHasParent (D:=D) p q₀ j ∧
        printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
          printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔
      ∀ k∈numberedUpperNames A, E.read r k∈B' :=
    printedSharedClass_on_singleton_side_iff_next_body S hc E r s hs hlt p h x y i p₀ q₀ hi hPar hAll
  change (∃ j, printedHasParent (D:=D) p q₀ j ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔
    ∀ e∈(renderedPrintedOutput S hc E x r i).word, e∈B'
  rw [hk,hWord]
  constructor
  · intro hu e he
    rcases List.mem_append.mp he with hp|hRest
    · rcases List.mem_append.mp hp with hp|hm
      · obtain ⟨f,_,hf⟩ := printedForall₂_exists_left hPar.2 _ hp
        exact ⟨f,hf⟩
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        exact hu j (List.mem_append_left _ hj)
    · obtain ⟨t,ht,hElement⟩ := List.mem_flatMap.mp hRest
      rcases List.mem_cons.mp hElement with rfl|hv
      · exact printedImmediateMarker_in_next_shared D L hc r s hs hlt p h x y (E.read s t.1) (hAll _)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
        exact hu j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,hj⟩))
  · intro hu j hj
    rcases List.mem_append.mp hj with hm|ht
    · exact hu _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,hm,rfl⟩)))
    · obtain ⟨t,ht,hj⟩ := List.mem_flatMap.mp ht
      exact hu _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨t,ht,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)⟩))

theorem printedSharedClass_singleton_oneSided_at_parent_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ)
    (hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hAll : ∀ q : PrintedAlphabetName (printedDiagramSpec S) s, q∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    let D := printedDiagramSpec S
    (∃ i, printedHasParent (D:=D) p p₀ i ∧ ¬∃ j, printedHasParent (D:=D) p q₀ j ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔
    ∃ e : PrintedAlphabetName D r, e∉PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  let D := printedDiagramSpec S
  let B' := PrintedNextSharedNamesLeft D r s hs hlt p h x y
  constructor
  · rintro ⟨i,hi,hNo⟩
    by_contra hn
    exact hNo ((printedSharedClass_singleton_twoSided_iff_word S hc E r s hs hlt p h x y i p₀ q₀ hi hPar hAll).mpr
      (fun e he=>by by_contra hg; exact hn ⟨e,hg⟩))
  · rintro ⟨e,he⟩
    let j := printedFirstNameIndex D L hc E x e
    have hF := printedFirstNameIndex_represents D L hc E x e
    have hLeg : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (0,[j],[]) := by
      simp [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames,j,hF.1]
    obtain ⟨i,hi,hA⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x p₀ _ hLeg
    refine ⟨i,hi,fun hMate=>he (?_ : e∈B')⟩
    have hUpper := (printedSharedClass_on_singleton_side_iff_next_body S hc E r s hs hlt p h x y i p₀ q₀ hi hPar hAll).mp hMate
    have hj : j∈numberedUpperNames (printedNumberedBodyAt S hc E r s x i) := by
      rw [hA]
      simp [numberedUpperNames]
    exact printedNextSharedNamesLeft_semantic D L hc r s hs hlt p h x y
      (alphabetNameEq_symm D L hc hF.2) (hUpper j hj)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_singleton_twoSided_iff_word
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_singleton_oneSided_at_parent_iff

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

abbrev PrintedOneSideTestWords {a : Ordinal.{u}} (D : DiagramSpec a) (s : Rank a)
    (H : Set (PrintedAlphabetName D s)) :=
  {U : List (PrintedAlphabetName D s) // ∀ q∈U, q∈H}

def printedOneSideClassKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (i : ℕ) : PrintedOneSideTestWords (printedDiagramSpec S) s H→PrintedRestrictionCode :=
  fun U=>printedLiteralRestriction (printedDiagramSpec S) r s hs hlt p h x
    (printedLiteralSuccessorFields_at S hc E r s p x i) U.1

theorem printedOneSideClass_infinite_members_at_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (hPrivate : ∃ q : PrintedAlphabetName (printedDiagramSpec S) s, q∉H)
    (parent i₀ : ℕ) (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀) :
    ∃ i : ℕ→ℕ, Injective i ∧ ∀ n, printedHasParent (D:=printedDiagramSpec S) p parent (i n) ∧
      printedOneSideClassKey S hc E r s hs hlt p h x H (i n)=
      printedOneSideClassKey S hc E r s hs hlt p h x H i₀ := by
  let D := printedDiagramSpec S
  obtain ⟨j,hj,hjP⟩ := printedPrivateKey_first_exists D L hc x s E H hH hPrivate
  let A := printedNumberedBodyAt S hc E r s x i₀
  obtain ⟨i,hi,hi'⟩ := printedActualCorpus_hidden_restriction S hc E r s hs hlt p h x parent i₀ hPar H hH
      [(j,0,[])] (by simp) (by intro q hq; simp only [List.mem_singleton] at hq; subst q; exact hjP)
      (printedSplice_single_hidden_legal D L hc x r s E H A (printedNumberedBodyAt_legal S hc E r s x i₀) j hj hjP)
  exact ⟨i,hi,fun n=>⟨(hi' n).1,funext (fun U=>(hi' n).2.2 U.1 U.2)⟩⟩

theorem printedOneSideClass_infinite_classes_at_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (parent : ℕ) :
    ∃ i : ℕ→ℕ, Injective (printedOneSideClassKey S hc E r s hs hlt p h x H ∘ i) ∧
      ∀ n, printedHasParent (D:=printedDiagramSpec S) p parent (i n) := by
  let D := printedDiagramSpec S
  have blank (n : ℕ) : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (n,[],[]) := by
    simp [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames]
  have donor (n : ℕ) := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent _ (blank n)
  choose i hi using donor
  refine ⟨i,?_ ,fun n=>(hi n).1⟩
  intro n m he
  have he' := congrArg Prod.fst (congrFun he ⟨[],by simp⟩)
  change (printedNumberedBodyAt S hc E r s x (i n)).1=(printedNumberedBodyAt S hc E r s x (i m)).1 at he'
  rw [(hi n).2,(hi m).2] at he'
  exact he'

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOneSideClass_infinite_members_at_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedOneSideClass_infinite_classes_at_parent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 1600000 in
theorem printedOneSideClass_extra_recovers_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (q : ParentSpec r)
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs (some q))
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (ht : q.rank.1.1≤s.1)
    (hLift : ∀ e : PrintedAlphabetName (printedDiagramSpec S) q.rank.1,
      printedNameLift (printedDiagramSpec S) q.rank.1 e s ht∈H)
    {i j : ℕ}
    (he : printedOneSideClassKey S hc E r s hs hlt (some q) h x H i=
      printedOneSideClassKey S hc E r s hs hlt (some q) h x H j) :
    q.parent i=q.parent j := by
  let D := printedDiagramSpec S
  let t := q.rank.1
  let A := renderedPrintedOutput S hc E x t (q.parent i)
  let B := renderedPrintedOutput S hc E x t (q.parent j)
  let liftₛ := fun e : PrintedAlphabetName D t=>printedNameLift D t e s ht
  let liftᵣ := fun e : PrintedAlphabetName D t=>printedNameLift D t e r q.rank.2.le
  have fields (k : ℕ) := printedLiteralSuccessorFields_at_with_parent S hc E r s (some q) x (q.parent k) k rfl
  have hRestriction (U : List (PrintedAlphabetName D s)) (hU : ∀ e∈U,e∈H) :=
    congrFun he (⟨U,hU⟩ : PrintedOneSideTestWords D s H)
  have hLabel : A.label=B.label := by
    have hEq := congrArg (fun w : PrintedRestrictionCode=>w.2.1) (hRestriction [] (by simp))
    change (printedLiteralSuccessorFields_at S hc E r s (some q) x i).2.1=
      (printedLiteralSuccessorFields_at S hc E r s (some q) x j).2.1 at hEq
    rw [fields i,fields j] at hEq
    exact hEq
  have hWord (U : List (PrintedAlphabetName D s)) (hU : ∀ e∈U,e∈H) :
      printedSuccessorWordProfile D r s hs hlt (some q) h x (A.word.map liftᵣ) U =
      printedSuccessorWordProfile D r s hs hlt (some q) h x (B.word.map liftᵣ) U := by
    have hEq := congrArg (fun w : PrintedRestrictionCode=>w.2.2.1) (hRestriction U hU)
    change printedSuccessorWordProfile D r s hs hlt (some q) h x
        (printedLiteralSuccessorFields_at S hc E r s (some q) x i).2.2.1 U =
      printedSuccessorWordProfile D r s hs hlt (some q) h x
        (printedLiteralSuccessorFields_at S hc E r s (some q) x j).2.2.1 U at hEq
    rw [fields i,fields j] at hEq
    exact hEq
  apply printedRenderedOutput_identifies_slot S hc E t x (q.parent i) (q.parent j) hLabel
  have hl : A.word.length=B.word.length := by
    have hh := congrArg List.length (hWord [] (by simp))
    simpa only [printedSuccessorWordProfile,List.length_map] using hh
  apply List.forall₂_of_length_eq_of_get hl
  intro n hn hn'
  let e := A.word.get ⟨n,hn⟩
  let f := B.word.get ⟨n,hn'⟩
  let U := [liftₛ e]
  have hU : ∀ v∈U, v∈H := by
    intro v hv
    have hv' : v=liftₛ e := by simpa [U] using hv
    exact hv'.symm ▸ hLift e
  have heq := congrArg (fun l : PrintedLetterVector => l[n]?) (hWord U hU)
  simp only [printedSuccessorWordProfile,List.getElem?_map,List.getElem?_eq_getElem hn,
    List.getElem?_eq_getElem hn',Option.map_some,Option.some.injEq] at heq
  have hRead := congrArg Prod.snd heq
  change [printedSuccessorLetterValue D r s hs hlt (some q) h x (liftᵣ e) (liftₛ e)]=
    [printedSuccessorLetterValue D r s hs hlt (some q) h x (liftᵣ f) (liftₛ e)] at hRead
  have hne : t≠r := fun hh=>ne_of_lt q.rank.2 (congrArg Subtype.val hh)
  unfold liftᵣ at hRead
  rw [printedNameLift_successor D t r q.rank.2.le hne e ⟨s,hlt⟩ hs (some q) h ht,
      printedNameLift_successor D t r q.rank.2.le hne f ⟨s,hlt⟩ hs (some q) h ht] at hRead
  change [(if AlphabetNameEq D x x (liftₛ e) (liftₛ e) then 1 else 0)] =
    [(if AlphabetNameEq D x x (liftₛ e) (liftₛ f) then 1 else 0)] at hRead
  have hf : AlphabetNameEq D x x (liftₛ e) (liftₛ f) := by
    by_contra hf
    simp [hf,alphabetNameEq_refl D L hc x (liftₛ e)] at hRead
  exact (printedNameLift_preserves_reflects D x x t s ht e f).mp hf

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOneSideClass_extra_recovers_parent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

structure PrintedExtraRoster {V : Type v} {K : Type w} (key : V→K) where
  equiv : ℕ × ℕ ≃ V
  key_iff : ∀ n m, key (equiv n)=key (equiv m) ↔ n.1=m.1

def printedExtraRoster_of_countable {V : Type v} {K : Type w} [Countable V]
    (key : V→K) (hK : Infinite (range key))
    (hV : ∀ c : range key, Infinite {v : V // key v=c.1}) :
    PrintedExtraRoster key := by
  let K' := range key
  letI : Countable K' := (Set.countable_range key).to_subtype
  letI := Encodable.ofCountable K'
  letI := Denumerable.ofEncodableOfInfinite K'
  let e : ℕ ≃ K' := (Denumerable.eqv K').symm
  let root : V→K' := fun v=>⟨key v,mem_range_self v⟩
  let fiber (c : K') : ℕ ≃ {v : V // root v=c} := by
    letI := hV c
    letI := Encodable.ofCountable {v : V // key v=c.1}
    letI := Denumerable.ofEncodableOfInfinite {v : V // key v=c.1}
    exact (Denumerable.eqv _).symm.trans (Equiv.subtypeEquivRight (fun _=>⟨Subtype.ext,congrArg Subtype.val⟩))
  let f := (Equiv.sigmaEquivProd ℕ ℕ).symm.trans ((Equiv.sigmaCongr e (fun n=>fiber (e n))).trans (Equiv.sigmaFiberEquiv root))
  refine ⟨f,fun n m=>?_⟩
  have read (p : ℕ×ℕ) : root (f p)=e p.1 := (fiber (e p.1) p.2).2
  constructor
  · intro he
    have hh : root (f n)=root (f m) := Subtype.ext he
    exact e.injective ((read n).symm.trans (hh.trans (read m)))
  · intro he
    exact congrArg Subtype.val ((read n).trans ((congrArg e he).trans (read m).symm))

def printedPhysicalExtraRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S))
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (hPrivate : ∃ q : PrintedAlphabetName (printedDiagramSpec S) s, q∉H)
    (parent : ℕ) :
    PrintedExtraRoster
      (fun i : {i : ℕ // printedHasParent (D:=printedDiagramSpec S) p parent i}=>
        printedOneSideClassKey S hc E r s hs hlt p h x H i.1) := by
  let D := printedDiagramSpec S
  let V := {i : ℕ // printedHasParent (D:=D) p parent i}
  let key := printedOneSideClassKey S hc E r s hs hlt p h x H
  let key' := fun i : V=>key i.1
  have hK : Infinite (range key') := by
    obtain ⟨f,hf,hPar⟩ := printedOneSideClass_infinite_classes_at_parent S hc E r s hs hlt p h x H parent
    let g (n : ℕ) : range key' := ⟨key (f n),⟨⟨f n,hPar n⟩,rfl⟩⟩
    exact Infinite.of_injective g (fun i j he=>hf (congrArg Subtype.val he))
  have hV (c : range key') : Infinite {v : V // key' v=c.1} := by
    obtain ⟨v,hv⟩ := c.2
    obtain ⟨f,hf,hPar⟩ := printedOneSideClass_infinite_members_at_parent S hc E r s hs hlt p h x H hH hPrivate parent v.1 v.2
    let g (n : ℕ) : {v : V // key' v=c.1} := ⟨⟨f n,(hPar n).1⟩,(hPar n).2.trans hv⟩
    exact Infinite.of_injective g (fun i j he=>hf (congrArg (fun v : {v : V // key' v=c.1}=>v.1.1) he))
  exact printedExtraRoster_of_countable key' hK hV

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalExtraRoster

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedPhysicalClassCommon_cross_edge {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i i' j j' : ℕ)
    (hKey : printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
      printedSharedClassKeyRight S hc E r s hs hlt p h x y i')
    (hLabel : (renderedPrintedOutput S hc E x s j).label=(renderedPrintedOutput S hc E y s j').label)
    (hWord : List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y)
      (renderedPrintedOutput S hc E x s j).word (renderedPrintedOutput S hc E y s j').word) :
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i) : ℕ→Bool) j=
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T y r i') : ℕ→Bool) j' := by
  rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i j,
      printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h y i' j']
  simp only [printedCorpusSuccessorBit]
  rw [hLabel]
  let P : PrintedPairedFiniteWord (printedDiagramSpec S) x y s :=
    ⟨((renderedPrintedOutput S hc E x s j).word,(renderedPrintedOutput S hc E y s j').word),hWord⟩
  exact congrArg (T r (renderedPrintedOutput S hc E y s j').label) (congrFun hKey P)

theorem printedPhysicalClassCommon_same_side_edge {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i i' j : ℕ)
    (hKey : printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i')
    (hWord : ∀ e∈(renderedPrintedOutput S hc E x s j).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i) : ℕ→Bool) j=
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i') : ℕ→Bool) j := by
  let D := printedDiagramSpec S
  have mate (W : List (PrintedAlphabetName D s))
      (hW : ∀ e∈W, e∈PrintedSharedNamesLeft D x y s) :
      ∃ V, List.Forall₂ (AlphabetNameEq D x y) W V := by
    induction W with
    | nil => exact ⟨[],.nil⟩
    | cons e w ih =>
      obtain ⟨f,hf⟩ := hW e (List.mem_cons_self ..)
      obtain ⟨v,hv⟩ := ih (fun e he=>hW e (List.mem_cons_of_mem _ he))
      exact ⟨f::v,.cons hf hv⟩
  obtain ⟨W,hW⟩ := mate _ hWord
  rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i j,
      printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i' j]
  let P : PrintedPairedFiniteWord D x y s :=
    ⟨((renderedPrintedOutput S hc E x s j).word,W),hW⟩
  exact congrArg (T r (renderedPrintedOutput S hc E x s j).label) (congrFun hKey P)

theorem printedPhysicalExtraCommon_edge {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (i i' j : ℕ)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hKey : printedOneSideClassKey S hc E r s hs hlt p h x H i=
      printedOneSideClassKey S hc E r s hs hlt p h x H i')
    (hWord : ∀ e∈(renderedPrintedOutput S hc E x s j).word, e∈H) :
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i) : ℕ→Bool) j=
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i') : ℕ→Bool) j := by
  rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i j,
      printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i' j]
  exact congrArg (T r (renderedPrintedOutput S hc E x s j).label) (congrFun hKey ⟨_,hWord⟩)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassCommon_cross_edge
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassCommon_same_side_edge
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalExtraCommon_edge

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedListMates_of_all_shared {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) (W : List (PrintedAlphabetName D r))
    (hW : ∀ e∈W, e∈PrintedSharedNamesLeft D x y r) :
    ∃ V, List.Forall₂ (AlphabetNameEq D x y) W V := by
  induction W with
  | nil => exact ⟨[],.nil⟩
  | cons e w ih =>
    obtain ⟨f,hf⟩ := hW e (List.mem_cons_self ..)
    obtain ⟨v,hv⟩ := ih (fun e he=>hW e (List.mem_cons_of_mem _ he))
    exact ⟨f::v,.cons hf hv⟩

theorem printedBottomSlot_common_iff_word {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) (i : ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    (∃ j, vertexEq D (C x) (C y) r i j) ↔
      ∀ e∈(renderedPrintedOutput S hc E x r i).word, e∈PrintedSharedNamesLeft D x y r := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  constructor
  · rintro ⟨j,he⟩ e hm
    have hWords := (printedBaseCorpus_vertex_readback S hc tag E Q T r hr h x y i j he).2
    obtain ⟨f,_,hf⟩ := printedForall₂_exists_left hWords e hm
    exact ⟨f,hf⟩
  · intro hAll
    let A := printedWordBodyRoster D L hc (E.read r) Unit x i
    let W := A.2.2.map (E.read r)
    have he : (renderedPrintedOutput S hc E x r i).word=W := by
      rw [renderedPrintedOutput_base_data S hc E r hr h x i]
      rfl
    rw [he] at hAll
    obtain ⟨V,hV⟩ := printedListMates_of_all_shared D x y r W hAll
    let J := printedCanonicalTestNumbers D L hc E y V
    obtain ⟨hJ,hy⟩ := printedCanonicalTestNumbers_spec D L hc E y V
    let B := printedWordBodyRoster D L hc (E.read r) Unit y
    have hBody : (((),A.2.1,J) : NumberedWordBody Unit)∈range B := by
      rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit y).2]
      exact hJ
    obtain ⟨j,hj⟩ := hBody
    refine ⟨j,(vertexEq_shapeCast D (C x) (C y) r _ h i j).mpr ?_⟩
    change Eq.mp (congrArg Shape.Entry h) (C x r i)=Eq.mp (congrArg Shape.Entry h) (C y r j)
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h x i,
      printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h y j]
    unfold printedCorpusBottom
    apply (printedBottomBodyReal_complete S E Q r hr h x y _ _).mpr
    change A.2.1=(B j).2.1 ∧ List.Forall₂ (AlphabetNameEq D x y) W ((B j).2.2.map (E.read r))
    rw [hj]
    exact ⟨rfl,printedForall₂_alphabet_rebase_words D L hc hV
      ((List.forall₂_same).mpr (fun e he=>alphabetNameEq_refl D L hc x e)) hy⟩

theorem printedBottomRoster_common_infinite {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    Infinite {i : ℕ // ∃ j, vertexEq D (C x) (C y) r i j} := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let R := printedWordBodyRoster D L hc (E.read r) Unit x
  have has (m : ℕ) : (((),m,[]) : NumberedWordBody Unit)∈range R := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    simp [LegalNumberedWordBody]
  choose f hf using has
  have word (m : ℕ) : (renderedPrintedOutput S hc E x r (f m)).word=[] := by
    rw [renderedPrintedOutput_base_data S hc E r hr h x (f m)]
    change (renderPrintedBottom E (R (f m))).word=[]
    rw [hf m]
    rfl
  let g (m : ℕ) : {i : ℕ // ∃ j, vertexEq D (C x) (C y) r i j } :=
    ⟨f m,(printedBottomSlot_common_iff_word S hc tag E Q T r hr h x y _).mpr (by simp [word m])⟩
  have hg : Injective g := by
    intro m n he
    have he' := congrArg R (congrArg Subtype.val he)
    change R (f m)=R (f n) at he'
    rw [hf m,hf n] at he'
    exact congrArg (fun b : NumberedWordBody Unit=>b.2.1) he'
  exact Infinite.of_injective g hg

theorem printedBottomRoster_private_infinite_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    Infinite {i : ℕ // ¬∃ j, vertexEq D (C x) (C y) r i j} ↔
      ∃ e : PrintedAlphabetName D r, e∉PrintedSharedNamesLeft D x y r := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let R := printedWordBodyRoster D L hc (E.read r) Unit x
  constructor
  · intro hInf
    letI := hInf
    obtain ⟨i⟩ := (inferInstance : Nonempty {i : ℕ // ¬∃ j, vertexEq D (C x) (C y) r i j})
    by_contra h
    apply i.2
    apply (printedBottomSlot_common_iff_word S hc tag E Q T r hr ‹_› x y i.1).mpr
    exact fun e he=>by by_contra hh; exact h ⟨e,hh⟩
  · rintro ⟨e,he⟩
    let n := printedFirstNameIndex D L hc E x e
    have hName := printedFirstNameIndex_represents D L hc E x e
    have hOff : E.read r n∉PrintedSharedNamesLeft D x y r := fun hV=>
      he (printedSharedNamesLeft_semantic D L hc x y r (alphabetNameEq_symm D L hc hName.2) hV)
    have has (m : ℕ) : (((),m,[n]) : NumberedWordBody Unit)∈range R := by
      rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
      simp [LegalNumberedWordBody,n,hName.1]
    choose f hf using has
    have word (m : ℕ) : (renderedPrintedOutput S hc E x r (f m)).word=[E.read r n] := by
      rw [renderedPrintedOutput_base_data S hc E r hr h x (f m)]
      change (renderPrintedBottom E (R (f m))).word=[E.read r n]
      rw [hf m]
      rfl
    let g (m : ℕ) : {i : ℕ // ¬∃ j, vertexEq D (C x) (C y) r i j } := ⟨f m,fun hV=>hOff
      ((printedBottomSlot_common_iff_word S hc tag E Q T r hr h x y _).mp hV _ (by rw [word m]; simp))⟩
    have hg : Injective g := by
      intro m n' he
      have he' := congrArg R (congrArg Subtype.val he)
      change R (f m)=R (f n') at he'
      rw [hf m,hf n'] at he'
      exact congrArg (fun b : NumberedWordBody Unit=>b.2.1) he'
    exact Infinite.of_injective g hg

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedBottomSlot_common_iff_word
#print axioms InvariantsUniversality.Chapter4.Interval.printedBottomRoster_common_infinite
#print axioms InvariantsUniversality.Chapter4.Interval.printedBottomRoster_private_infinite_iff

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedName_mem_next_shared_of_shared {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x y : Diagram D)
    (hP : Prefix D r.1 x y) (e : PrintedAlphabetName D r)
    (he : e∈PrintedSharedNamesLeft D x y r) :
    e∈PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  obtain ⟨f,hf⟩ := he
  have read (u v : PrintedAlphabetName D s) (huv : AlphabetNameEq D x y u v) :=
    printedSuccessorLetterValue_semantic D L hc r s hs hlt p h hP e f u v hf huv
  exact ⟨f,(read (.dummy s) (.dummy s) ⟨rfl,rfl,trivial⟩).1,fun u v huv=>(read u v huv).2⟩

set_option maxHeartbeats 1700000 in
theorem printedSuccessorSlot_common_iff_word_at_paired_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (i p₀ q₀ : ℕ) (hi : printedHasParent (D:=printedDiagramSpec S) p p₀ i)
    (hParent : ∀ q, p=some q→
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) q.rank.1 p₀ q₀) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    (∃ j, printedHasParent (D:=D) p q₀ j ∧ vertexEq D (C x) (C y) r i j) ↔
      ∀ e∈(renderedPrintedOutput S hc E x r i).word, e∈PrintedSharedNamesLeft D x y r := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let Read (t : Rank a) (ht : t.1≤r.1) :=
    (printedCorpusRankInterface_of_trials S hc tag E Q T hT t x y (fun u hu=>hP u (hu.trans_le ht))).readback
  have hEarlier := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT r.1 x y).mpr hP
  have hAll (e : PrintedAlphabetName D s) : e∈PrintedSharedNamesLeft D x y s :=
    printedNameCounterpart_below_prefix D hP hlt e
  have hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀ := by
    apply printedPairedCatalogueParent_of_common_records S hc E r s hs hlt p h x y p₀ q₀
    intro q hq
    have hLe : q.rank.1.1≤s.1 := Order.lt_succ_iff.mp (by rw [Order.succ_eq_add_one,hs]; exact q.rank.2)
    exact ⟨hLe,Read q.rank.1 q.rank.2.le p₀ q₀ (hParent q hq)⟩
  constructor
  · rintro ⟨j,_,he⟩ e hm
    obtain ⟨f,_,hf⟩ := printedForall₂_exists_left (Read r le_rfl i j he).2 e hm
    exact ⟨f,hf⟩
  · intro hw
    have hw' (e : PrintedAlphabetName D r) (he : e∈(renderedPrintedOutput S hc E x r i).word) :
        e∈PrintedNextSharedNamesLeft D r s hs hlt p h x y :=
      printedName_mem_next_shared_of_shared D L hc r s hs hlt p h x y hP e (hw e he)
    obtain ⟨j,hj,hKey⟩ := (printedSharedClass_singleton_twoSided_iff_word S hc E r s hs hlt p h x y i p₀ q₀ hi hPar hAll).mpr hw'
    have hFld := (printedLiteralRestriction_complete D L hc r s hs hlt p h hP
      (printedLiteralSuccessorFields_at S hc E r s p x i) (printedLiteralSuccessorFields_at S hc E r s p y j)).mpr
      (fun U V he=>congrFun hKey ⟨(U,V),he⟩)
    have hParents : parentEq (fun q : Before r=>vertexEq D (C x) (C y) q.1) p i j := by
      cases p with
      | none => exact trivial
      | some q =>
        change q.parent i=p₀ at hi
        change q.parent j=q₀ at hj
        change vertexEq D (C x) (C y) q.rank.1 (q.parent i) (q.parent j)
        rw [hi,hj]
        exact hParent q rfl
    exact ⟨j,hj,printedConcreteMasterCorpus_successor_reverse S hc tag E Q T r s hs hlt p h x y i j
      hP (hEarlier s hlt) (Read s hlt.le) hParents hFld⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorSlot_common_iff_word_at_paired_parent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000 in
theorem printedConcreteMasterCorpus_limit_transplant_shared_word {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hPrior : Prefix (printedDiagramSpec S) r.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (i : ℕ)
    (hWrd : ∀ e∈(renderedPrintedOutput S hc E x r i).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y r) :
    ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let g := printedWordBodyRoster D L hc (E.read r) (List ℕ) y
  let b := f i
  let u : ℕ→ℕ := fun n=>b.1[n]?.getD 0
  obtain ⟨v,hv⟩ := printedMasterCorpus_oldPath_transplant S hc tag E Q T r hr x y hP hPrior hRead u
  let p := List.ofFn (fun n : Fin b.1.length=>v n.1)
  have hp : p.length=b.1.length := List.length_ofFn
  have hMate (n : ℕ) (hn : n∈b.2.2) : E.read r n∈PrintedSharedNamesLeft D x y r := by
    apply hWrd
    rw [renderedPrintedOutput_limit_data S hc E r hr x i]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨n,hn,rfl⟩)
  obtain ⟨W,hW,hWord⟩ := printedRosterWord_counterpart D L hc E x y b.2.2 hMate
  let c : NumberedWordBody (List ℕ) := (p,b.2.1,W)
  have hcR : c∈range g := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) y).2]
    exact hW
  obtain ⟨j,hj⟩ := hcR
  refine ⟨j,printedConcreteMasterCorpus_limit_reverse S hc tag E Q T r hr x y i j
    (printedMasterCorpus_limit_earlier_reverse S hc tag E Q T r hr x y hP hPrior hRead) ?_⟩
  have hl : b.1.length=(g j).1.length := by rw [hj]; exact hp.symm
  have hm : b.2.1=(g j).2.1 := (congrArg (fun d : NumberedWordBody (List ℕ)=>d.2.1) hj).symm
  refine ⟨hl,hm,?_ ,fun n hn hn' => ?_⟩
  · change List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) b.2.2 (g j).2.2
    rw [hj]
    exact List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hWord)
  · change vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) u) (prefixRead n (S.words r n) (fun l=>(g j).1[l]?.getD 0))
    have hpv : prefixRead n (S.words r n) (fun l=>(g j).1[l]?.getD 0) =
        prefixRead n (S.words r n) v := by
      rw [hj]
      apply printedRawLimitPrefix_agrees p v (hp.symm ▸ hn)
      intro l hl'
      exact (List.getElem_ofFn hl').symm
    rw [hpv]
    exact hv n

theorem printedLimitSlot_common_iff_word {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r : Rank a) (hr : IsSuccLimit r.1) (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y) (i : ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    (∃ j, vertexEq D (C x) (C y) r i j) ↔
      ∀ e∈(renderedPrintedOutput S hc E x r i).word, e∈PrintedSharedNamesLeft D x y r := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let Read (t : Rank a) (ht : t.1≤r.1) :=
    (printedCorpusRankInterface_of_trials S hc tag E Q T hT t x y (fun u hu=>hP u (hu.trans_le ht))).readback
  have hEarlier := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT r.1 x y).mpr hP
  constructor
  · rintro ⟨j,he⟩ e hm
    obtain ⟨f,_,hf⟩ := printedForall₂_exists_left (Read r le_rfl i j he).2 e hm
    exact ⟨f,hf⟩
  · intro hw
    exact printedConcreteMasterCorpus_limit_transplant_shared_word S hc tag E Q T r hr x y hP hEarlier
      (fun t ht=>Read t ht.le) i hw

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitSlot_common_iff_word

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedSplitWordStock {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a)
    (x y : Diagram (printedDiagramSpec S)) (atSlot : ℕ→Prop) : Prop :=
  let D := printedDiagramSpec S
  ∀ W : List (PrintedAlphabetName D r),
    ∃ U V : List (PrintedAlphabetName D r),
      (∀ q∈U, q∈PrintedSharedNamesLeft D x y r) ∧
      List.Forall₂ (AlphabetNameEq D x x) W V ∧
      ∃ f : ℕ→ℕ, Injective f ∧ ∀ m, atSlot (f m) ∧
        (renderedPrintedOutput S hc E x r (f m)).word=U++V

theorem PrintedSplitWordStock.partition_cardinality {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a)
    (x y : Diagram (printedDiagramSpec S)) (atSlot common : ℕ→Prop)
    (stock : PrintedSplitWordStock S hc E r x y atSlot)
    (hCommon : ∀ i, atSlot i → (common i ↔ ∀ e∈(renderedPrintedOutput S hc E x r i).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y r)) :
    Infinite {i : ℕ // atSlot i ∧ common i} ∧
      ((∃ e : PrintedAlphabetName (printedDiagramSpec S) r,
          e∉PrintedSharedNamesLeft (printedDiagramSpec S) x y r) →
        Infinite {i : ℕ // atSlot i ∧ ¬common i}) ∧
      ((∀ e : PrintedAlphabetName (printedDiagramSpec S) r,
          e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y r) →
        IsEmpty {i : ℕ // atSlot i ∧ ¬common i}) := by
  let D := printedDiagramSpec S
  refine ⟨?_ ,?_ ,?_⟩
  · obtain ⟨U,V,hU,hV,f,hf,hf'⟩ := stock []
    have hv : V=[] := List.length_eq_zero_iff.mp hV.length_eq.symm
    let g (m : ℕ) : {i : ℕ // atSlot i ∧ common i} := ⟨f m,(hf' m).1,
      (hCommon _ (hf' m).1).mpr (by simpa [(hf' m).2,hv] using hU)⟩
    exact Infinite.of_injective g (fun m n he=>hf (congrArg Subtype.val he))
  · rintro ⟨e,he⟩
    obtain ⟨U,V,hU,hV,f,hf,hf'⟩ := stock [e]
    obtain ⟨v,hv,hEq⟩ := printedForall₂_exists_left hV e (List.mem_cons_self ..)
    have hOff : v∉PrintedSharedNamesLeft D x y r := fun hShared=>
      he (printedSharedNamesLeft_semantic D L hc x y r hEq hShared)
    let g (m : ℕ) : {i : ℕ // atSlot i ∧ ¬common i} := ⟨f m,(hf' m).1,fun hC=>hOff
      ((hCommon _ (hf' m).1).mp hC _ (by rw [(hf' m).2]; exact List.mem_append_right _ hv))⟩
    exact Infinite.of_injective g (fun m n he=>hf (congrArg Subtype.val he))
  · intro hAll
    exact ⟨fun i=>i.2.2 ((hCommon i.1 i.2.1).mpr (fun e _=>hAll e))⟩

theorem printedSuccessorSplitWordStock_at_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (parent : ℕ) :
    PrintedSplitWordStock S hc E r x y (printedHasParent (D:=printedDiagramSpec S) p parent) := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  intro W
  let I := printedCanonicalTestNumbers D L hc E x W
  obtain ⟨hI,hW⟩ := printedCanonicalTestNumbers_spec D L hc E x W
  have preserved : ∀ e∈P.2, e∈PrintedSharedNamesLeft D x y r := by
    intro e he
    cases p with
    | none => exact (List.not_mem_nil he).elim
    | some q =>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
      obtain ⟨v,hv⟩ := printedNameCounterpart_below_prefix D hP q.rank.2 u
      exact ⟨printedNameLift D q.rank.1 v r q.rank.2.le,
        (printedNameLift_preserves_reflects D x y q.rank.1 r q.rank.2.le u v).mpr hv⟩
  have hEach (m : ℕ) : ∃ i, printedHasParent (D:=D) p parent i∧
      printedNumberedBodyAt S hc E r s x i=(m,I,[]) := by
    apply printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent
    simpa [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames] using hI
  choose f hf using hEach
  refine ⟨P.2,I.map (E.read r),preserved,hW,f,?_ ,?_⟩
  · intro m n he
    have hb := congrArg (printedNumberedBodyAt S hc E r s x) he
    rw [(hf m).2,(hf n).2] at hb
    exact congrArg Prod.fst hb
  · intro m
    exact ⟨(hf m).1,(printedCatalogueSuccessor_body_render S hc E r s hs hlt p h x parent
      (f m) m I (hf m).1 (hf m).2).2.2⟩

set_option maxHeartbeats 1800000 in
theorem printedLimitSplitWordStock_after_old_path {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (p : List ℕ) :
    PrintedSplitWordStock S hc E r x y (fun i=>∀ n (hn : n<p.length),
      printedDirectCorpusLimitPath S hc tag E r hr x i n=p[n]) := by
  let D := printedDiagramSpec S
  let old (i : Fin p.length) := renderedPrintedOutput S hc E x (scheduleLadder L r hr i.1).1
      (renderedFinitePrefixNode p i (S.words r))
  let hw (i : Fin p.length) := (old i).word.map (fun v=>printedNameLift D (scheduleLadder L r hr i.1).1 v r
      (scheduleLadder L r hr i.1).2.le)
  let U := (List.ofFn hw).flatten
  intro W
  let I := printedCanonicalTestNumbers D L hc E x W
  obtain ⟨hI,hW⟩ := printedCanonicalTestNumbers_spec D L hc E x W
  have preserved : ∀ e∈U, e∈PrintedSharedNamesLeft D x y r := by
    intro e he
    obtain ⟨w,hw₀,hw₁⟩ := List.mem_flatten.mp he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw₀
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw₁
    let t := (scheduleLadder L r hr i.1).1
    have ht : t.1<r.1 := (scheduleLadder L r hr i.1).2
    obtain ⟨f,hf⟩ := printedNameCounterpart_below_prefix D hP ht v
    exact ⟨printedNameLift D t f r ht.le,
      (printedNameLift_preserves_reflects D x y t r ht.le v f).mpr hf⟩
  let R := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  have hEach (m : ℕ) : ((p,m,I) : NumberedWordBody (List ℕ))∈range R := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2]
    exact hI
  choose f hf using hEach
  refine ⟨U,I.map (E.read r),preserved,hW,f,?_ ,?_⟩
  · intro m n he
    have hb := congrArg R he
    rw [hf m,hf n] at hb
    exact congrArg (fun b : NumberedWordBody (List ℕ)=>b.2.1) hb
  · intro m
    constructor
    · intro n hn
      have hl : (R (f m)).1=p := congrArg Prod.fst (hf m)
      have hn' : n<(R (f m)).1.length := by simpa only [hl] using hn
      have hP := printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x (f m) n hn'
      have he : (⟨(R (f m)).1,hn'⟩ : {q : List ℕ // n<q.length})=⟨p,hn⟩ := Subtype.ext hl
      exact hP.trans (congrArg (fun q : {q : List ℕ // n<q.length}=>q.1[n]'q.2) he)
    · rw [renderedPrintedOutput_limit_data S hc E r hr x (f m)]
      let render (b : NumberedWordBody (List ℕ)) :=
        let prev (j : Fin b.1.length) := renderedPrintedOutput S hc E x (scheduleLadder L r hr j.1).1
          (renderedFinitePrefixNode b.1 j (S.words r))
        renderPrintedLimit E b (List.ofFn (fun j=>(prev j).label))
          (List.ofFn (fun j=>(prev j).word.map (fun e=>printedNameLift D (scheduleLadder L r hr j.1).1 e r
            (scheduleLadder L r hr j.1).2.le)))
      change (render (R (f m))).word=U++I.map (E.read r)
      rw [hf m]
      rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSplitWordStock.partition_cardinality
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorSplitWordStock_at_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitSplitWordStock_after_old_path

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedPairedFiniteWord_symm {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x y : Diagram D) {s : Rank a}
    {U V : List (PrintedAlphabetName D s)} (h : List.Forall₂ (AlphabetNameEq D x y) U V) :
    List.Forall₂ (AlphabetNameEq D y x) V U := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons (alphabetNameEq_symm D L hc he) ih

def printedPairedFiniteWord_swap {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x y : Diagram D) (s : Rank a) :
    PrintedPairedFiniteWord D x y s ≃ PrintedPairedFiniteWord D y x s where
  toFun U := ⟨U.1.swap,printedPairedFiniteWord_symm D L hc x y U.2⟩
  invFun U := ⟨U.1.swap,printedPairedFiniteWord_symm D L hc y x U.2⟩
  left_inv U := Subtype.ext rfl
  right_inv U := Subtype.ext rfl

theorem printedSharedClassKey_swap_left {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i : ℕ) :
    printedSharedClassKeyLeft S hc E r s hs hlt p h y x i ∘
      printedPairedFiniteWord_swap (printedDiagramSpec S) L hc x y s=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y i := rfl

theorem printedSharedClassKey_swap_right {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i : ℕ) :
    printedSharedClassKeyRight S hc E r s hs hlt p h y x i ∘
      printedPairedFiniteWord_swap (printedDiagramSpec S) L hc x y s=
        printedSharedClassKeyLeft S hc E r s hs hlt p h x y i := rfl

theorem printedPairedCatalogueParent_symm {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y i j) :
    PrintedPairedCatalogueParent S hc E r s hs hlt p h y x j i := by
  refine ⟨hPar.1.symm,?_⟩
  let D := printedDiagramSpec S
  have aux {U V : List (PrintedAlphabetName D r)}
      (hh : List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h x y) U V) :
      List.Forall₂ (PrintedSharedLetterTestEq D r s hs hlt p h y x) V U := by
    induction hh with
    | nil => exact .nil
    | cons he _ ih =>
      exact .cons ⟨he.1.symm,fun v u hv=>(he.2 u v (alphabetNameEq_symm D L hc hv)).symm⟩ ih
  exact aux hPar.2

theorem printedSharedNamesLeft_swap_iff {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x y : Diagram D) (s : Rank a)
    (e : PrintedAlphabetName D s) :
    e∈PrintedSharedNamesLeft D y x s ↔ e∈PrintedSharedNamesRight D x y s := by
  constructor <;> rintro ⟨f,hf⟩ <;> exact ⟨f,alphabetNameEq_symm D L hc hf⟩

theorem printedSharedClass_right_injective_of_no_private {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hAll : ∀ e : PrintedAlphabetName (printedDiagramSpec S) s,
      e∈PrintedSharedNamesRight (printedDiagramSpec S) x y s) :
    Injective (printedSharedClassKeyRight S hc E r s hs hlt p h x y) := by
  intro i j he
  apply printedSharedClass_left_injective_of_no_private S hc E r s hs hlt p h y x
    (fun e=>(printedSharedNamesLeft_swap_iff _ L hc x y s e).mpr (hAll e))
  apply (printedPairedFiniteWord_swap (printedDiagramSpec S) L hc x y s).surjective.injective_comp_right
  exact he

theorem printedSharedClass_right_infinite_at_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (parent i₀ : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (hPrivate : ∃ q : PrintedAlphabetName (printedDiagramSpec S) s,
      q∉PrintedSharedNamesRight (printedDiagramSpec S) x y s) :
    ∃ i : ℕ→ℕ, Injective i ∧ ∀ n, printedHasParent (D:=printedDiagramSpec S) p parent (i n) ∧
      printedSharedClassKeyRight S hc E r s hs hlt p h x y (i n)=
      printedSharedClassKeyRight S hc E r s hs hlt p h x y i₀ := by
  obtain ⟨q,hq⟩ := hPrivate
  obtain ⟨i,hi,hi'⟩ := printedSharedClass_left_infinite_at_parent S hc E r s hs hlt p h y x parent i₀ hPar
    ⟨q,fun hq'=>hq ((printedSharedNamesLeft_swap_iff _ L hc x y s q).mp hq')⟩
  exact ⟨i,hi,fun n=>⟨(hi' n).1,congrArg
    (fun f=>f ∘ printedPairedFiniteWord_swap (printedDiagramSpec S) L hc x y s) (hi' n).2⟩⟩

theorem printedSharedClass_right_infinitely_many_same_kind {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i₀ p₀ q₀ p₁ q₁ : ℕ)
    (hi₀ : printedHasParent (D:=printedDiagramSpec S) p q₀ i₀)
    (hOld : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀)
    (hNew : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₁ q₁) :
    let D := printedDiagramSpec S
    let Left := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
    let Right := printedSharedClassKeyRight S hc E r s hs hlt p h x y
    ∃ i : ℕ→ℕ, Injective (Right ∘ i) ∧ ∀ n, printedHasParent (D:=D) p q₁ (i n) ∧
      ((∃ j, printedHasParent (D:=D) p p₀ j ∧ Left j=Right i₀) ↔
        (∃ j, printedHasParent (D:=D) p p₁ j ∧ Left j=Right (i n))) := by
  let D := printedDiagramSpec S
  let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
  let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
  let X' := printedSharedClassKeyRight S hc E r s hs hlt p h y x
  let Y' := printedSharedClassKeyLeft S hc E r s hs hlt p h y x
  let sw := printedPairedFiniteWord_swap D L hc x y s
  have tr {i j : ℕ} : X i=Y j ↔ Y' j=X' i := by
    constructor
    · intro he
      apply sw.surjective.injective_comp_right
      exact he.symm
    · intro he
      exact congrArg (fun f=>f ∘ sw) he.symm
  obtain ⟨i,hi,hi'⟩ := printedSharedClass_infinitely_many_same_kind S hc E r s hs hlt p h y x i₀ q₀ p₀ q₁ p₁ hi₀
    (printedPairedCatalogueParent_symm S hc E r s hs hlt p h x y p₀ q₀ hOld)
    (printedPairedCatalogueParent_symm S hc E r s hs hlt p h x y p₁ q₁ hNew)
  refine ⟨i,?_ ,fun n=>⟨(hi' n).1,?_⟩⟩
  · intro m n he
    apply hi
    apply sw.surjective.injective_comp_right
    exact he
  · exact (exists_congr (fun j=>and_congr_right (fun _=>tr))).trans (((hi' n).2).trans
      (exists_congr (fun j=>and_congr_right (fun _=>tr.symm))))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_right_infinitely_many_same_kind

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedSplitPrivateNumbering {V : Type v} [Countable V] (shared : V→Prop)
    (h : Infinite {i : V // ¬shared i}) : ℕ ≃ {i : V // ¬shared i} := by
  letI := Encodable.ofCountable {i : V // ¬shared i}
  letI := Denumerable.ofEncodableOfInfinite {i : V // ¬shared i}
  exact (Denumerable.eqv _).symm

def printedSplitSideRead {V : Type v} [Countable V] (shared : V→Prop) (pv : Bool)
    (c : ℕ ≃ {i : V // shared i}) (hInf : pv=true → Infinite {i : V // ¬shared i})
    (p : SplitChildDigit pv) : V :=
  match p with
  | ⟨.inl n,_⟩ => (c n).1
  | ⟨.inr n,hb⟩ => (printedSplitPrivateNumbering shared (hInf hb) n).1

theorem printedSplitSideRead_shared {V : Type v} [Countable V] (shared : V→Prop) (pv : Bool)
    (c : ℕ ≃ {i : V // shared i}) (hInf : pv=true → Infinite {i : V // ¬shared i})
    (p : SplitChildDigit pv) :
    shared (printedSplitSideRead shared pv c hInf p) ↔ (∃ n,p.1=Sum.inl n) := by
  rcases p with ⟨p,hp⟩
  cases p with
  | inl n => exact ⟨fun _=>⟨n,rfl⟩,fun _=>(c n).2⟩
  | inr n =>
    have hc : ¬shared (printedSplitSideRead shared pv c hInf ⟨.inr n,hp⟩) :=
      (printedSplitPrivateNumbering shared (hInf hp) n).2
    simp [hc]

theorem printedSplitSideRead_bijective {V : Type v} [Countable V] (shared : V→Prop) (pv : Bool)
    (c : ℕ ≃ {i : V // shared i}) (hInf : pv=true → Infinite {i : V // ¬shared i})
    (hEmpty : pv=false→ IsEmpty {i : V // ¬shared i}) :
    Bijective (printedSplitSideRead shared pv c hInf) := by
  let rd := printedSplitSideRead shared pv c hInf
  constructor
  · rintro ⟨p,hp⟩ ⟨q,hq⟩ he
    apply Subtype.ext
    cases p with
    | inl n =>
      cases q with
      | inl m => exact congrArg Sum.inl (c.injective (Subtype.ext he))
      | inr m =>
        change (c n).1=(printedSplitPrivateNumbering shared (hInf hq) m).1 at he
        exact False.elim ((printedSplitPrivateNumbering shared (hInf hq) m).2 (he ▸ (c n).2))
    | inr n =>
      cases q with
      | inl m =>
        change (printedSplitPrivateNumbering shared (hInf hp) n).1=(c m).1 at he
        exact False.elim ((printedSplitPrivateNumbering shared (hInf hp) n).2 (he.symm ▸ (c m).2))
      | inr m =>
        exact congrArg Sum.inr ((printedSplitPrivateNumbering shared (hInf hp)).injective (Subtype.ext he))
  · intro a
    by_cases ha : shared a
    · let n := c.symm ⟨a,ha⟩
      exact ⟨⟨Sum.inl n,trivial⟩,congrArg Subtype.val (c.apply_symm_apply ⟨a,ha⟩)⟩
    · have hp : pv=true := by
        by_contra h
        have hF : pv=false := by cases pv <;> simp_all
        exact (hEmpty hF).false ⟨a,ha⟩
      let c' := printedSplitPrivateNumbering shared (hInf hp)
      exact ⟨⟨Sum.inr (c'.symm ⟨a,ha⟩),hp⟩,congrArg Subtype.val (c'.apply_symm_apply ⟨a,ha⟩)⟩

structure PrintedActualSplitRoster {V : Bool→Type v}
    (rel : V false→V true→Prop) (privatePart : Bool→Bool) where
  equiv : ∀ b, SplitChildDigit (privatePart b) ≃ V b
  cross_iff : ∀ l r, rel (equiv false l) (equiv true r) ↔ splitChildOwner false l=splitChildOwner true r

def printedActualSplitRoster_of_counts {V : Bool→Type v} [∀ b, Countable (V b)]
    (rel : V false→V true→Prop) (priv : Bool→Bool)
    (hL : ∀ i j j', rel i j → rel i j' → j=j')
    (hR : ∀ j i i', rel i j → rel i' j → i=i')
    (hC : Infinite {i : V false // ∃ j, rel i j})
    (hInfL : priv false=true→Infinite {i : V false // ¬∃ j, rel i j})
    (hInfR : priv true=true→Infinite {j : V true // ¬∃ i, rel i j})
    (hEmptyL : priv false=false→IsEmpty {i : V false // ¬∃ j, rel i j})
    (hEmptyR : priv true=false→IsEmpty {j : V true // ¬∃ i, rel i j}) :
    PrintedActualSplitRoster rel priv := by
  let SL := fun i : V false=>∃ j,rel i j
  let SR := fun j : V true=>∃ i,rel i j
  let matched : {i // SL i} ≃ {j // SR j} := {
    toFun := fun i=>⟨i.2.choose,⟨i.1,i.2.choose_spec⟩⟩
    invFun := fun j=>⟨j.2.choose,⟨j.1,j.2.choose_spec⟩⟩
    left_inv := fun i=>Subtype.ext (hR i.2.choose _ _ ((show SR i.2.choose from ⟨i.1,i.2.choose_spec⟩)).choose_spec i.2.choose_spec)
    right_inv := fun j=>Subtype.ext (hL j.2.choose _ _ ((show SL j.2.choose from ⟨j.1,j.2.choose_spec⟩)).choose_spec j.2.choose_spec) }
  letI := Encodable.ofCountable {i // SL i}
  letI := Denumerable.ofEncodableOfInfinite {i // SL i}
  let cL : ℕ ≃ {i // SL i} := (Denumerable.eqv _).symm
  let cR : ℕ ≃ {j // SR j} := cL.trans matched
  let L := Equiv.ofBijective (printedSplitSideRead SL (priv false) cL hInfL)
    (printedSplitSideRead_bijective SL (priv false) cL hInfL hEmptyL)
  let R := Equiv.ofBijective (printedSplitSideRead SR (priv true) cR hInfR)
    (printedSplitSideRead_bijective SR (priv true) cR hInfR hEmptyR)
  let pair : ∀ b, SplitChildDigit (priv b) ≃ V b
    | false => L
    | true => R
  refine ⟨pair,?_⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  rw [splitChildOwner_shared]
  cases i with
  | inl n =>
    cases j with
    | inl m =>
      change rel (cL n).1 (cR m).1 ↔ (∃ t, Sum.inl n=Sum.inl t ∧ Sum.inl m=Sum.inl t)
      constructor
      · intro he
        have h0 : rel (cL n).1 (cR n).1 := (cL n).2.choose_spec
        have h1 : m=n := cR.injective (Subtype.ext (hL _ _ _ he h0))
        exact ⟨n,rfl,congrArg Sum.inl h1⟩
      · rintro ⟨l,hn,hm⟩
        have he := (Sum.inl.inj hm).trans (Sum.inl.inj hn).symm
        subst m
        exact (cL n).2.choose_spec
    | inr m =>
      exact ⟨fun he=>False.elim ((printedSplitPrivateNumbering SR (hInfR hj) m).2 ⟨_,he⟩),
        fun ⟨t,_,he⟩=>by change (Sum.inr m : ℕ⊕ℕ)=Sum.inl t at he; cases he⟩
  | inr n =>
    exact ⟨fun he=>False.elim ((printedSplitPrivateNumbering SL (hInfL hi) n).2 ⟨_,he⟩),
      fun ⟨t,he,_⟩=>by change (Sum.inr n : ℕ⊕ℕ)=Sum.inl t at he; cases he⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualSplitRoster_of_counts

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedPhysicalSplitPrivate {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) : Bool→Bool
  | false=>decide (∃ q : PrintedAlphabetName D r, q∉PrintedSharedNamesLeft D x y r)
  | true=>decide (∃ q : PrintedAlphabetName D r, q∉PrintedSharedNamesLeft D y x r)

theorem printedPhysicalSplitPrivate_nonempty {a : Ordinal.{u}}
    (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (x y : Diagram D) (r : Rank a) (hP : Prefix D r.1 x y) (hDiff : ¬rosterEq D x y r) :
    printedPhysicalSplitPrivate D x y r false=true ∨ printedPhysicalSplitPrivate D x y r true=true := by
  rcases printedSharedClasses_actual_split D L hc x y r hP hDiff with h|⟨q,hq⟩
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (decide_eq_true (show ∃ q : PrintedAlphabetName D r,q∉PrintedSharedNamesLeft D y x r from
      ⟨q,fun h=>hq ((printedSharedNamesLeft_swap_iff D L hc x y r q).mp h)⟩))

set_option maxHeartbeats 1600000 in
def printedPhysicalSplitRoster_from_stock {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r : Rank a) (x y : Diagram (printedDiagramSpec S))
    (slot : Bool→ℕ→Prop)
    (stockL : PrintedSplitWordStock S hc E r x y (slot false))
    (stockR : PrintedSplitWordStock S hc E r y x (slot true))
    (sharedL : ∀ i, slot false i→
      ((∃ j, slot true j ∧ vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) r i j) ↔
        ∀ e∈(renderedPrintedOutput S hc E x r i).word,
          e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y r))
    (sharedR : ∀ j, slot true j→
      ((∃ i, slot false i ∧ vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T y)
        (printedConcreteMasterCorpus S hc tag E Q T x) r j i) ↔
        ∀ e∈(renderedPrintedOutput S hc E y r j).word,
          e∈PrintedSharedNamesLeft (printedDiagramSpec S) y x r)) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    PrintedActualSplitRoster (V:=fun b=>{i : ℕ // slot b i}) (fun i j=>vertexEq D (C x) (C y) r i.1 j.1)
      (printedPhysicalSplitPrivate D x y r) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let LQ := fun i=>∃ j,slot true j ∧ vertexEq D (C x) (C y) r i j
  let RQ := fun j=>∃ i,slot false i ∧ vertexEq D (C x) (C y) r i j
  let I := (readsFullVertex L hc D r).equivalence
  have hR (j : ℕ) (hj : slot true j) :
      RQ j ↔ ∀ e∈(renderedPrintedOutput S hc E y r j).word,e∈PrintedSharedNamesLeft D y x r := by
    refine Iff.trans ?_ (sharedR j hj)
    exact exists_congr (fun i=>and_congr_right (fun _=>⟨fun he => I.symm (x:=(C x,i)) (y:=(C y,j)) he,
      fun he=>I.symm (x:=(C y,j)) (y:=(C x,i)) he⟩))
  obtain ⟨hI,hLinf,hLzero⟩ := PrintedSplitWordStock.partition_cardinality S hc E r x y (slot false) LQ stockL sharedL
  obtain ⟨_,hRinf,hRzero⟩ := PrintedSplitWordStock.partition_cardinality S hc E r y x (slot true) RQ stockR hR
  have leftBij : ∀ i j j', vertexEq D (C x) (C y) r i j → vertexEq D (C x) (C y) r i j'→j=j' := by
    intro i j j' h₁ h₂
    exact printedConcreteMasterCorpus_value_injective S hc tag E Q T hT y r j j'
      (I.trans (x:=(C y,j)) (y:=(C x,i)) (z:=(C y,j')) (I.symm (x:=(C x,i)) (y:=(C y,j)) h₁) h₂)
  have rightBij : ∀ j i i', vertexEq D (C x) (C y) r i j → vertexEq D (C x) (C y) r i' j→i=i' := by
    intro j i i' h₁ h₂
    exact printedConcreteMasterCorpus_value_injective S hc tag E Q T hT x r i i'
      (I.trans (x:=(C x,i)) (y:=(C y,j)) (z:=(C x,i')) h₁ (I.symm (x:=(C x,i')) (y:=(C y,j)) h₂))
  have eqL (i : {i : ℕ // slot false i}) :
      (∃ j : {j : ℕ // slot true j}, vertexEq D (C x) (C y) r i.1 j.1) ↔ LQ i.1 := by
    exact ⟨fun ⟨j,hj⟩=>⟨j.1,j.2,hj⟩,fun ⟨j,hj,h⟩=>⟨⟨j,hj⟩,h⟩⟩
  have eqR (j : {j : ℕ // slot true j}) :
      (∃ i : {i : ℕ // slot false i}, vertexEq D (C x) (C y) r i.1 j.1) ↔ RQ j.1 := by
    exact ⟨fun ⟨i,hi⟩=>⟨i.1,i.2,hi⟩,fun ⟨i,hi,h⟩=>⟨⟨i,hi⟩,h⟩⟩
  refine printedActualSplitRoster_of_counts _ _
    (fun i j j' h₁ h₂=>Subtype.ext (leftBij i.1 j.1 j'.1 h₁ h₂))
    (fun j i i' h₁ h₂=>Subtype.ext (rightBij j.1 i.1 i'.1 h₁ h₂)) ?_ ?_ ?_ ?_ ?_
  · let g (i : {i : ℕ // slot false i ∧ LQ i}) :
        {i : {i : ℕ // slot false i} // ∃ j : {j : ℕ // slot true j},vertexEq D (C x) (C y) r i.1 j.1} :=
      ⟨⟨i.1,i.2.1⟩,(eqL _).mpr i.2.2⟩
    exact Infinite.of_injective g (fun i j he=>Subtype.ext (congrArg (fun y=>y.1.1) he))
  · intro h
    letI := hLinf (of_decide_eq_true h)
    let g (i : {i : ℕ // slot false i ∧ ¬LQ i}) :
        {i : {i : ℕ // slot false i} // ¬∃ j : {j : ℕ // slot true j},vertexEq D (C x) (C y) r i.1 j.1} :=
      ⟨⟨i.1,i.2.1⟩,(eqL _).not.mpr i.2.2⟩
    exact Infinite.of_injective g (fun i j he=>Subtype.ext (congrArg (fun y=>y.1.1) he))
  · intro h
    letI := hRinf (of_decide_eq_true h)
    let g (j : {j : ℕ // slot true j ∧ ¬RQ j}) :
        {j : {j : ℕ // slot true j} // ¬∃ i : {i : ℕ // slot false i},vertexEq D (C x) (C y) r i.1 j.1} :=
      ⟨⟨j.1,j.2.1⟩,(eqR _).not.mpr j.2.2⟩
    exact Infinite.of_injective g (fun i j he=>Subtype.ext (congrArg (fun y=>y.1.1) he))
  · intro h
    have hAll (e : PrintedAlphabetName D r) : e∈PrintedSharedNamesLeft D x y r := by
      by_contra hn
      exact (of_decide_eq_false h) ⟨e,hn⟩
    exact ⟨fun j=>(hLzero hAll).false ⟨j.1.1,j.1.2,(eqL _).not.mp j.2⟩⟩
  · intro h
    have hAll (e : PrintedAlphabetName D r) : e∈PrintedSharedNamesLeft D y x r := by
      by_contra hn
      exact (of_decide_eq_false h) ⟨e,hn⟩
    exact ⟨fun j=>(hRzero hAll).false ⟨j.1.1,j.1.2,(eqR _).not.mp j.2⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitRoster_from_stock

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedBottomSplitWordStock {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a)
    (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) :
    PrintedSplitWordStock S hc E r x y (fun _=>True) := by
  let D := printedDiagramSpec S
  intro W
  let I := printedCanonicalTestNumbers D L hc E x W
  let R := printedWordBodyRoster D L hc (E.read r) Unit x
  obtain ⟨hI,hW⟩ := printedCanonicalTestNumbers_spec D L hc E x W
  have hEach (m : ℕ) : (((),m,I) : NumberedWordBody Unit)∈range R := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    exact hI
  choose f hf using hEach
  refine ⟨[],I.map (E.read r),by simp,hW,f,?_ ,?_⟩
  · intro m n he
    have he' := congrArg R he
    rw [hf m,hf n] at he'
    exact congrArg (fun b : NumberedWordBody Unit=>b.2.1) he'
  · intro m
    refine ⟨trivial,?_⟩
    rw [renderedPrintedOutput_base_data S hc E r hr h x (f m)]
    change (renderPrintedBottom E (R (f m))).word=[]++I.map (E.read r)
    rw [hf m]
    rfl

def printedBottomPhysicalSplitRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    PrintedActualSplitRoster (V:=fun _=>{i : ℕ // True}) (fun i j=>vertexEq D (C x) (C y) r i.1 j.1)
      (printedPhysicalSplitPrivate D x y r) := by
  refine printedPhysicalSplitRoster_from_stock S hc tag E Q T hT r x y (fun _ _=>True)
    (printedBottomSplitWordStock S hc E r hr h x y) (printedBottomSplitWordStock S hc E r hr h y x) ?_ ?_
  · intro i _
    simpa only [true_and] using printedBottomSlot_common_iff_word S hc tag E Q T r hr h x y i
  · intro j _
    simpa only [true_and] using printedBottomSlot_common_iff_word S hc tag E Q T r hr h y x j

def printedLimitPhysicalSplitRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    PrintedActualSplitRoster (V:=fun _=>{i : ℕ // True}) (fun i j=>vertexEq D (C x) (C y) r i.1 j.1)
      (printedPhysicalSplitPrivate D x y r) := by
  let D := printedDiagramSpec S
  have hQ := (prefixEquivalence L hc D r.1).symm hP
  have stock (x y : Diagram D) (hP : Prefix D r.1 x y) : PrintedSplitWordStock S hc E r x y (fun _=>True) := by
    have h := printedLimitSplitWordStock_after_old_path S hc tag E r hr x y hP []
    intro W
    obtain ⟨U,V,hU,hV,f,hf,h⟩ := h W
    exact ⟨U,V,hU,hV,f,hf,fun m=>⟨trivial,(h m).2⟩⟩
  apply printedPhysicalSplitRoster_from_stock S hc tag E Q T hT r x y (fun _ _=>True) (stock x y hP) (stock y x hQ)
  · intro i _
    simpa only [true_and] using printedLimitSlot_common_iff_word S hc tag E Q T hT r hr x y hP i
  · intro j _
    simpa only [true_and] using printedLimitSlot_common_iff_word S hc tag E Q T hT r hr y x hQ j

def printedSuccessorPhysicalSplitRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (p₀ q₀ : ℕ)
    (hParent : ∀ q, p=some q→
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) q.rank.1 p₀ q₀) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    PrintedActualSplitRoster (V:=fun b=>{i : ℕ // printedHasParent (D:=D) p (if b then q₀ else p₀) i})
      (fun i j=>vertexEq D (C x) (C y) r i.1 j.1) (printedPhysicalSplitPrivate D x y r) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have hQ := (prefixEquivalence L hc D r.1).symm hP
  have hParR (q : ParentSpec r) (hq : p=some q) : vertexEq D (C y) (C x) q.rank.1 q₀ p₀ :=
    (readsFullVertex L hc D q.rank.1).equivalence.symm (x:=(C x,p₀)) (y:=(C y,q₀)) (hParent q hq)
  refine printedPhysicalSplitRoster_from_stock S hc tag E Q T hT r x y
    (fun b=>printedHasParent (D:=D) p (if b then q₀ else p₀))
    (printedSuccessorSplitWordStock_at_parent S hc E r s hs hlt p h x y hP p₀)
    (printedSuccessorSplitWordStock_at_parent S hc E r s hs hlt p h y x hQ q₀) ?_ ?_
  · intro i hi
    exact printedSuccessorSlot_common_iff_word_at_paired_parent S hc tag E Q T hT r s hs hlt p h x y hP i p₀ q₀ hi hParent
  · intro j hj
    exact printedSuccessorSlot_common_iff_word_at_paired_parent S hc tag E Q T hT r s hs hlt p h y x hQ j q₀ p₀ hj hParR

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedBottomPhysicalSplitRoster
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitPhysicalSplitRoster
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorPhysicalSplitRoster

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Actual keys of a class kind, with both incidence answers,
rather than an independently appointed roster for each side. -/
abbrev PrintedClassKeys {V : Bool→Type v} {K : Type w}
    (key : ∀ b, V b→K) (kind : SplitClassKind) :=
  {c : K // ∀ b, (∃ v : V b, key b v=c) ↔ kind.incident b=true}

abbrev PrintedClassesOccur {V : Bool→Type v} {K : Type w}
    (key : ∀ b, V b→K) (kind : SplitClassKind) : Prop :=
  Nonempty (PrintedClassKeys key kind)

theorem printedClassKind_of_same_incidence {k l : SplitClassKind}
    (he : ∀ b, k.incident b=l.incident b) : k=l := by
  have hl := he false
  have hr := he true
  cases k <;> cases l <;> simp_all [SplitClassKind.incident]

theorem printedClassKey_kind_unique {V : Bool→Type v} {K : Type w}
    (key : ∀ b, V b→K) {k l : SplitClassKind}
    (c : PrintedClassKeys key k) (d : PrintedClassKeys key l) (he : c.1=d.1) : k=l := by
  apply printedClassKind_of_same_incidence
  intro b
  apply Bool.eq_iff_iff.mpr
  exact (c.2 b).symm.trans (he ▸ d.2 b)

theorem printedClassKey_kind_exists {V : Bool→Type v} {K : Type w}
    (key : ∀ b, V b→K) (b : Bool) (z : V b) :
    ∃ k : SplitClassKind, ∃ c : PrintedClassKeys key k, c.1=key b z := by
  have q : ∃ w : V b, key b w=key b z := ⟨z,rfl⟩
  cases b
  · by_cases h : ∃ v : V true, key true v=key false z
    · refine ⟨.twoSided,⟨key false z,?_⟩,rfl⟩
      intro b
      cases b <;> simp [q,h,SplitClassKind.incident]
    · refine ⟨.leftOnly,⟨key false z,?_⟩,rfl⟩
      intro b
      cases b <;> simp [q,h,SplitClassKind.incident]
  · by_cases h : ∃ v : V false, key false v=key true z
    · refine ⟨.twoSided,⟨key true z,?_⟩,rfl⟩
      intro b
      cases b <;> simp [q,h,SplitClassKind.incident]
    · refine ⟨.rightOnly,⟨key true z,?_⟩,rfl⟩
      intro b
      cases b <;> simp [q,h,SplitClassKind.incident]

theorem printedClassKeys_countable {V : Bool→Type v} {K : Type w}
    [∀ b, Countable (V b)] (key : ∀ b, V b→K) (kind : SplitClassKind) :
    Countable (PrintedClassKeys key kind) := by
  let b := kind.incident true
  have hb : kind.incident b=true := by cases kind <;> rfl
  let map := fun c : PrintedClassKeys key kind=>((c.2 b).mpr hb).choose
  have hRead (c : PrintedClassKeys key kind) : key b (map c)=c.1 :=
    ((c.2 b).mpr hb).choose_spec
  exact Function.Injective.countable (f:=map) (fun c d he=>Subtype.ext
    ((hRead c).symm.trans ((congrArg (key b) he).trans (hRead d))))

def printedClassKeyNumbering {V : Bool→Type v} {K : Type w}
    [∀ b, Countable (V b)] (key : ∀ b, V b→K) (kind : SplitClassKind)
    (hinf : Infinite (PrintedClassKeys key kind)) :
    ℕ ≃ PrintedClassKeys key kind := by
  letI := printedClassKeys_countable key kind
  letI := Encodable.ofCountable (PrintedClassKeys key kind)
  letI := Denumerable.ofEncodableOfInfinite (PrintedClassKeys key kind)
  exact (Denumerable.eqv _).symm

def printedActualClassMemberNumbering {V : Bool→Type v} {K : Type w}
    [∀ b, Countable (V b)] (key : ∀ b, V b→K) (singleton : Bool→Bool)
    (b : Bool) {kind : SplitClassKind} (c : PrintedClassKeys key kind)
    (hb : kind.incident b=true)
    (hUnit : singleton b=true → Subsingleton {z : V b // key b z=c.1})
    (hinf : singleton b=false → Infinite {z : V b // key b z=c.1}) :
    printedMemberOnSide kind singleton b ≃ {z : V b // key b z=c.1} := by
  have hNon : Nonempty {z : V b // key b z=c.1} := nonempty_subtype.mpr ((c.2 b).mpr hb)
  cases hS : singleton b with
  | true =>
    letI := hUnit hS
    letI : Unique {z : V b // key b z=c.1} := uniqueOfSubsingleton hNon.some
    letI := printedMemberOnSide_singleton kind singleton b hb hS
    exact Equiv.ofUnique _ _
  | false =>
    letI := hinf hS
    letI := Encodable.ofCountable {z : V b // key b z=c.1}
    letI := Denumerable.ofEncodableOfInfinite {z : V b // key b z=c.1}
    have he : printedMemberOnSide kind singleton b=ℕ := by simp [printedMemberOnSide,hb,hS]
    exact (Equiv.cast he).trans (Denumerable.eqv _).symm

structure PrintedActualClassRoster {V : Bool→Type v} {K : Type w}
    (key : ∀ b, V b→K) (singleton : Bool→Bool) where
  classes : ∀ kind, PrintedClassesOccur key kind → ℕ ≃ PrintedClassKeys key kind
  members : ∀ b (kind : SplitClassKind) (c : PrintedClassKeys key kind),
    kind.incident b=true → printedMemberOnSide kind singleton b ≃ {z : V b // key b z=c.1}

def printedActualClassRoster_from_counts {V : Bool→Type v} {K : Type w}
    [∀ b, Countable (V b)] (key : ∀ b, V b→K) (singleton : Bool→Bool)
    (hClasses : ∀ kind, PrintedClassesOccur key kind → Infinite (PrintedClassKeys key kind))
    (hUnit : ∀ b (kind : SplitClassKind) (c : PrintedClassKeys key kind),
      kind.incident b=true → singleton b=true → Subsingleton {z : V b // key b z=c.1})
    (hInf : ∀ b (kind : SplitClassKind) (c : PrintedClassKeys key kind),
      kind.incident b=true → singleton b=false → Infinite {z : V b // key b z=c.1}) :
    PrintedActualClassRoster key singleton where
  classes kind hk := printedClassKeyNumbering key kind (hClasses kind hk)
  members b kind c hb := printedActualClassMemberNumbering key singleton b c hb
    (hUnit b kind c hb) (hInf b kind c hb)

def PrintedActualClassRoster.read {V : Bool→Type v} {K : Type w}
    {key : ∀ b, V b→K} {singleton : Bool→Bool}
    (R : PrintedActualClassRoster key singleton) (b : Bool)
    (p : FirstSuccessorChildDigit (PrintedClassesOccur key) singleton b) : V b :=
  ((R.members b p.1.1 ((R.classes p.1.1 p.1.2.1) p.2.1) p.1.2.2) p.2.2).1

theorem PrintedActualClassRoster.read_key {V : Bool→Type v} {K : Type w}
    {key : ∀ b, V b→K} {singleton : Bool→Bool}
    (R : PrintedActualClassRoster key singleton) (b : Bool)
    (p : FirstSuccessorChildDigit (PrintedClassesOccur key) singleton b) :
    key b (R.read b p)=((R.classes p.1.1 p.1.2.1) p.2.1).1 :=
  ((R.members b p.1.1 ((R.classes p.1.1 p.1.2.1) p.2.1) p.1.2.2) p.2.2).2

theorem PrintedActualClassRoster.bijective {V : Bool→Type v} {K : Type w}
    {key : ∀ b, V b→K} {singleton : Bool→Bool}
    (R : PrintedActualClassRoster key singleton) (b : Bool) :
    Bijective (R.read b) := by
  constructor
  · rintro ⟨k,n,m⟩ ⟨l,p,q⟩ he
    have hd := congrArg (key b) he
    rw [R.read_key,R.read_key] at hd
    have hk := printedClassKey_kind_unique key _ _ hd
    have hkl : k=l := Subtype.ext hk
    subst l
    have hnp : n=p := (R.classes k.1 k.2.1).injective (Subtype.ext hd)
    subst p
    change ((R.members b k.1 ((R.classes k.1 k.2.1) n) k.2.2) m).1=
      ((R.members b k.1 ((R.classes k.1 k.2.1) n) k.2.2) q).1 at he
    have hmq := (R.members b k.1 ((R.classes k.1 k.2.1) n) k.2.2).injective (Subtype.ext he)
    subst q
    rfl
  · intro v
    obtain ⟨kind,c,hv⟩ := printedClassKey_kind_exists key b v
    have hb : kind.incident b=true := (c.2 b).mp ⟨v,hv.symm⟩
    let e := R.classes kind ⟨c⟩
    let n := e.symm c
    have hm : key b v=(e n).1 := by rw [show e n=c from e.apply_symm_apply _]; exact hv.symm
    let m := (R.members b kind (e n) hb).symm ⟨v,hm⟩
    refine ⟨⟨⟨kind,⟨c⟩,hb⟩,n,m⟩,?_⟩
    change ((R.members b kind (e n) hb) m).1=v
    rw [show (R.members b kind (e n) hb) m=⟨v,hm⟩ from (R.members b kind (e n) hb).apply_symm_apply _]

def PrintedActualClassRoster.equiv {V : Bool→Type v} {K : Type w}
    {key : ∀ b, V b→K} {singleton : Bool→Bool}
    (R : PrintedActualClassRoster key singleton) (b : Bool) :
    FirstSuccessorChildDigit (PrintedClassesOccur key) singleton b ≃ V b :=
  Equiv.ofBijective (R.read b) (R.bijective b)

/-- The actual old keys agree exactly on the chart's common
owner, including comparisons of copies on the same side. -/
theorem PrintedActualClassRoster.read_owner_iff {V : Bool→Type v} {K : Type w}
    {key : ∀ b, V b→K} {singleton : Bool→Bool}
    (R : PrintedActualClassRoster key singleton) (b c : Bool)
    (p : FirstSuccessorChildDigit (PrintedClassesOccur key) singleton b)
    (q : FirstSuccessorChildDigit (PrintedClassesOccur key) singleton c) :
    key b (R.read b p)=key c (R.read c q) ↔ firstSuccessorClassOwner p=firstSuccessorClassOwner q := by
  let get : ({k : SplitClassKind // PrintedClassesOccur key k} × ℕ) → K :=
    fun a=>((R.classes a.1.1 a.1.2) a.2).1
  let pc : {k : SplitClassKind // PrintedClassesOccur key k} × ℕ := (⟨p.1.1,p.1.2.1⟩,p.2.1)
  let qc : {k : SplitClassKind // PrintedClassesOccur key k} × ℕ := (⟨q.1.1,q.1.2.1⟩,q.2.1)
  have hInject : Injective get := by
    rintro ⟨k,i⟩ ⟨l,j⟩ he
    have hk := printedClassKey_kind_unique key ((R.classes k.1 k.2) i) ((R.classes l.1 l.2) j) he
    have hkl : k=l := Subtype.ext hk
    subst l
    exact Prod.ext rfl ((R.classes k.1 k.2).injective (Subtype.ext he))
  rw [R.read_key,R.read_key]
  change get pc=get qc ↔ _
  constructor
  · intro he
    exact congrArg (fun a : {k : SplitClassKind // PrintedClassesOccur key k} × ℕ=>(a.1.1,a.2)) (hInject he)
  · intro he
    have hF : p.1.1=q.1.1 := congrArg Prod.fst he
    have hS : p.2.1=q.2.1 := congrArg Prod.snd he
    exact congrArg get (Prod.ext (Subtype.ext hF) hS)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualClassRoster.equiv
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualClassRoster.read_owner_iff

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedClassKeys_infinite_of_row_trials {V : Bool→Type v} {K : Type w}
    (key : ∀ b, V b→K)
    (trial : ∀ b (z : V b), ∃ f : ℕ→V b, Injective (key b ∘ f) ∧
      ∀ n, (∃ w : V (!b), key (!b) w=key b (f n)) ↔ (∃ w : V (!b), key (!b) w=key b z))
    (kind : SplitClassKind) (hk : PrintedClassesOccur key kind) :
    Infinite (PrintedClassKeys key kind) := by
  obtain ⟨c⟩ := hk
  let b := kind.incident true
  have hb : kind.incident b=true := by cases kind <;> rfl
  obtain ⟨z,hz⟩ := (c.2 b).mpr hb
  obtain ⟨f,hf,ht⟩ := trial b z
  have bool_opp (b d : Bool) (h : d≠b) : d= !b := by cases b <;> cases d <;> simp_all
  let g (n : ℕ) : PrintedClassKeys key kind := ⟨key b (f n),by
    intro d
    by_cases hd : d=b
    · subst d
      exact ⟨fun _=>hb,fun _=>⟨f n,rfl⟩⟩
    · rw [bool_opp b d hd]
      exact (ht n).trans (by rw [hz]; exact c.2 (!b))⟩
  exact Infinite.of_injective g (fun i j he=>hf (congrArg Subtype.val he))

def PrintedPhysicalClassSlots {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (p : Option (ParentSpec r)) (p₀ q₀ : ℕ) (b : Bool) :=
  {i : ℕ // printedHasParent (D:=D) p (if b then q₀ else p₀) i}

instance PrintedPhysicalClassSlots.countable {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (p : Option (ParentSpec r)) (p₀ q₀ : ℕ) (b : Bool) :
    Countable (PrintedPhysicalClassSlots (D:=D) p p₀ q₀ b) := by
  unfold PrintedPhysicalClassSlots
  infer_instance

def printedPhysicalClassKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ) :
    ∀ b, PrintedPhysicalClassSlots (D:=printedDiagramSpec S) p p₀ q₀ b→
      (PrintedPairedFiniteWord (printedDiagramSpec S) x y s→PrintedRestrictionCode)
  | false,i=>printedSharedClassKeyLeft S hc E r s hs hlt p h x y i.1
  | true,i=>printedSharedClassKeyRight S hc E r s hs hlt p h x y i.1

def printedPhysicalClassSingleton {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (s : Rank a) : Bool→Bool
  | false=>decide (∀ e : PrintedAlphabetName D s,e∈PrintedSharedNamesLeft D x y s)
  | true=>decide (∀ e : PrintedAlphabetName D s,e∈PrintedSharedNamesRight D x y s)

set_option maxHeartbeats 2500000 in
/-- The actual first-successor chart at a nominated parent
pair. Class labels and all coordinates come from genuine
physical corpus indices, not another substituted tower. -/
def printedPhysicalFirstSuccessorRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ)
    (hPar : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀) :
    PrintedActualClassRoster (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀)
      (printedPhysicalClassSingleton (printedDiagramSpec S) x y s) := by
  let D := printedDiagramSpec S
  let V := PrintedPhysicalClassSlots (D:=D) p p₀ q₀
  let K := PrintedPairedFiniteWord D x y s→PrintedRestrictionCode
  let key : ∀ b, V b→K := printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀
  let single := printedPhysicalClassSingleton D x y s
  let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
  let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
  have hRows (b : Bool) (z : V b) : ∃ f : ℕ→V b, Injective (key b ∘ f) ∧
      ∀ n, (∃ w : V (!b), key (!b) w=key b (f n)) ↔ (∃ w : V (!b), key (!b) w=key b z) := by
    cases b
    · obtain ⟨f,hf,hT⟩ := printedSharedClass_infinitely_many_same_kind S hc E r s hs hlt p h x y z.1 p₀ q₀ p₀ q₀ z.2 hPar hPar
      let g : ℕ→V false := fun n=>⟨f n,(hT n).1⟩
      refine ⟨g,hf,fun n=>?_⟩
      have lift (m : ℕ) :
          ((∃ w : V true, key true w=X m) ↔ ∃ j, printedHasParent (D:=D) p q₀ j ∧ X m=Y j) := by
        constructor
        · rintro ⟨w,hw⟩
          exact ⟨w.1,w.2,hw.symm⟩
        · rintro ⟨j,hj,he⟩
          exact ⟨⟨j,hj⟩,he.symm⟩
      exact (lift (f n)).trans (((hT n).2).symm.trans (lift z.1).symm)
    · obtain ⟨f,hf,hT⟩ := printedSharedClass_right_infinitely_many_same_kind S hc E r s hs hlt p h x y z.1 p₀ q₀ p₀ q₀ z.2 hPar hPar
      let g : ℕ→V true := fun n=>⟨f n,(hT n).1⟩
      refine ⟨g,hf,fun n=>?_⟩
      have lift (m : ℕ) :
          ((∃ w : V false, key false w=Y m) ↔ ∃ j, printedHasParent (D:=D) p p₀ j ∧ X j=Y m) := by
        constructor
        · rintro ⟨w,hw⟩
          exact ⟨w.1,w.2,hw⟩
        · rintro ⟨j,hj,he⟩
          exact ⟨⟨j,hj⟩,he⟩
      exact (lift (f n)).trans (((hT n).2).symm.trans (lift z.1).symm)
  have hUnique (b : Bool) (l : SplitClassKind) (c : PrintedClassKeys key l)
      (hb : l.incident b=true) (hOne : single b=true) : Subsingleton {z : V b // key b z=c.1} := by
    constructor
    intro v w
    have hw := v.2.trans w.2.symm
    apply Subtype.ext
    apply Subtype.ext
    cases b
    · exact printedSharedClass_left_injective_of_no_private S hc E r s hs hlt p h x y
        (of_decide_eq_true hOne) hw
    · exact printedSharedClass_right_injective_of_no_private S hc E r s hs hlt p h x y
        (of_decide_eq_true hOne) hw
  have hInfinite (b : Bool) (l : SplitClassKind) (c : PrintedClassKeys key l)
      (hb : l.incident b=true) (hMany : single b=false) : Infinite {z : V b // key b z=c.1} := by
    obtain ⟨z,hz⟩ := (c.2 b).mpr hb
    cases b
    · have hPrivate : ∃ q : PrintedAlphabetName D s, q∉PrintedSharedNamesLeft D x y s := by
        have he : ¬∀ q : PrintedAlphabetName D s, q∈PrintedSharedNamesLeft D x y s := of_decide_eq_false hMany
        exact not_forall.mp he
      obtain ⟨f,hf,hf'⟩ := printedSharedClass_left_infinite_at_parent S hc E r s hs hlt p h x y p₀ z.1 z.2 hPrivate
      let g (n : ℕ) : {w : V false // key false w=c.1} :=
        ⟨⟨f n,(hf' n).1⟩,(hf' n).2.trans hz⟩
      exact Infinite.of_injective g (fun i j he=>hf (congrArg (fun w : {w : V false // key false w=c.1}=>w.1.1) he))
    · have hPrivate : ∃ q : PrintedAlphabetName D s, q∉PrintedSharedNamesRight D x y s := by
        have he : ¬∀ q : PrintedAlphabetName D s, q∈PrintedSharedNamesRight D x y s := of_decide_eq_false hMany
        exact not_forall.mp he
      obtain ⟨f,hf,hf'⟩ := printedSharedClass_right_infinite_at_parent S hc E r s hs hlt p h x y q₀ z.1 z.2 hPrivate
      let g (n : ℕ) : {w : V true // key true w=c.1} :=
        ⟨⟨f n,(hf' n).1⟩,(hf' n).2.trans hz⟩
      exact Infinite.of_injective g (fun i j he=>hf (congrArg (fun w : {w : V true // key true w=c.1}=>w.1.1) he))
  exact printedActualClassRoster_from_counts key single (printedClassKeys_infinite_of_row_trials key hRows) hUnique hInfinite

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalFirstSuccessorRoster

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedPhysicalClassKind_twoSided {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ)
    (hP : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y p₀ q₀) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) .twoSided := by
  obtain ⟨i,j,hi,hj,_,he⟩ := printedSharedClass_twoSided_at_every_parent S hc E r s hs hlt p h x y p₀ q₀ hP 0
  refine ⟨⟨printedSharedClassKeyLeft S hc E r s hs hlt p h x y i,?_⟩⟩
  intro b
  cases b with
  | false => exact ⟨fun _=>rfl,fun _=>⟨⟨i,hi⟩,rfl⟩⟩
  | true => exact ⟨fun _=>rfl,fun _=>⟨⟨j,hj⟩,he.symm⟩⟩

theorem printedPhysicalClassKind_leftOnly_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) .leftOnly ↔
    ∃ i, printedHasParent (D:=printedDiagramSpec S) p p₀ i ∧ ¬ ∃ j,
      printedHasParent (D:=printedDiagramSpec S) p q₀ j ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y j := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨i,hi⟩ := (c.2 false).mpr rfl
    refine ⟨i.1,i.2,?_⟩
    rintro ⟨j,hj,he⟩
    have hFalse := (c.2 true).mp ⟨⟨j,hj⟩,he.symm.trans hi⟩
    simp [SplitClassKind.incident] at hFalse
  · rintro ⟨i,hi,hNot⟩
    refine ⟨⟨printedSharedClassKeyLeft S hc E r s hs hlt p h x y i,?_⟩⟩
    intro b
    cases b with
    | false => exact ⟨fun _=>rfl,fun _=>⟨⟨i,hi⟩,rfl⟩⟩
    | true =>
      constructor
      · rintro ⟨j,he⟩
        exact False.elim (hNot ⟨j.1,j.2,he.symm⟩)
      · intro hf
        simp [SplitClassKind.incident] at hf

theorem printedPhysicalClassKind_rightOnly_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (p₀ q₀ : ℕ) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y p₀ q₀) .rightOnly ↔
    ∃ j, printedHasParent (D:=printedDiagramSpec S) p q₀ j ∧ ¬ ∃ i,
      printedHasParent (D:=printedDiagramSpec S) p p₀ i ∧
      printedSharedClassKeyLeft S hc E r s hs hlt p h x y i=
        printedSharedClassKeyRight S hc E r s hs hlt p h x y j := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨j,hj⟩ := (c.2 true).mpr rfl
    refine ⟨j.1,j.2,?_⟩
    rintro ⟨i,hi,he⟩
    have hFalse := (c.2 false).mp ⟨⟨i,hi⟩,he.trans hj⟩
    simp [SplitClassKind.incident] at hFalse
  · rintro ⟨j,hj,hNot⟩
    refine ⟨⟨printedSharedClassKeyRight S hc E r s hs hlt p h x y j,?_⟩⟩
    intro b
    cases b with
    | true => exact ⟨fun _=>rfl,fun _=>⟨⟨j,hj⟩,rfl⟩⟩
    | false =>
      constructor
      · rintro ⟨i,he⟩
        exact False.elim (hNot ⟨i.1,i.2,he⟩)
      · intro hf
        simp [SplitClassKind.incident] at hf

theorem printedNextShared_alphabet_lift_of_all_lower {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (r s t : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram D) (hAll : ∀ e : PrintedAlphabetName D s,e∈PrintedSharedNamesLeft D x y s)
    (htr : t.1<r.1) (hts : t.1≤s.1) (e : PrintedAlphabetName D t) :
    printedNameLift D t e r htr.le∈PrintedNextSharedNamesLeft D r s hs hlt p h x y := by
  have hne : t≠r := fun he=>ne_of_lt htr (congrArg Subtype.val he)
  rw [printedNameLift_successor D t r htr.le hne e ⟨s,hlt⟩ hs p h hts]
  exact printedImmediateMarker_in_next_shared D L hc r s hs hlt p h x y _ (hAll _)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassKind_twoSided
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassKind_leftOnly_iff
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalClassKind_rightOnly_iff
#print axioms InvariantsUniversality.Chapter4.Interval.printedNextShared_alphabet_lift_of_all_lower

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedMotionParent {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {r : Rank a} : Option (ParentSpec r)→ℕ→ℕ
  | none,n=>n
  | some p,n=>F.perm p.rank.1 n

def printedMotionParentFibre {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (p : Option (ParentSpec r)) (hp : parentSpec (D.shape r)=p) (parent : ℕ) :
    {i : ℕ // printedHasParent (D:=D) p parent i} ≃
      {i : ℕ // printedHasParent (D:=D) p (printedMotionParent F p parent) i} where
  toFun i := ⟨F.perm r i.1,by
    cases p with
    | none => exact trivial
    | some q =>
      change q.parent (F.perm r i.1)=F.perm q.rank.1 parent
      rw [F.parent r q hp]
      exact congrArg (F.perm q.rank.1) i.2⟩
  invFun i := ⟨(F.perm r).symm i.1,by
    cases p with
    | none => exact trivial
    | some q =>
      change q.parent ((F.perm r).symm i.1)=parent
      apply (F.perm q.rank.1).injective
      rw [← F.parent r q hp,Equiv.apply_symm_apply]
      exact i.2⟩
  left_inv i := Subtype.ext ((F.perm r).symm_apply_apply i.1)
  right_inv i := Subtype.ext ((F.perm r).apply_symm_apply i.1)

theorem printedConcreteMasterCorpus_normalize_prior_indexwise {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (x y : Diagram (printedDiagramSpec S)) (k : Rank a)
    (hP : Prefix (printedDiagramSpec S) k.1 x y) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ M : PrefixMatching D k.1 (C x) (C y), ∃ F : RawReindexing D,
      (∀ r : Rank a, r.1<k.1→F.map (C y) r=C x r) ∧
      ∀ r (hr : r.1<k.1) i, F.perm r (M.perm r hr i)=i := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have hx := printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT x
  have hy := printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT y
  have hp := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT k.1 x y).mpr hP
  let M := injectivePrefixMatching L hc D k.1 (C x) (C y)
    (printedGenericDiagrams_injective D k.1 hx) (printedGenericDiagrams_injective D k.1 hy) hp
  let N := injectivePrefixMatching L hc D k.1 (C y) (C x)
    (printedGenericDiagrams_injective D k.1 hy) (printedGenericDiagrams_injective D k.1 hx)
    ((prefixEquivalence L hc D k.1).symm hp)
  let F := printedPrefixReindexing (S:=S) N
  refine ⟨M,F,F.agreesOnPrefix N (printedPrefixReindexing_extends N),?_⟩
  intro r hr i
  rw [printedPrefixReindexing_extends N r hr]
  exact ((N.matchesValue r hr (M.perm r hr i) i).mp
    ((readsFullVertex L hc D r).equivalence.symm (x:=(C x,i)) (y:=(C y,M.perm r hr i))
      ((M.matchesValue r hr i (M.perm r hr i)).mpr rfl))).symm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMotionParentFibre
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_normalize_prior_indexwise


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedNodeChild_parent_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (p : Option (ParentSpec r))
    (hp : parentSpec ((printedDiagramSpec S).shape r)=p)
    (par : (scheduleNode S r).physicalParent) (i : ℕ) :
    printedHasParent (D:=printedDiagramSpec S) p ((scheduleNode S r).physicalParentCode par) i ↔
      (scheduleNode S r).parentSlot i=par := by
  let N := scheduleNode S r
  have hn : N.parent=p := ((printedDiagramAddressData S).nodeParent r).symm.trans hp
  change printedHasParent (D:=printedDiagramSpec S) p (N.physicalParentCode par) i↔N.parentSlot i=par
  cases p with
  | none =>
    have aux (G : NodeChart r) (hG : G.parent=none) (p : G.physicalParent) : G.parentSlot i=p := by
      cases G with
      | plain => cases p; rfl
      | first c => cases p; rfl
      | later n t c c' => simp [NodeChart.parent] at hG
    exact ⟨fun _=>aux N hn par,fun _=>trivial⟩
  | some q =>
    change q.parent i=N.physicalParentCode par ↔ _
    rw [←N.parentSlot_isParent hn i,N.physicalParentCode.injective.eq_iff]

def printedNodeChildFibre {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (p : Option (ParentSpec r))
    (hp : parentSpec ((printedDiagramSpec S).shape r)=p)
    (par : (scheduleNode S r).physicalParent) :
    {i : ℕ // printedHasParent (D:=printedDiagramSpec S) p ((scheduleNode S r).physicalParentCode par) i} ≃
      {i : ℕ // (scheduleNode S r).parentSlot i=par} :=
  Equiv.subtypeEquivRight (printedNodeChild_parent_iff S r p hp par)

structure PrintedPhysicalSplitLocal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S)) (N : RawReindexing (printedDiagramSpec S))
    (par : (scheduleNode S k).physicalParent) where
  slots : ∀ b, SplitChildDigit (printedPhysicalSplitPrivate (printedDiagramSpec S) x y k b) ≃
    {i : ℕ // (scheduleNode S k).parentSlot i=par}
  key_iff : ∀ u v, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
    (printedConcreteMasterCorpus S hc tag E Q T y) k (slots false u).1 ((N.perm k).symm (slots true v).1) ↔
      splitChildOwner false u=splitChildOwner true v

set_option maxHeartbeats 1600000 in
def printedPhysicalSplitLocal_from_actual_roster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S)) (N : RawReindexing (printedDiagramSpec S))
    (par : (scheduleNode S k).physicalParent) (p : Option (ParentSpec k))
    (hp : parentSpec ((printedDiagramSpec S).shape k)=p)
    (q₀ : ℕ) (hN : printedMotionParent N p q₀=(scheduleNode S k).physicalParentCode par)
    (roster : PrintedActualSplitRoster
      (V:=fun b=>{i : ℕ // printedHasParent (D:=printedDiagramSpec S) p
        (if b then q₀ else (scheduleNode S k).physicalParentCode par) i})
      (fun i j=>vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) k i.1 j.1)
      (printedPhysicalSplitPrivate (printedDiagramSpec S) x y k)) :
    PrintedPhysicalSplitLocal S hc tag E Q T k x y N par := by
  let D := printedDiagramSpec S
  let code := (scheduleNode S k).physicalParentCode par
  let cast := Equiv.subtypeEquivRight
    (fun i : ℕ => show printedHasParent (D:=D) p (printedMotionParent N p q₀) i ↔
      printedHasParent (D:=D) p code i from by rw [hN])
  let map := (printedMotionParentFibre N k p hp q₀).trans cast
  let f := printedNodeChildFibre S k p hp par
  let slots : ∀ b, SplitChildDigit (printedPhysicalSplitPrivate D x y k b) ≃
      {i : ℕ // (scheduleNode S k).parentSlot i=par}
    | false => (roster.equiv false).trans f
    | true => (roster.equiv true).trans (map.trans f)
  refine ⟨slots,fun u v=>?_⟩
  change vertexEq D _ _ k (roster.equiv false u).1
    ((N.perm k).symm (N.perm k (roster.equiv true v).1)) ↔ _
  rw [Equiv.symm_apply_apply]
  exact roster.cross_iff u v

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedNodeChildFibre
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitLocal_from_actual_roster

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedPhysicalSplitLocal_exact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (M : PrefixMatching (printedDiagramSpec S) k.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (N : RawReindexing (printedDiagramSpec S))
    (hN : ∀ q (hq : q.1<k.1) i, N.perm q (M.perm q hq i)=i)
    (par : (scheduleNode S k).physicalParent) :
    PrintedPhysicalSplitLocal S hc tag E Q T k x y N par := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let v := (scheduleNode S k).physicalParentCode par
  cases hshape : D.shape k with
  | base hr =>
    have hb : parentSpec (D.shape k)=none := by rw [hshape]; rfl
    exact printedPhysicalSplitLocal_from_actual_roster S hc tag E Q T k x y N par none hb v rfl
      (printedBottomPhysicalSplitRoster S hc tag E Q T hT k hr hshape x y)
  | limit hr l code =>
    have hb : parentSpec (D.shape k)=none := by rw [hshape]; rfl
    exact printedPhysicalSplitLocal_from_actual_roster S hc tag E Q T k x y N par none hb v rfl
      (printedLimitPhysicalSplitRoster S hc tag E Q T hT k hr x y hP)
  | @successor s hs p =>
    have hp : parentSpec (D.shape k)=p := by rw [hshape]; rfl
    cases p with
    | none =>
      exact printedPhysicalSplitLocal_from_actual_roster S hc tag E Q T k x y N par none hp v rfl
        (printedSuccessorPhysicalSplitRoster S hc tag E Q T hT k s.1 hs s.2 none hshape x y hP v v
          (fun p ep=>by cases ep))
    | some p =>
      let w := M.perm p.rank.1 p.rank.2 v
      have hMate : ∀ q, some p=some q→vertexEq D (C x) (C y) q.rank.1 v w := by
        intro q hq
        cases hq
        exact (M.matchesValue p.rank.1 p.rank.2 v w).mpr rfl
      exact printedPhysicalSplitLocal_from_actual_roster S hc tag E Q T k x y N par (some p) hp w
        (hN p.rank.1 p.rank.2 v)
        (printedSuccessorPhysicalSplitRoster S hc tag E Q T hT k s.1 hs s.2 (some p) hshape x y hP v w hMate)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitLocal_exact

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def RawReindexing.after {a : Ordinal.{u}} {D : DiagramSpec a} (F G : RawReindexing D) :
    RawReindexing D where
  perm := fun r=>(F.perm r).trans (G.perm r)
  paths := fun r h l code e=>(F.paths r h l code e).trans (G.paths r h l code e)
  parent := by
    intro r p h i
    change p.parent (G.perm r (F.perm r i)) = G.perm p.rank.1 (F.perm p.rank.1 (p.parent i))
    rw [G.parent r p h,F.parent r p h]
  path := by
    intro r h l code e x n
    change prefixRead n (code n) (G.paths r h l code e (F.paths r h l code e x)) =
      G.perm (l n).1 (F.perm (l n).1 (prefixRead n (code n) x))
    rw [G.path r h l code e,F.path r h l code e]

theorem RawReindexing.after_entry {a : Ordinal.{u}} {D : DiagramSpec a} (F G : RawReindexing D)
    (r : Rank a) (s : Shape r) (e : D.shape r=s) (x : s.Entry) :
    (F.after G).entry r s e x=G.entry r s e (F.entry r s e x) := by
  cases s <;> rfl

theorem RawReindexing.after_map {a : Ordinal.{u}} {D : DiagramSpec a} (F G : RawReindexing D)
    (x : Diagram D) :
    (F.after G).map x=G.map (F.map x) := by
  funext r i
  change (F.after G).entry r (D.shape r) rfl (x r ((F.perm r).symm ((G.perm r).symm i))) =
    G.entry r (D.shape r) rfl (F.entry r (D.shape r) rfl (x r ((F.perm r).symm ((G.perm r).symm i))))
  exact F.after_entry G r _ rfl _

theorem RawReindexing.map_at_image {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (x : Diagram D) (r : Rank a) (i : ℕ) :
    F.map x r (F.perm r i)=F.entry r (D.shape r) rfl (x r i) := by
  change F.entry r (D.shape r) rfl (x r ((F.perm r).symm (F.perm r i)))=_
  rw [Equiv.symm_apply_apply]

theorem RawReindexing.after_prefix_alignment {a : Ordinal.{u}} {D : DiagramSpec a}
    {x y : Diagram D} {k : Rank a} (M : PrefixMatching D k.1 x y)
    (N A B : RawReindexing D)
    (hN : ∀ q hq (i : ℕ), N.perm q (M.perm q hq i)=i)
    (hA : ∀ q : Rank a, q.1<k.1→∀ i,A.perm q i=i)
    (hB : ∀ q : Rank a, q.1<k.1→∀ i,B.perm q i=i)
    (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
    A.perm q i=(N.after B).perm q (M.perm q hq i) := by
  change A.perm q i=B.perm q (N.perm q (M.perm q hq i))
  rw [hN q hq i,hA q hq,hB q hq]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.RawReindexing.after_map
#print axioms InvariantsUniversality.Chapter4.Interval.RawReindexing.after_prefix_alignment

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem matchedRawSlots_same_entry_after_sorted_prefix {a : Ordinal.{u}} {D : DiagramSpec a}
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x y : Diagram D)
    (k r : Rank a) (hR : r.1≤k.1) (M : PrefixMatching D k.1 x y)
    (A B : RawReindexing D)
    (hTogether : ∀ q : Rank a, ∀ hq : q.1<k.1, ∀ i,
      A.perm q i=B.perm q (M.perm q hq i))
    (i j : ℕ) (he : vertexEq D x y r i j) :
    A.map x r (A.perm r i)=B.map y r (B.perm r j) := by
  let s := D.shape r
  let past (q : Before r) := M.perm q.1 (q.2.trans_le hR)
  let u := x r i
  let v := y r j
  have hInc : ShapeIncidence s past u v i j :=
    (shapeEq_iff_incidence s (fun q=>vertexEq D x y q.1) past
      (fun q=>M.matchesValue q.1 (q.2.trans_le hR)) u v i j).mp
      ((vertexEq_unfold D x y r i j).mp he)
  change A.entry r s rfl (x r ((A.perm r).symm (A.perm r i)))=
    B.entry r s rfl (y r ((B.perm r).symm (B.perm r j)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have aux (sh : Shape r) (hS : D.shape r=sh) (u v : sh.Entry)
      (H : ShapeIncidence sh past u v i j) :
      A.entry r sh hS u=B.entry r sh hS v := by
    cases sh with
    | base _ => exact H
    | successor q h p =>
      funext n
      change u ((A.perm q.1).symm n)=v ((B.perm q.1).symm n)
      let w := (A.perm q.1).symm n
      have hw : A.perm q.1 w=n := (A.perm q.1).apply_symm_apply _
      have hp : past q w=(B.perm q.1).symm n := by
        apply (B.perm q.1).injective
        rw [Equiv.apply_symm_apply,←hw]
        exact (hTogether q.1 (q.2.trans_le hR) w).symm
      exact (H.1 w).trans (congrArg v hp)
    | limit h l code =>
      funext n
      have hA := A.path r h l code hS u n
      have hB := B.path r h l code hS v n
      have hp :
          prefixRead n (code n) (A.entry r (.limit h l code) hS u)=
          prefixRead n (code n) (B.entry r (.limit h l code) hS v) := by
        change prefixRead n (code n) (A.paths r h l code hS u)=
          prefixRead n (code n) (B.paths r h l code hS v)
        rw [hA,hB]
        have hn : prefixRead n (code n) v=past (l n) (prefixRead n (code n) u) := H n
        rw [hn]
        exact hTogether (l n).1 ((l n).2.trans_le hR) (prefixRead n (code n) u)
      have hh := (code n).injective hp
      exact congrFun hh (Fin.last n)
  exact aux s rfl u v hInc

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.matchedRawSlots_same_entry_after_sorted_prefix

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 3400000 in
/-- At a terminal first difference all physical corpus sorts are
now installed in the literal printed pair chart. This is the
pair-preprocessing statement, not a dense matching theorem. -/
theorem printedConcreteCorpus_pair_compatible_at_terminal_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (hTop : ∀ r : Rank a,r.1≤k.1)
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
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,
    printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff,
    (·=.twoSided),rfl⟩
  let Local := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b :=
    fun r par=>if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local par).slots b)
    else printedLocalEnumeration_default S P k b r par
  let B (b : Bool) := printedSortFromLocalEnumeration S P k b (R b)
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ := by
    refine printedSortFromLocalEnumeration_fixes_before S P k b (R b) ?_ r hr
    intro q hq
    funext p
    simp [R,show q≠k from fun he=> (ne_of_lt hq) (congrArg Subtype.val he)]
  let F : Bool→RawReindexing D
    | false => B false
    | true => N.after (B true)
  let z := fun b=>(F b).map (if b then C y else C x)
  have hTogether (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
      (F false).perm q i=(F true).perm q (M.perm q hq i) :=
    RawReindexing.after_prefix_alignment M N (B false) (B true) hN
      (fun q hq i=>by rw [hFixed false q hq]; rfl)
      (fun q hq i=>by rw [hFixed true q hq]; rfl) q hq i
  have row (r : Rank a) (i j : ℕ)
      (hEq : P.vertexOwner S k r false i=P.vertexOwner S k r true j) : z false r i=z true r j := by
    obtain ⟨u,rfl⟩ := ((F false).perm r).surjective i
    obtain ⟨v,rfl⟩ := ((F true).perm r).surjective j
    apply matchedRawSlots_same_entry_after_sorted_prefix L hc (C x) (C y) k r (hTop r) M
      (F false) (F true) hTogether u v
    by_cases hr : r.1<k.1
    · have hIdx : (F false).perm r u=(F true).perm r v :=
        PrintedVertexOwner.prefix.inj (by simpa [PairWindowSpec.vertexOwner,hr] using hEq)
      exact (M.matchesValue r hr u v).mpr (((F true).perm r).injective (hIdx.symm.trans (hTogether r hr u)))
    · have hR : r=k := Subtype.ext (le_antisymm (hTop r) (le_of_not_gt hr))
      subst r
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
      have hRLocal (b : Bool) (p₀ : (scheduleNode S k).physicalParent) :
          R b k p₀ = (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b) := by
        simp [R]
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
  refine ⟨P,F,rfl,?_⟩
  apply P.physicalPairCompatible_of_sorted_aliases S k z
  · intro r b c i j he
    cases b <;> cases c
    · obtain rfl := P.vertexOwner_injectiveOnSide S k r false he
      rfl
    · exact row r i j he
    · exact (row r j i he.symm).symm
    · obtain rfl := P.vertexOwner_injectiveOnSide S k r true he
      rfl
  · intro r hr
    exact False.elim ((not_lt_of_ge (hTop r)) (hr.symm ▸ lt_add_one k.1))
  · intro r q hr hq heq
    exact False.elim ((not_lt_of_ge (hTop q)) (hq.symm ▸ lt_add_one k.1))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteCorpus_pair_compatible_at_terminal_split
