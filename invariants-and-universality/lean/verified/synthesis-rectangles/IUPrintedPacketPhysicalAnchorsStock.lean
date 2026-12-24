import IUPrintedFiniteTypedRosterStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedRawPairSource.atPhysicalChild {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (p : ℕ) (c : (P.childAt k r s).Digit) : List (PrintedRawPairSource (a:=a)) :=
  if h : ∃ t : (scheduleNode S r).physicalParent, (scheduleNode S r).physicalParentCode t=p then
    [⟨s,r,(actualPairRankPosition S P k r s).symm (Classical.choose h,c)⟩]
  else []

theorem PrintedRawPairSource.atPhysicalChild_mk_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (p i : ℕ) (c : (P.childAt k r s).Digit) :
    (⟨s,r,i⟩ : PrintedRawPairSource) ∈ atPhysicalChild S P k r s p c ↔
      pairRawParentKey P S k r s i=p ∧ (actualPairRankPosition S P k r s i).2=c := by
  unfold atPhysicalChild
  by_cases h : ∃ t : (scheduleNode S r).physicalParent, (scheduleNode S r).physicalParentCode t=p
  · rw [dite_eq_left h]
    have hh := Classical.choose_spec h
    rw [List.mem_singleton]
    constructor
    · intro h'
      have he := congrArg PrintedRawPairSource.index h'
      change i=(actualPairRankPosition S P k r s).symm (Classical.choose h,c) at he
      subst i
      simp only [pairRawParentKey,Equiv.apply_symm_apply,hh,and_self]
    · rintro ⟨hp,hc⟩
      have he : (actualPairRankPosition S P k r s i).1=Classical.choose h :=
        (scheduleNode S r).physicalParentCode.injective (hp.trans hh.symm)
      have hI : i=(actualPairRankPosition S P k r s).symm (Classical.choose h,c) := by
        apply (actualPairRankPosition S P k r s).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext he hc
      exact congrArg (fun j => (⟨s,r,j⟩ : PrintedRawPairSource)) hI
  · rw [dite_eq_right h]
    constructor
    · simp
    · rintro ⟨hp,_⟩
      exact (h ⟨(actualPairRankPosition S P k r s i).1,hp⟩).elim

def printedChildAtPlain {a : Ordinal.{u}} (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (h₁ : r≠k) (h₂ : r.1≠k.1+1) (h₃ : ¬(r.1=k.1+2 ∧ P.extra s=true)) :
    (P.childAt k r s).Digit ≃ ℕ := by
  have h₁' : r.1≠k.1 := fun h=>h₁ (Subtype.ext h)
  have he : P.childAt k r s = .plain := by simp [PairWindowSpec.childAt,h₁',h₂,h₃]
  exact Equiv.cast (congrArg PairChildSpec.Digit he)

def printedChildAtSplit {a : Ordinal.{u}} (P : PairWindowSpec) (k : Rank a) (s : Bool) :
    (P.childAt k k s).Digit ≃ SplitChildDigit (P.privatePart s) := by
  have he : P.childAt k k s = .split (P.privatePart s) := by simp [PairWindowSpec.childAt]
  exact Equiv.cast (congrArg PairChildSpec.Digit he)

def printedChildAtFirst {a : Ordinal.{u}} (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (hr : r.1=k.1+1) :
    (P.childAt k r s).Digit ≃ FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) s :=
  Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr s))

def printedChildAtExtra {a : Ordinal.{u}} (P : PairWindowSpec) (k r : Rank a)
    (s : Bool) (hr : r.1=k.1+2) (hs : P.extra s=true) :
    (P.childAt k r s).Digit ≃ ℕ×ℕ :=
  Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr s hs))

def printedFirstRepresentative (P : PairWindowSpec) (s : Bool)
    (kind : ActiveClassKind P.occurs s) :
    printedMemberOnSide kind.1 (fun e=> !(P.privatePart e)) s := by
  by_cases h : (!(P.privatePart s))=true
  · letI := printedMemberOnSide_singleton kind.1 (fun e=> !(P.privatePart e)) s kind.2.2 h
    exact default
  · exact classMemberRaw kind.1 (fun e=> !(P.privatePart e)) s kind.2.2 (Bool.eq_false_of_not_eq_true h) 0

def PrintedLocalMatchCell.rawAnchors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) :
    PrintedLocalMatchCell a → ℕ → List (PrintedRawPairSource (a:=a))
  | .prefixCell r p, i =>
    if hr : r.1<k.1 then
      [false,true].flatMap (fun s => PrintedRawPairSource.atPhysicalChild S P k r s p
        ((Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s hr))).symm i))
    else []
  | .shared p, i =>
    [false,true].flatMap (fun s => PrintedRawPairSource.atPhysicalChild S P k k s p
      ((printedChildAtSplit P k s).symm ⟨.inl i,trivial⟩))
  | .privateCell s p, i =>
    if h : P.privatePart s=true then PrintedRawPairSource.atPhysicalChild S P k k s p
      ((printedChildAtSplit P k s).symm ⟨.inr i,h⟩)
    else []
  | .firstClass p t, i =>
    if hr : k.1+1<a then
      let r : Rank a := ⟨_,hr⟩
      [false,true].flatMap (fun s =>
        if ht : P.occurs t ∧ t.incident s=true then
          let T : ActiveClassKind P.occurs s := ⟨t,ht⟩
          PrintedRawPairSource.atPhysicalChild S P k r s p
            ((printedChildAtFirst P k r s rfl).symm ⟨T,i,printedFirstRepresentative P s T⟩)
        else [])
    else []
  | .firstMember s p t i, j =>
    if hr : k.1+1<a then
      let r : Rank a := ⟨_,hr⟩
      if ht : P.occurs t ∧ t.incident s=true then
        if hs : (!(P.privatePart s))=false then
          let T : ActiveClassKind P.occurs s := ⟨t,ht⟩
          let v := classMemberRaw t (fun e=> !(P.privatePart e)) s ht.2 hs j
          PrintedRawPairSource.atPhysicalChild S P k r s p
            ((printedChildAtFirst P k r s rfl).symm ⟨T,i,v⟩)
        else []
      else []
    else []
  | .extraClass s p, i =>
    if hr : k.1+2<a then
      let r : Rank a := ⟨_,hr⟩
      if hs : P.extra s=true then PrintedRawPairSource.atPhysicalChild S P k r s p
        ((printedChildAtExtra P k r s rfl hs).symm (i,0))
      else []
    else []
  | .extraMember s p i, j =>
    if hr : k.1+2<a then
      let r : Rank a := ⟨_,hr⟩
      if hs : P.extra s=true then PrintedRawPairSource.atPhysicalChild S P k r s p
        ((printedChildAtExtra P k r s rfl hs).symm (i,j))
      else []
    else []
  | .ordinary s r p, i =>
    if h : k.1<r.1 ∧ r.1≠k.1+1 ∧ ¬(r.1=k.1+2 ∧ P.extra s=true) then
      PrintedRawPairSource.atPhysicalChild S P k r s p
        ((printedChildAtPlain P k r s (fun e=>h.1.ne' (congrArg Subtype.val e)) h.2.1 h.2.2).symm i)
    else []

def TypedPairFinitePackets.rawAnchors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) : Finset (PrintedRawPairSource (a:=a)) :=
  (hB.toFinset.toList.flatMap (fun f => f.1.rawAnchors S P k f.2.1)).toFinset

theorem TypedPairFinitePackets.rawAnchors_of_fact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (c : PrintedLocalMatchCell a) (i j : ℕ) (d : PrintedRawPairSource (a:=a))
    (hf : (i,j)∈(B.cell c).graph) (hd : d∈c.rawAnchors S P k i) :
    d∈B.rawAnchors S P k hB := by
  simp only [rawAnchors,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,Set.Finite.mem_toFinset]
  refine ⟨(c,i,j),hf,hd⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.rawAnchors_of_fact
