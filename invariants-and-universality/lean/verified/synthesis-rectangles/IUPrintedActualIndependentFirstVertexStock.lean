import IUPrintedMasterNewClassesStock
import IUPrintedActualOrdinaryVertexTrialsStock
universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a} {l : Bool}

theorem EndpointNewClassTrialPort.name_injective
    (q : Rank a) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ)
    (hκ : (U.endpointPair l).extra l=true→κ.1≠.twoSided) :
    Injective (EndpointNewClassTrialPort.name (k:=k) q p κ n) := by
  intro x y e
  cases x with
  | lower d w =>
    cases y with
    | lower d' w' =>
      obtain ⟨ed,ew⟩ : d=d' ∧ w=w' := by simpa [EndpointNewClassTrialPort.name] using e
      cases ed
      cases ew
      rfl
    | privateLower => simp [EndpointNewClassTrialPort.name] at e
    | plainUpper => simp [EndpointNewClassTrialPort.name] at e
    | extraUpper r hr he d' c m =>
      simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,hκ he] at e
  | privateLower d w hd =>
    cases y with
    | lower => simp [EndpointNewClassTrialPort.name] at e
    | privateLower d' w' hd' =>
      obtain ⟨ed,ew⟩ : d=d' ∧ w=w' := by simpa [EndpointNewClassTrialPort.name] using e
      cases ed
      cases ew
      rfl
    | plainUpper => simp [EndpointNewClassTrialPort.name] at e
    | extraUpper r hr he d' c m =>
      simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,hκ he] at e
  | plainUpper r hr he i =>
    cases y with
    | lower => simp [EndpointNewClassTrialPort.name] at e
    | privateLower => simp [EndpointNewClassTrialPort.name] at e
    | plainUpper t ht he' j =>
      have er : r=t := Subtype.ext (hr.trans ht.symm)
      cases er
      have ej : i=j := by simpa [EndpointNewClassTrialPort.name] using e
      cases ej
      rfl
    | extraUpper r hr he' d c m => simp [he] at he'
  | extraUpper r hr he d c m =>
    cases y with
    | lower => simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,hκ he] at e
    | privateLower => simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,hκ he] at e
    | plainUpper t ht he' j => simp [he] at he'
    | extraUpper t ht he' d' c' m' =>
      have er : r=t := Subtype.ext (hr.trans ht.symm)
      cases er
      have ee : (d=d' ∧ c=c') ∧ m=m' := by
        simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,hκ he] at e
        exact e
      obtain ⟨⟨ed,ec⟩,em⟩ := ee
      cases ed
      cases ec
      cases em
      rfl

def endpointFirstLowerFrom (d : (scheduleNode S k).physicalParent) :
    SplitChildDigit ((U.endpointPair l).privatePart l)→EndpointNewClassTrialPort U S k l
  | ⟨.inl j,_⟩=>.lower d j
  | ⟨.inr j,h⟩=>.privateLower d j h

def endpointFirstLowerPort (j : ℕ) : EndpointNewClassTrialPort U S k l :=
  let u := U.endpointSplitPosition S k l j
  endpointFirstLowerFrom u.1 u.2

def endpointFirstUpperPort (r : Rank a) (hr : r.1=k.1+2) (j : ℕ) :
    EndpointNewClassTrialPort U S k l :=
  if he : (U.endpointPair l).extra l then
    let u := U.endpointExtraPosition S k r hr l he j
    .extraUpper r hr he u.1 u.2.1 u.2.2
  else .plainUpper r hr (Bool.eq_false_iff.mpr he) j

def EndpointNewClassTrialPort.rawRequest :
    EndpointNewClassTrialPort U S k l→ℕ ⊕ (Rank a × ℕ)
  | .lower d w => .inl (U.rawEndpointCommonSplit S k l d w)
  | .privateLower d w h=>.inl (U.rawEndpointPrivateSplit S k l h d w)
  | .plainUpper r _ _ i=>.inr (r,i)
  | .extraUpper r hr he d c m=>.inr (r,(U.endpointExtraPosition S k r hr l he).symm (d,c,m))

@[simp] theorem endpointFirstLowerPort_rawRequest (j : ℕ) :
    (endpointFirstLowerPort (U:=U) (S:=S) (k:=k) (l:=l) j).rawRequest=.inl j := by
  have E (u : (scheduleNode S k).physicalParent × SplitChildDigit ((U.endpointPair l).privatePart l)) :
      (endpointFirstLowerFrom u.1 u.2).rawRequest=.inl ((U.endpointSplitPosition S k l).symm u) := by
    rcases u with ⟨d, ⟨u,h⟩⟩
    cases u <;> rfl
  simpa only [endpointFirstLowerPort,Equiv.symm_apply_apply] using E ((U.endpointSplitPosition S k l) j)

@[simp] theorem endpointFirstUpperPort_rawRequest (r : Rank a) (hr : r.1=k.1+2) (j : ℕ) :
    (endpointFirstUpperPort (U:=U) (S:=S) (l:=l) r hr j).rawRequest=.inr (r,j) := by
  unfold endpointFirstUpperPort
  split
  · simp only [EndpointNewClassTrialPort.rawRequest,Prod.mk.eta,Equiv.symm_apply_apply]
  · rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a} {l : Bool}

def endpointIndependentTrialKind (U : CommonMiddleWindow) (l : Bool) :
    ActiveClassKind (U.endpointPair l).occurs l :=
  if he : (U.endpointPair l).extra l=true
  then ⟨if l then .rightOnly else .leftOnly,(((U.endpointPair l).extra_exact l).mp he).2,
    by cases l <;> rfl⟩
  else ⟨.twoSided,(U.endpointPair l).twoSided,rfl⟩

theorem endpointIndependentTrialKind_not_both (h : (U.endpointPair l).extra l=true) :
    (U.endpointIndependentTrialKind l).1≠.twoSided := by
  unfold endpointIndependentTrialKind
  rw [dite_eq_left h]
  cases l <;> simp

theorem endpointNewClassRaw_injective
    (q : Rank a) (hq : q.1=k.1+1) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) :
    Injective (U.endpointNewClassRaw S k q hq l p κ) := by
  intro n m e
  have E := congrArg ((U.endpointPair l).firstClassKey S k q hq l) e
  rw [(U.endpointNewClassRaw_tracks S k q hq l p κ n).2,
    (U.endpointNewClassRaw_tracks S k q hq l p κ m).2] at E
  exact congrArg (fun u : PrintedFirstClassKey=>u.2.2) E

theorem endpointNewClassRaw_parent
    (q : Rank a) (hq : q.1=k.1+1) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ) :
    (scheduleNode S q).parentSlot (U.endpointNewClassRaw S k q hq l p κ n)=p := by
  rw [←NodeChart.pairPosition_parentSlot _ ((U.endpointPair l).childAt k q l)]
  exact (U.endpointNewClassRaw_tracks S k q hq l p κ n).1

theorem endpointFirstLowerPort_reads
    (q : Rank a) (hq : q.1=k.1+1) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n j : ℕ) (A : ActualMasterBank U S k) :
    (endpointFirstLowerPort (U:=U) (S:=S) (k:=k) (l:=l) j).read q hq p κ n A=
      A (.bit k q hq.symm (Quot.mk _ (l,l,U.endpointNewClassRaw S k q hq l p κ n,j))) := by
  have E (u : (scheduleNode S k).physicalParent × SplitChildDigit ((U.endpointPair l).privatePart l)) :
      (endpointFirstLowerFrom u.1 u.2).read q hq p κ n A=
        A (.bit k q hq.symm (Quot.mk _ (l,l,U.endpointNewClassRaw S k q hq l p κ n,
          (U.endpointSplitPosition S k l).symm u))) := by
    rcases u with ⟨d, ⟨u,h⟩⟩
    cases u <;> rfl
  have EJ := E ((U.endpointSplitPosition S k l) j)
  unfold endpointFirstLowerPort
  refine EJ.trans ?_
  exact congrArg (fun w=>A (.bit k q hq.symm (Quot.mk _
    (l,l,U.endpointNewClassRaw S k q hq l p κ n,w)))) (Equiv.symm_apply_apply _ _)

theorem endpointFirstUpperPort_reads
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n j : ℕ) (A : ActualMasterBank U S k) :
    (endpointFirstUpperPort (U:=U) (S:=S) (l:=l) r hr j).read q hq p κ n A=
      A (.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
        (l,l,j,U.endpointNewClassRaw S k q hq l p κ n))) := by
  unfold endpointFirstUpperPort
  split
  · rename_i he
    change A (.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,(U.endpointExtraPosition S k r hr l he).symm
        (((U.endpointExtraPosition S k r hr l he) j).1,
          ((U.endpointExtraPosition S k r hr l he) j).2.1,
          ((U.endpointExtraPosition S k r hr l he) j).2.2),
        U.endpointNewClassRaw S k q hq l p κ n)))=_
    exact congrArg (fun w=>A (.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,w,U.endpointNewClassRaw S k q hq l p κ n)))) (Equiv.symm_apply_apply _ _)
  · rfl

theorem endpointFirstRealizes_of_all_requests (A : ActualMasterBank U S k) (l : Bool)
    (q : Rank a) (hq : q.1=k.1+1) (p : (scheduleNode S q).physicalParent)
    (F : OrdinaryVertexPattern q) (N : ℕ)
    (all : ∀ (l : Bool) (q : Rank a) (hq : q.1=k.1+1)
      (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
      (F : Finset (EndpointNewClassTrialPort U S k l)),
      Injective (fun t : F=>t.1.name q p κ 0)→∀ bits : F→Bool,
      ∀ N,∃ n≥N,∀ t : F,t.1.read q hq p κ n A=bits t) :
    ∃ n≥N, U.OrdinaryVertexRealizes S k A l l F
      (U.endpointNewClassRaw S k q hq l p (U.endpointIndependentTrialKind l) n) := by
  let κ := U.endpointIndependentTrialKind l
  let f : F.lower⊕F.upper→EndpointNewClassTrialPort U S k l := fun u=>match u with
    | .inl i => endpointFirstLowerPort i.1.2
    | .inr j => endpointFirstUpperPort j.1.1.1
        (by rw [←one_add_one_eq_two,←add_assoc,←hq]; exact j.1.1.2.symm) j.1.2
  have hf : Injective f := by
    intro x y e
    have e' := congrArg EndpointNewClassTrialPort.rawRequest e
    rcases x with x|x <;> rcases y with y|y <;>
      simp only [f,endpointFirstLowerPort_rawRequest,endpointFirstUpperPort_rawRequest,
        Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at e'
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext
        (Subtype.ext (occurrencePredUnique x.1.1.2 y.1.1.2)) e'))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext e'.1) e'.2))
  let C := Finset.univ.image f
  have hfi (t : C) : ∃ x, f x=t := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp t.2
    exact ⟨x,e⟩
  let V : F.lower⊕F.upper→Bool := Sum.elim F.lowerValue F.upperValue
  obtain ⟨n,hn,h⟩ := all l q hq p κ C
    ((EndpointNewClassTrialPort.name_injective q p κ 0 endpointIndependentTrialKind_not_both).comp Subtype.val_injective)
    (fun t => V (hfi t).choose) N
  have h' (x : F.lower⊕F.upper) : (f x).read q hq p κ n A=V x := by
    let t : C := ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    exact (h t).trans (congrArg V (hf (hfi t).choose_spec))
  refine ⟨n,hn,⟨fun j=>?_,fun j=>?_,fun j=>?_⟩⟩
  · have e : j.1.1.1=k := occurrencePredUnique j.1.1.2 hq.symm
    have E := h' (.inl j)
    rw [show f (.inl j)=endpointFirstLowerPort j.1.2 by rfl,endpointFirstLowerPort_reads] at E
    revert E
    simp only [V,Sum.elim_inl]
    exact fun E => by subst_vars; exact E
  · have E := h' (.inr j)
    rw [show f (.inr j)=endpointFirstUpperPort j.1.1.1 _ j.1.2 by rfl,endpointFirstUpperPort_reads] at E
    exact E
  · exact False.elim (j.1.1.down.succ_ne k.1 (by rw [succ_eq_add_one,hq]))
 
end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointFirstRealizes_of_all_requests
