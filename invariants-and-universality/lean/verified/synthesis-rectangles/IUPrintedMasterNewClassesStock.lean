import IUPrintedActualMasterBankStock
import IUPrintedActualMixedSplitWithOwnersStock
universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def ActualMasterSite.windowLabel (gap : PrintedWidthTwo (L:=L) a) :
    ActualMasterSite U S k→Option PrintedThreeTowerBit := by
  intro x
  cases x with
  | bit q r h x =>
    by_cases f : q=k
    · subst q
      exact some (U.firstPhysicalNameOnQuotient S gap k r h.symm x)
    · by_cases hq : q.1=k.1+1
      · by_cases hr : r.1=k.1+2
        · exact some (U.nextPhysicalNameOnQuotient S gap k q r h hq hr x)
        · exact none
      · exact none
  | payload _ _ _=>exact none
  | path _ _ _=>exact none

theorem ActualMasterSite.windowLabel_first (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (h : r.1=k.1+1) (x : BitSite) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) k r h.symm (Quot.mk _ x)).windowLabel gap=
      some (U.firstPhysicalBitName S k r h x) := by
  simp only [ActualMasterSite.windowLabel]
  rfl

theorem ActualMasterSite.windowLabel_next (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (x : BitSite) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) q r h (Quot.mk _ x)).windowLabel gap=
      some (U.nextPhysicalBitName S k q r hq hr x) := by
  have hne : q≠k := fun e=>(lt_add_one k.1).ne ((congrArg Subtype.val e).symm.trans hq)
  simp only [ActualMasterSite.windowLabel,dite_eq_right hne,dite_eq_left hq,dite_eq_left hr]
  rfl

theorem residual_actualMaster_windowPatterns (gap : PrintedWidthTwo (L:=L) a)
    {F : Type v} [Finite F] (site : ℕ→F→ActualMasterSite U S k)
    (port : ℕ→F→PrintedThreeTowerBit) (hPort : ∀ n,Injective (port n))
    (hL : ∀ n i,(site n i).windowLabel gap=some (port n i))
    (num : PrintedThreeTowerBit→ℕ) (hNum : ∀ n i,num (port n i)=n)
    (V : ∀ n i,Set ((site n i).Fibre))
    (hV : ∀ n i,IsOpen (V n i)) (hNE : ∀ n i,(V n i).Nonempty) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ i,A (site n i)∈V n i}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro N
  apply printedMixedFreshTrial_residual ActualMasterSite.Fibre site V hV hNE
    (fun n i j e=>hPort n (Option.some.inj ((hL n i).symm.trans
      ((congrArg (ActualMasterSite.windowLabel gap) e).trans (hL n j)))))
    (fun j=>((j.windowLabel gap).map num).getD 0) _ N
  intro n i
  rw [hL n i]
  exact hNum n i

theorem bitTag_eq_of_allBoolTests {B : Type} (x y : B) (h : ∀ g : B→Bool,g x=g y) : x=y := by
  have e := h (fun t=>decide (t=y))
  simpa using e

def endpointNewClassRaw (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q : Rank a)
    (hq : q.1=k.1+1) (l : Bool) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ) : ℕ :=
  (U.endpointSuccessorPosition S k q hq l).symm (p,U.endpointMemberZero l (κ,n))

theorem endpointNewClassRaw_tracks (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q : Rank a)
    (hq : q.1=k.1+1) (l : Bool) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k q l (U.endpointNewClassRaw S k q hq l p κ n)).1=p ∧
      (U.endpointPair l).firstClassKey S k q hq l (U.endpointNewClassRaw S k q hq l p κ n)=
        ((scheduleNode S q).physicalParentCode p,κ.1,n) := by
  have hp := (U.endpointSuccessorPosition S k q hq l).apply_symm_apply (p,U.endpointMemberZero l (κ,n))
  have h1 : (actualPairRankPosition S (U.endpointPair l) k q l
      (U.endpointNewClassRaw S k q hq l p κ n)).1=p := congrArg Prod.fst hp
  have h2 : (U.endpointSuccessorPosition S k q hq l
      (U.endpointNewClassRaw S k q hq l p κ n)).2=U.endpointMemberZero l (κ,n) := congrArg Prod.snd hp
  refine ⟨h1,?_⟩
  unfold PairWindowSpec.firstClassKey
  rw [h1,←U.endpointSuccessorPosition_raw S k q hq l,h2]
  rfl

theorem endpointNewClassRaw_lowerLabel (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ)
    (d : (scheduleNode S k).physicalParent) (w : ℕ) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) k q hq.symm (Quot.mk _
      (l,l,U.endpointNewClassRaw S k q hq l p κ n,U.rawEndpointCommonSplit S k l d w))).windowLabel gap=
      some (.common l ((scheduleNode S q).physicalParentCode p)
        (.endpoint (decide (κ.1=.twoSided))) n (Nat.pair ((scheduleNode S k).physicalParentCode d) w)) := by
  rw [ActualMasterSite.windowLabel_first]
  apply congrArg some
  apply bitTag_eq_of_allBoolTests
  intro A
  let B : U.GlobalBits S k := fun _ _ _ _=>false
  have hh := newEndpointFirstClass_lower_bit B gap A q hq l p κ n d w
  change (B.useWindow gap A).atSite k q hq.symm (l,l,U.endpointNewClassRaw S k q hq l p κ n,
    U.rawEndpointCommonSplit S k l d w)=_ at hh
  rwa [B.useWindow_first gap A q hq] at hh

theorem endpointNewClassRaw_noExtra_upperLabel (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool)
    (hex : (U.endpointPair l).extra l=false) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n i : ℕ) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) q r h (Quot.mk _
      (l,l,i,U.endpointNewClassRaw S k q hq l p κ n))).windowLabel gap=
      some (.endpointAbove l (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0) i) := by
  rw [ActualMasterSite.windowLabel_next gap q r h hq hr]
  apply congrArg some
  apply bitTag_eq_of_allBoolTests
  intro A
  let B : U.GlobalBits S k := fun _ _ _ _=>false
  have hh := newEndpointFirstClass_ordinary_upper_bit B gap A q r h hq hr l hex p κ n i
  change (B.useWindow gap A).atSite q r h (l,l,i,U.endpointNewClassRaw S k q hq l p κ n)=_ at hh
  rwa [B.useWindow_next gap A q r h hq hr] at hh

theorem endpointNewClassRaw_extra_upperLabel (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool)
    (hex : (U.endpointPair l).extra l=true) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ)
    (b : (scheduleNode S r).physicalParent) (x m : ℕ) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) q r h (Quot.mk _
      (l,l,(U.endpointExtraPosition S k r hr l hex).symm (b,x,m),U.endpointNewClassRaw S k q hq l p κ n))).windowLabel gap=
      some (PrintedThreeTowerBit.upperEndpoint true l
        (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0)
        (((scheduleNode S r).physicalParentCode b,x),m)) := by
  rw [ActualMasterSite.windowLabel_next gap q r h hq hr]
  apply congrArg some
  apply bitTag_eq_of_allBoolTests
  intro A
  let B : U.GlobalBits S k := fun _ _ _ _=>false
  have hh := newEndpointFirstClass_extra_upper_bit B gap A q r h hq hr l hex p κ n b x m
  change (B.useWindow gap A).atSite q r h
    (l,l,(U.endpointExtraPosition S k r hr l hex).symm (b,x,m),U.endpointNewClassRaw S k q hq l p κ n)=_ at hh
  rwa [B.useWindow_next gap A q r h hq hr] at hh

theorem endpointNewClassRaw_privateLowerLabel (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool) (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ)
    (d : (scheduleNode S k).physicalParent) (w : ℕ) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) k q hq.symm (Quot.mk _
      (l,l,U.endpointNewClassRaw S k q hq l p κ n,U.rawEndpointPrivateSplit S k l he d w))).windowLabel gap=
      some (.endpointPrivate l (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0)
        (Nat.pair ((scheduleNode S k).physicalParentCode d) w)) := by
  rw [ActualMasterSite.windowLabel_first gap q hq,U.firstPhysical_private_endpoint_raw S k q hq l he,
    endpointNewClassRaw,Equiv.apply_symm_apply,U.endpointMemberZero_row]
  rfl

inductive EndpointNewClassTrialPort (U : CommonMiddleWindow)
    (S : PrintedSchedule L a) (k : Rank a) (l : Bool)
  | lower (d : (scheduleNode S k).physicalParent) (w : ℕ)
  | privateLower (d : (scheduleNode S k).physicalParent) (w : ℕ) (he : (U.endpointPair l).privatePart l=true)
  | plainUpper (r : Rank a) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=false) (i : ℕ)
  | extraUpper (r : Rank a) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
      (d : (scheduleNode S r).physicalParent) (c m : ℕ)

instance endpointNewClassTrialPort_countable [Countable (Rank a)] (l : Bool) :
    Countable (EndpointNewClassTrialPort U S k l) := by
  let I := (scheduleNode S k).physicalParent×ℕ
  let K := {r : Rank a // r.1=k.1+2}
  letI (r : Rank a) := (scheduleNode S r).physicalParentCode.injective.countable
  let f : EndpointNewClassTrialPort U S k l→
      (Bool×I) ⊕ ((K×ℕ) ⊕ (Σ r : K,(scheduleNode S r.1).physicalParent×ℕ×ℕ))
    | .lower d w=>.inl (false,d,w)
    | .privateLower d w _=>.inl (true,d,w)
    | .plainUpper r h _ i=>.inr (.inl (⟨r,h⟩,i))
    | .extraUpper r h _ d c m=>.inr (.inr ⟨⟨r,h⟩,d,c,m⟩)
  apply Function.Injective.countable (f:=f)
  intro x y h
  cases x <;> cases y <;> simp_all [f]
  all_goals aesop

theorem windowSecond_edge (k q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) :
    q.1+1=r.1 := by rw [hq,hr,add_assoc,one_add_one_eq_two]

def EndpointNewClassTrialPort.site {l : Bool} (q : Rank a) (hq : q.1=k.1+1)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) : EndpointNewClassTrialPort U S k l→ActualMasterSite U S k
  | .lower d w=>.bit k q hq.symm (Quot.mk _
      (l,l,U.endpointNewClassRaw S k q hq l p κ n,U.rawEndpointCommonSplit S k l d w))
  | .privateLower d w h=>.bit k q hq.symm (Quot.mk _
      (l,l,U.endpointNewClassRaw S k q hq l p κ n,U.rawEndpointPrivateSplit S k l h d w))
  | .plainUpper r hr _ i=>.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,i,U.endpointNewClassRaw S k q hq l p κ n))
  | .extraUpper r hr he d c m=>.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,(U.endpointExtraPosition S k r hr l he).symm (d,c,m),U.endpointNewClassRaw S k q hq l p κ n))

def EndpointNewClassTrialPort.name {l : Bool} (q : Rank a)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) : EndpointNewClassTrialPort U S k l→PrintedThreeTowerBit
  | .lower d w=>.common l ((scheduleNode S q).physicalParentCode p)
      (.endpoint (decide (κ.1=.twoSided))) n (Nat.pair ((scheduleNode S k).physicalParentCode d) w)
  | .privateLower d w _=>.endpointPrivate l
      (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0)
      (Nat.pair ((scheduleNode S k).physicalParentCode d) w)
  | .plainUpper _ _ _ i=>.endpointAbove l
      (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0) i
  | .extraUpper r _ _ d c m=>.upperEndpoint true l
      (((scheduleNode S q).physicalParentCode p,decide (κ.1=.twoSided),n),0)
      (((scheduleNode S r).physicalParentCode d,c),m)

@[simp] theorem EndpointNewClassTrialPort.site_fibre {l : Bool} (q : Rank a) (hq : q.1=k.1+1)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) (t : EndpointNewClassTrialPort U S k l) : (t.site q hq p κ n).Fibre=Bool := by
  cases t <;> rfl

theorem EndpointNewClassTrialPort.site_label (gap : PrintedWidthTwo (L:=L) a) {l : Bool}
    (q : Rank a) (hq : q.1=k.1+1)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) (t : EndpointNewClassTrialPort U S k l) :
    (t.site q hq p κ n).windowLabel gap=some (t.name q p κ n) := by
  cases t with
  | lower d w=>exact endpointNewClassRaw_lowerLabel gap q hq l p κ n d w
  | privateLower d w he=>exact endpointNewClassRaw_privateLowerLabel gap q hq l he p κ n d w
  | plainUpper r hr he i=>
    exact endpointNewClassRaw_noExtra_upperLabel gap q r (windowSecond_edge k q r hq hr) hq hr l he p κ n i
  | extraUpper r hr he d c m=>
    exact endpointNewClassRaw_extra_upperLabel gap q r (windowSecond_edge k q r hq hr) hq hr l he p κ n d c m

def resetEndpointTrialNumber (n : ℕ) : PrintedThreeTowerBit→PrintedThreeTowerBit
  | .common l p c _ z=>.common l p c n z
  | .endpointPrivate l ((p,b,_),m) u=>.endpointPrivate l ((p,b,n),m) u
  | .endpointAbove l ((p,b,_),m) u=>.endpointAbove l ((p,b,n),m) u
  | .extraCommon l (p,b,_) u=>.extraCommon l (p,b,n) u
  | .extraPrivate l ((p,b,_),m) u=>.extraPrivate l ((p,b,n),m) u
  | x=>x

theorem EndpointNewClassTrialPort.resetName {l : Bool} (q : Rank a)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n m : ℕ) (t : EndpointNewClassTrialPort U S k l) :
    resetEndpointTrialNumber m (t.name q p κ n)=t.name q p κ m := by
  cases t with
  | lower | privateLower | plainUpper=>rfl
  | extraUpper=>
    cases h : decide (κ.1=.twoSided) <;>
      simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,h,resetEndpointTrialNumber]

theorem EndpointNewClassTrialPort.name_number {l : Bool} (q : Rank a)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) (t : EndpointNewClassTrialPort U S k l) :
    printedEndpointTrialNumber (t.name q p κ n)=n := by
  cases t with
  | lower | privateLower | plainUpper=>rfl
  | extraUpper=>
    cases h : decide (κ.1=.twoSided) <;>
      simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,h,printedEndpointTrialNumber]

def EndpointNewClassTrialPort.read {l : Bool} (q : Rank a) (hq : q.1=k.1+1)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (n : ℕ) (t : EndpointNewClassTrialPort U S k l) (A : ActualMasterBank U S k) : Bool :=
  Eq.mp (t.site_fibre q hq p κ n) (A (t.site q hq p κ n))

theorem one_endpoint_newClass_actual_patterns (gap : PrintedWidthTwo (L:=L) a) {l : Bool}
    (q : Rank a) (hq : q.1=k.1+1)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
    (F : Finset (EndpointNewClassTrialPort U S k l))
    (hF : Injective (fun t : F=>t.1.name q p κ 0)) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ t : F,t.1.read q hq p κ n A=bits t}∈residual _ := by
  let V (n : ℕ) (t : F) : Set ((t.1.site q hq p κ n).Fibre) :=
    {z | Eq.mp (t.1.site_fibre q hq p κ n) z=bits t}
  suffices h : {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ t : F,A (t.1.site q hq p κ n)∈V n t}∈residual _ from h
  have hInj (n : ℕ) : Injective (fun t : F=>t.1.name q p κ n) := by
    intro x y e
    apply hF
    simpa only [EndpointNewClassTrialPort.resetName] using congrArg (resetEndpointTrialNumber 0) e
  apply residual_actualMaster_windowPatterns gap (fun n (t : F)=>t.1.site q hq p κ n)
    (fun n (t : F)=>t.1.name q p κ n) hInj
    (fun n t=>t.1.site_label gap q hq p κ n) printedEndpointTrialNumber
    (fun n t=>t.1.name_number q p κ n) V
  · intro n t
    rcases t with ⟨t,ht⟩
    unfold V
    cases t <;> change IsOpen ({z : Bool | _} : Set Bool) <;> exact isOpen_discrete _
  · intro n t
    exact ⟨Eq.mp (t.1.site_fibre q hq p κ n).symm (bits t),by simp [V]⟩

theorem all_endpoint_newClass_actual_patterns [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (l : Bool) (q : Rank a) (hq : q.1=k.1+1)
      (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
      (F : Finset (EndpointNewClassTrialPort U S k l)),
      Injective (fun t : F=>t.1.name q p κ 0)→∀ bits : F→Bool,
      ∀ N,∃ n≥N,∀ t : F,t.1.read q hq p κ n A=bits t}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro l
  apply eventually_countable_forall.mpr
  intro q
  apply eventually_countable_forall.mpr
  intro hq
  letI : Countable (scheduleNode S q).physicalParent := (scheduleNode S q).physicalParentCode.injective.countable
  letI : Countable SplitClassKind := printedClassKind_countable
  apply eventually_countable_forall.mpr
  intro p
  apply eventually_countable_forall.mpr
  intro κ
  apply eventually_countable_forall.mpr
  intro F
  apply eventually_countable_forall.mpr
  intro hF
  exact eventually_countable_forall.mpr (one_endpoint_newClass_actual_patterns gap q hq p κ F hF)

def endpointNewExtraRaw (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (n m : ℕ) : ℕ :=
  (U.endpointExtraPosition S k r hr l he).symm (p,n,m)

theorem endpointNewExtraRaw_tracks (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k r : Rank a)
    (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (n m : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k r l
      (U.endpointNewExtraRaw S k r hr l he p n m)).1=p ∧
      (U.endpointPair l).extraClassKey S k r hr l he (U.endpointNewExtraRaw S k r hr l he p n m)=
        ((scheduleNode S r).physicalParentCode p,n) := by
  have h := (U.endpointExtraPosition S k r hr l he).apply_symm_apply (p,n,m)
  refine ⟨congrArg Prod.fst h,?_⟩
  have e := U.endpointExtraPosition_key_member S k r hr l he (U.endpointNewExtraRaw S k r hr l he p n m)
  dsimp only at e
  change (U.endpointExtraPosition S k r hr l (by assumption))
    (U.endpointNewExtraRaw S k r hr l he p n m)=(p,n,m) at h
  rw [h] at e
  exact congrArg Prod.fst e

def extraClassLowerMasterSite (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (n : ℕ)
    (z : (scheduleNode S q).physicalParent×ℕ) : ActualMasterSite U S k :=
  .bit q r h (Quot.mk _ (l,l,U.endpointNewExtraRaw S k r hr l he p n 0,
    U.endpointNewClassRaw S k q hq l z.1 ⟨.twoSided,(U.endpointPair l).twoSided,rfl⟩ z.2))

theorem extraClassLowerMasterSite_label (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (n : ℕ)
    (z : (scheduleNode S q).physicalParent×ℕ) :
    (extraClassLowerMasterSite q r h hq hr l he p n z).windowLabel gap=
      some (printedExtraClassPort l ((scheduleNode S r).physicalParentCode p) n
        ((scheduleNode S q).physicalParentCode z.1,z.2)) := by
  let κ : ActiveClassKind (U.endpointPair l).occurs l := ⟨.twoSided,(U.endpointPair l).twoSided,rfl⟩
  let j := U.endpointNewClassRaw S k q hq l z.1 κ z.2
  let i := U.endpointNewExtraRaw S k r hr l he p n 0
  have hK := (U.endpointNewClassRaw_tracks S k q hq l z.1 κ z.2).2
  change (U.endpointPair l).firstClassKey S k q hq l j =
    ((scheduleNode S q).physicalParentCode z.1,.twoSided,z.2) at hK
  have hs : ((U.endpointPair l).classDigitRaw S k q hq l j).1.1=.twoSided :=
    congrArg (fun t : PrintedFirstClassKey=>t.2.1) hK
  change (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) q r h (Quot.mk _ (l,l,i,j))).windowLabel gap=_
  rw [ActualMasterSite.windowLabel_next gap q r h hq hr,
    U.nextPhysicalBitName_extraCommon S k q r hq hr l l i j he hs,hK,
    (U.endpointNewExtraRaw_tracks S k r hr l he p n 0).2]
  rfl

theorem one_endpoint_newExtraClass_actual_patterns (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (F : Finset ((scheduleNode S q).physicalParent×ℕ))
    (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ z : F,
      A (extraClassLowerMasterSite q r h hq hr l he p n z.1)=bits z}∈residual _ := by
  let name (n : ℕ) (z : F) := printedExtraClassPort l ((scheduleNode S r).physicalParentCode p) n
    ((scheduleNode S q).physicalParentCode z.1.1,z.1.2)
  have hInj (n : ℕ) : Injective (name n) := by
    intro x y hh
    have e := printedExtraClassPort_injective l ((scheduleNode S r).physicalParentCode p) n hh
    exact Subtype.ext (Prod.ext ((scheduleNode S q).physicalParentCode.injective (congrArg Prod.fst e))
      (congrArg (fun z : ℕ×ℕ=>z.2) e))
  exact residual_actualMaster_windowPatterns gap (fun n (z : F)=>extraClassLowerMasterSite q r h hq hr l he p n z.1)
    name hInj (fun n z=>extraClassLowerMasterSite_label gap q r h hq hr l he p n z.1)
    printedNewExtraClassNumber (fun _ _=>rfl)
    (fun _ z=>{bits z}) (fun _ z=>by change IsOpen ({bits z} : Set Bool); exact isOpen_discrete _) (fun _ _=>singleton_nonempty _)

theorem all_endpoint_newExtraClass_actual_patterns [Countable (Rank a)] (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (q r : Rank a) (h : q.1+1=r.1)
      (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true)
      (p : (scheduleNode S r).physicalParent) (F : Finset ((scheduleNode S q).physicalParent×ℕ))
      (bits : F→Bool), ∀ N,∃ n≥N,∀ z : F,
      A (extraClassLowerMasterSite q r h hq hr l he p n z.1)=bits z}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro q
  apply eventually_countable_forall.mpr
  intro r
  apply eventually_countable_forall.mpr
  intro h
  apply eventually_countable_forall.mpr
  intro hq
  apply eventually_countable_forall.mpr
  intro hr
  apply eventually_countable_forall.mpr
  intro l
  apply eventually_countable_forall.mpr
  intro he
  letI : Countable (scheduleNode S q).physicalParent := (scheduleNode S q).physicalParentCode.injective.countable
  letI : Countable (scheduleNode S r).physicalParent := (scheduleNode S r).physicalParentCode.injective.countable
  apply eventually_countable_forall.mpr
  intro p
  apply eventually_countable_forall.mpr
  intro F
  exact eventually_countable_forall.mpr (one_endpoint_newExtraClass_actual_patterns gap q r h hq hr l he p F)

def middleNewClassRaw (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q : Rank a)
    (hq : q.1=k.1+1) (l : Bool) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs (!l)) (n : ℕ) : ℕ :=
  (U.middleSuccessorPosition S k q hq l).symm
    (p,U.trialMember l (U.incidentClassOfKind l κ n) 0 0)

theorem middleNewClassRaw_tracks (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q : Rank a)
    (hq : q.1=k.1+1) (l : Bool) (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs (!l)) (n : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k q (!l) (U.middleNewClassRaw S k q hq l p κ n)).1=p ∧
      (U.endpointPair l).firstClassKey S k q hq (!l) (U.middleNewClassRaw S k q hq l p κ n)=
        ((scheduleNode S q).physicalParentCode p,κ.1,n) := by
  have hp := (U.middleSuccessorPosition S k q hq l).apply_symm_apply
    (p,U.trialMember l (U.incidentClassOfKind l κ n) 0 0)
  have h1 : (actualPairRankPosition S (U.endpointPair l) k q (!l)
      (U.middleNewClassRaw S k q hq l p κ n)).1=p := congrArg Prod.fst hp
  have h2 : (U.middleSuccessorPosition S k q hq l
      (U.middleNewClassRaw S k q hq l p κ n)).2=
      U.trialMember l (U.incidentClassOfKind l κ n) 0 0 := congrArg Prod.snd hp
  refine ⟨h1,?_⟩
  unfold PairWindowSpec.firstClassKey
  rw [h1]
  refine Prod.ext ?_ ?_
  · rfl
  · cases l
    · let i := U.middleNewClassRaw S k q hq false p κ n
      have e := congrArg firstSuccessorClassOwner (U.middleSuccessorPosition_left_raw S k q hq i).symm
      exact e.trans ((U.leftMemberView_class _).trans
        (congrArg (fun w : U.FirstSuccessor=>(w.1.1.1,w.1.2)) h2))
    · let i := U.middleNewClassRaw S k q hq true p κ n
      have e := congrArg firstSuccessorClassOwner (U.middleSuccessorPosition_right_raw S k q hq i).symm
      exact e.trans ((U.rightMemberView_class _).trans
        (congrArg (fun w : U.FirstSuccessor=>(w.2.1.1.1,w.2.1.2)) h2))

def middleNewClassLowerSite (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs (!l)) (n : ℕ)
    (dw : (scheduleNode S k).physicalParent×ℕ) : ActualMasterSite U S k :=
  .bit k q hq.symm (Quot.mk _ (l,!l,U.middleNewClassRaw S k q hq l p κ n,
    U.rawMiddleCommonSplit S k l dw.1 dw.2))

theorem middleNewClassLowerSite_label (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs (!l)) (n : ℕ)
    (dw : (scheduleNode S k).physicalParent×ℕ) :
    (middleNewClassLowerSite q hq l p κ n dw).windowLabel gap =
      some (.common l ((scheduleNode S q).physicalParentCode p)
        (.middle (decide (κ.1=.twoSided))) n
        (Nat.pair ((scheduleNode S k).physicalParentCode dw.1) dw.2)) := by
  unfold middleNewClassLowerSite
  rw [ActualMasterSite.windowLabel_first]
  apply congrArg some
  apply bitTag_eq_of_allBoolTests
  intro A
  let B : U.GlobalBits S k := fun _ _ _ _=>false
  have e := newMiddleFirstClass_lower_bit B gap A q hq l p κ n dw.1 dw.2
  change (B.useWindow gap A).atSite k q hq.symm (l,!l,U.middleNewClassRaw S k q hq l p κ n,
    U.rawMiddleCommonSplit S k l dw.1 dw.2)=_ at e
  rwa [B.useWindow_first gap A q hq] at e

theorem one_middle_newClass_actual_patterns (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent)
    (κ : ActiveClassKind (U.endpointPair l).occurs (!l))
    (F : Finset ((scheduleNode S k).physicalParent×ℕ)) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ z : F,
      A (middleNewClassLowerSite q hq l p κ n z.1)=bits z}∈residual _ := by
  let name (n : ℕ) (z : F) : PrintedThreeTowerBit :=
    .common l ((scheduleNode S q).physicalParentCode p) (.middle (decide (κ.1=.twoSided))) n
      (Nat.pair ((scheduleNode S k).physicalParentCode z.1.1) z.1.2)
  have hInj (n : ℕ) : Injective (name n) := by
    intro x y h
    have e := (PrintedThreeTowerBit.common.inj h).2.2.2.2
    have hh := Nat.pair_eq_pair.mp e
    exact Subtype.ext (Prod.ext ((scheduleNode S k).physicalParentCode.injective hh.1) hh.2)
  exact residual_actualMaster_windowPatterns gap
    (fun n (z : F)=>middleNewClassLowerSite q hq l p κ n z.1)
    name hInj (fun n z=>middleNewClassLowerSite_label gap q hq l p κ n z.1)
    printedEndpointTrialNumber (fun _ _=>rfl)
    (fun _ z=>{bits z}) (fun _ z=>by change IsOpen ({bits z} : Set Bool); exact isOpen_discrete _) (fun _ _=>singleton_nonempty _)

theorem all_middle_newClass_actual_patterns [Countable (Rank a)] (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
      (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs (!l))
      (F : Finset ((scheduleNode S k).physicalParent×ℕ)) (bits : F→Bool),
      ∀ N,∃ n≥N,∀ z : F,A (middleNewClassLowerSite q hq l p κ n z.1)=bits z}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro q
  apply eventually_countable_forall.mpr
  intro hq
  apply eventually_countable_forall.mpr
  intro l
  letI : Countable (scheduleNode S k).physicalParent := (scheduleNode S k).physicalParentCode.injective.countable
  letI : Countable (scheduleNode S q).physicalParent := (scheduleNode S q).physicalParentCode.injective.countable
  letI : Countable SplitClassKind := printedClassKind_countable
  apply eventually_countable_forall.mpr
  intro p
  apply eventually_countable_forall.mpr
  intro κ
  apply eventually_countable_forall.mpr
  intro F
  exact eventually_countable_forall.mpr (one_middle_newClass_actual_patterns gap q hq l p κ F)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointNewClassRaw_extra_upperLabel
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.residual_actualMaster_windowPatterns
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.one_endpoint_newClass_actual_patterns
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_endpoint_newClass_actual_patterns
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_endpoint_newExtraClass_actual_patterns
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_middle_newClass_actual_patterns