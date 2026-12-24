import IUPrintedMasterNewClassesStock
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

def ActualMasterSite.extraLabel (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true)
    (s : ActualMasterSite U S k) : Option PrintedThreeTowerBit := by
  cases s with
  | bit q t h x =>
    by_cases eq : q=r
    · subst q
      have hlt : k.1<r.1 := by rw [hr,←one_add_one_eq_two,←add_assoc]; exact (lt_add_one _).trans (lt_add_one _)
      have ht : t.1≠k.1+2 := fun e=>(lt_add_one r.1).ne' (h.trans (e.trans hr.symm))
      let z := U.independentPhysicalBitEquiv S k r t h hlt ht x
      if hT : z.1 = (if l then PhysicalTower.right else PhysicalTower.left) then
        let e := U.endpointExtraPosition S k r hr l he z.2.2
        exact some (.extraAbove l (((scheduleNode S r).physicalParentCode e.1,e.2.1),e.2.2) z.2.1)
      else exact none
    · exact (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) q t h x).windowLabel gap
  | payload _ _ _ => exact none
  | path _ _ _ => exact none

theorem extraMasterUpperLabel (gap : PrintedWidthTwo (L:=L) a)
    (r t : Rank a) (hr : r.1=k.1+2) (h : r.1+1=t.1)
    (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m i : ℕ) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) r t h (Quot.mk _
      (l,l,i,U.endpointNewExtraRaw S k r hr l he p c m))).extraLabel gap r hr l he=
      some (.extraAbove l (((scheduleNode S r).physicalParentCode p,c),m) i) := by
  cases l <;> simp only [ActualMasterSite.extraLabel,independentPhysicalBitEquiv,
    independentPhysicalBit,Equiv.coe_fn_mk,endpointNewExtraRaw,
    Equiv.apply_symm_apply] <;> rfl

theorem extraMasterLowerLabel (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (l : Bool) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ)
    (d : (scheduleNode S q).physicalParent) (v : U.EndpointMember l) :
    (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) q r h (Quot.mk _
      (l,l,U.endpointNewExtraRaw S k r hr l he p c m,
        (U.endpointSuccessorPosition S k q hq l).symm (d,v)))).extraLabel gap r hr l he=
      some (.upperEndpoint true l (U.endpointBitRow l ((scheduleNode S q).physicalParentCode d) v)
        (((scheduleNode S r).physicalParentCode p,c),m)) := by
  have hne : q≠r := ((lt_add_one q.1).trans_eq h).ne' ∘ congrArg Subtype.val ∘ Eq.symm
  simp only [ActualMasterSite.extraLabel,dite_eq_right hne]
  rw [ActualMasterSite.windowLabel_next gap q r h hq hr,U.nextPhysicalBitName_endpoint]
  simp only [actualEndpointNextOwner,dite_eq_left he,Equiv.apply_symm_apply]
  unfold endpointNewExtraRaw
  rw [U.endpointExtraPosition_key_member S k r hr l he,Equiv.apply_symm_apply]

inductive ExtraVertexTrialPort (U : CommonMiddleWindow)
    (S : PrintedSchedule L a) (q r : Rank a) (l : Bool)
  | lower (d : (scheduleNode S q).physicalParent) (v : U.EndpointMember l)
  | upper (t : Rank a) (h : r.1+1=t.1) (i : ℕ)

instance extraVertexTrialPort_countable [Countable (Rank a)] (q r : Rank a) (l : Bool) :
    Countable (ExtraVertexTrialPort U S q r l) := by
  letI := (scheduleNode S q).physicalParentCode.injective.countable
  let f : ExtraVertexTrialPort U S q r l→
      (((scheduleNode S q).physicalParent×U.EndpointMember l) ⊕
        ({t : Rank a // r.1+1=t.1}×ℕ))
    | .lower d v=>.inl (d,v)
    | .upper t h i=>.inr (⟨t,h⟩,i)
  apply Function.Injective.countable (f:=f)
  intro x y h
  cases x <;> cases y <;> simp_all [f]

def ExtraVertexTrialPort.site {q r : Rank a} {l : Bool}
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) :
    ExtraVertexTrialPort U S q r l→ActualMasterSite U S k
  | .lower d v=>.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,U.endpointNewExtraRaw S k r hr l he p c m,
        (U.endpointSuccessorPosition S k q hq l).symm (d,v)))
  | .upper t h i=>.bit r t h (Quot.mk _ (l,l,i,U.endpointNewExtraRaw S k r hr l he p c m))

def ExtraVertexTrialPort.port {q r : Rank a} {l : Bool} :
    ExtraVertexTrialPort U S q r l→PrintedJunctionEndMember ⊕ ℕ
  | .lower d v=>.inl (U.endpointBitRow l ((scheduleNode S q).physicalParentCode d) v)
  | .upper _ _ i=>.inr i

theorem ExtraVertexTrialPort.port_injective {q r : Rank a} {l : Bool} :
    Injective (ExtraVertexTrialPort.port : ExtraVertexTrialPort U S q r l→PrintedJunctionEndMember⊕ℕ) := by
  intro x y e
  cases x <;> cases y <;> simp only [ExtraVertexTrialPort.port,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at e
  · rename_i d v d' v'
    have hd : d=d' := (scheduleNode S q).physicalParentCode.injective (congrArg (fun x : PrintedJunctionEndMember=>x.1.1) e)
    subst d'
    rw [U.endpointBitRow_injective l _ e]
  · rename_i t h i t' h' i'
    have ht : t=t' := Subtype.ext (h.symm.trans h')
    subst t' i'
    rfl

def ExtraVertexTrialPort.name {q r : Rank a} {l : Bool}
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) :
    ExtraVertexTrialPort U S q r l→PrintedThreeTowerBit
  | .lower d v=>.upperEndpoint true l (U.endpointBitRow l ((scheduleNode S q).physicalParentCode d) v)
      (((scheduleNode S r).physicalParentCode p,c),m)
  | .upper _ _ i=>.extraAbove l (((scheduleNode S r).physicalParentCode p,c),m) i

theorem ExtraVertexTrialPort.label {q r : Rank a} {l : Bool}
    (gap : PrintedWidthTwo (L:=L) a)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) (x : ExtraVertexTrialPort U S q r l) :
    (x.site hq hr he p c m).extraLabel gap r hr l he=some (x.name p c m) := by
  cases x with
  | lower d v=>exact extraMasterLowerLabel gap q r hq hr (windowSecond_edge k q r hq hr) l he p c m d v
  | upper t h i=>exact extraMasterUpperLabel gap r t hr h l he p c m i

def ExtraVertexTrialPort.privateEnough {q r : Rank a} {l : Bool} :
    ExtraVertexTrialPort U S q r l→Prop
  | .lower _ v=>v.1.1≠.twoSided
  | .upper ..=>True

theorem ExtraVertexTrialPort.privateName {q r : Rank a} {l : Bool}
    (p : (scheduleNode S r).physicalParent) (c n : ℕ) (t : ExtraVertexTrialPort U S q r l)
    (h : t.privateEnough) :
    t.name p c n=printedExtraMemberPort l ((scheduleNode S r).physicalParentCode p,c) n t.port := by
  cases t with
  | lower d v=>
    have he := U.endpointExtra_confinedZero l ((scheduleNode S q).physicalParentCode d) ⟨v,h⟩
    exact (printedExtraMemberPort_on_actualLower l _ n _ he).symm
  | upper _ _ _=>rfl

theorem ExtraVertexTrialPort.site_fibre {q r : Rank a} {l : Bool}
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) (t : ExtraVertexTrialPort U S q r l) :
    (t.site hq hr he p c m).Fibre=Bool := by cases t <;> rfl

def ExtraVertexTrialPort.read {q r : Rank a} {l : Bool}
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) (t : ExtraVertexTrialPort U S q r l)
    (A : ActualMasterBank U S k) : Bool :=
  Eq.mp (t.site_fibre hq hr he p c m) (A (t.site hq hr he p c m))

def resetExtraTrialClassNumber (n : ℕ) : PrintedThreeTowerBit→PrintedThreeTowerBit
  | .extraCommon l c (p,_)=>.extraCommon l c (p,n)
  | .extraPrivate l c ((p,_),m)=>.extraPrivate l c ((p,n),m)
  | .extraAbove l ((p,_),m) u=>.extraAbove l ((p,n),m) u
  | t=>t

def extraTrialClassNumber : PrintedThreeTowerBit→ℕ
  | .extraCommon _ _ (_,n) | .extraPrivate _ _ ((_,n),_) | .extraAbove _ ((_,n),_) _=>n
  | _=>0

theorem ExtraVertexTrialPort.resetClass {q r : Rank a} {l : Bool}
    (p : (scheduleNode S r).physicalParent) (c n m : ℕ) (t : ExtraVertexTrialPort U S q r l) :
    resetExtraTrialClassNumber n (t.name p c m)=t.name p n m := by
  cases t with
  | lower d v=>
    cases h : (U.endpointBitRow l ((scheduleNode S q).physicalParentCode d) v).1.2.1 <;>
      simp [ExtraVertexTrialPort.name,PrintedThreeTowerBit.upperEndpoint,h,resetExtraTrialClassNumber]
  | upper _ _ _=>rfl

theorem ExtraVertexTrialPort.classNumber {q r : Rank a} {l : Bool}
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) (t : ExtraVertexTrialPort U S q r l) :
    extraTrialClassNumber (t.name p c m)=c := by
  cases t with
  | lower d v=>
    cases h : (U.endpointBitRow l ((scheduleNode S q).physicalParentCode d) v).1.2.1 <;>
      simp [ExtraVertexTrialPort.name,PrintedThreeTowerBit.upperEndpoint,h,extraTrialClassNumber]
  | upper _ _ _=>rfl

theorem one_extra_fill_patterns (gap : PrintedWidthTwo (L:=L) a)
    {q r : Rank a} {l : Bool} (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent)
    (c m : ℕ→ℕ) (fresh : PrintedThreeTowerBit→ℕ) (F : Finset (ExtraVertexTrialPort U S q r l))
    (hInj : ∀ n,Injective (fun j : F=>j.1.name p (c n) (m n)))
    (hFresh : ∀ n (j : F),fresh (j.1.name p (c n) (m n))=n) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ z : F,z.1.read hq hr he p (c n) (m n) A=bits z}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro N
  let site (n : ℕ) (z : F) := z.1.site hq hr he p (c n) (m n)
  let V (n : ℕ) (z : F) : Set ((site n z).Fibre) :=
    {x | Eq.mp (z.1.site_fibre hq hr he p (c n) (m n)) x=bits z}
  have hV (n : ℕ) (z : F) : IsOpen (V n z) := by
    rcases z with ⟨z,hz⟩
    cases z <;> change IsOpen ({a : Bool | _} : Set Bool) <;> exact isOpen_discrete _
  have hNE (n : ℕ) (z : F) : (V n z).Nonempty :=
    ⟨Eq.mp (z.1.site_fibre hq hr he p (c n) (m n)).symm (bits z),by simp [V]⟩
  have hi (n : ℕ) : Injective (site n) := by
    intro z w e
    apply hInj n
    exact Option.some.inj ((z.1.label gap hq hr he p (c n) (m n)).symm.trans
      ((congrArg (ActualMasterSite.extraLabel gap r hr l he) e).trans (w.1.label gap hq hr he p (c n) (m n))))
  have hIdx (n : ℕ) (z : F) :
      (((site n z).extraLabel gap r hr l he).map fresh).getD 0=n := by
    dsimp only [site]
    rw [z.1.label gap hq hr he p (c n) (m n)]
    exact hFresh n z
  exact printedMixedFreshTrial_residual ActualMasterSite.Fibre site V hV hNE hi
    (fun a=>((a.extraLabel gap r hr l he).map fresh).getD 0) hIdx N

theorem one_extra_newMember_actual_patterns (gap : PrintedWidthTwo (L:=L) a)
    {q r : Rank a} {l : Bool} (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c : ℕ) (F : Finset (ExtraVertexTrialPort U S q r l))
    (hF : ∀ t : F,t.1.privateEnough) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ z : F,z.1.read hq hr he p c n A=bits z}∈residual _ := by
  apply one_extra_fill_patterns gap hq hr he p (fun _=>c) id printedNewExtraMemberNumber F ?_ ?_ bits
  · intro n x y e
    apply Subtype.ext
    apply ExtraVertexTrialPort.port_injective
    apply printedExtraMemberPort_injective l ((scheduleNode S r).physicalParentCode p,c) n
    exact (x.1.privateName p c n (hF x)).symm.trans (e.trans (y.1.privateName p c n (hF y)))
  · intro n z
    rw [id_eq,z.1.privateName p c n (hF z)]
    cases z.1.port <;> rfl

theorem one_extra_newClassWithMember_actual_patterns (gap : PrintedWidthTwo (L:=L) a)
    {q r : Rank a} {l : Bool} (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (F : Finset (ExtraVertexTrialPort U S q r l))
    (hF : Injective (fun z : F=>z.1.name p 0 0)) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ z : F,z.1.read hq hr he p n 0 A=bits z}∈residual _ := by
  apply one_extra_fill_patterns gap hq hr he p id (fun _=>0) extraTrialClassNumber F ?_ ?_ bits
  · intro n x y e
    apply hF
    simpa only [ExtraVertexTrialPort.resetClass] using congrArg (resetExtraTrialClassNumber 0) e
  · exact fun n z=>z.1.classNumber p n 0

theorem all_extra_member_and_joint_class_patterns [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
      (l : Bool) (he : (U.endpointPair l).extra l=true) (p : (scheduleNode S r).physicalParent)
      (F : Finset (ExtraVertexTrialPort U S q r l)) (bits : F→Bool),
      ((∀ z : F,z.1.privateEnough)→∀ c N,∃ n≥N,∀ z : F,z.1.read hq hr he p c n A=bits z) ∧
      (Injective (fun z : F=>z.1.name p 0 0)→∀ N,∃ n≥N,∀ z : F,z.1.read hq hr he p n 0 A=bits z)}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro q
  apply eventually_countable_forall.mpr
  intro r
  apply eventually_countable_forall.mpr
  intro hq
  apply eventually_countable_forall.mpr
  intro hr
  apply eventually_countable_forall.mpr
  intro l
  apply eventually_countable_forall.mpr
  intro he
  letI : Countable (scheduleNode S r).physicalParent := (scheduleNode S r).physicalParentCode.injective.countable
  apply eventually_countable_forall.mpr
  intro p
  apply eventually_countable_forall.mpr
  intro F
  apply eventually_countable_forall.mpr
  intro bits
  refine inter_mem ?_ ?_
  · apply eventually_countable_forall.mpr
    intro hF
    exact eventually_countable_forall.mpr (fun c=>one_extra_newMember_actual_patterns gap hq hr he p c F hF bits)
  · exact eventually_countable_forall.mpr (fun hF=>one_extra_newClassWithMember_actual_patterns gap hq hr he p F hF bits)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_extra_member_and_joint_class_patterns