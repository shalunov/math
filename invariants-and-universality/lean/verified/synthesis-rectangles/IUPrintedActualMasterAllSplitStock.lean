import IUPrintedActualMasterSplitTrialsStock
universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option linter.style.haveILetI false

def printedFiniteWordCylinder {X : Type*} (w : List X) : Set (ℕ→X) :=
  {f | ∀ j : Fin w.length, f j.1=w.get j}

theorem printedFiniteWordCylinder_open {X : Type*} [TopologicalSpace X] [DiscreteTopology X] (w : List X) :
    IsOpen (printedFiniteWordCylinder w) := by
  have e : printedFiniteWordCylinder w=⋂ j : Fin w.length,(fun f : ℕ→X=>f j.1)⁻¹'{w.get j} := by
    ext f
    simp [printedFiniteWordCylinder]
  rw [e]
  exact isOpen_iInter_of_finite fun j=>(isOpen_discrete _).preimage (continuous_apply j.1)

theorem printedFiniteWordCylinder_nonempty {X : Type*} [Nonempty X] (w : List X) :
    (printedFiniteWordCylinder w).Nonempty := by
  refine ⟨fun i=>if h : i<w.length then w[i] else Classical.choice ‹Nonempty X›,?_⟩
  intro j
  dsimp only
  rw [dite_eq_left j.2]
  rfl

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

inductive RawSplitDemand (k : Rank a)
  | incoming (q : Rank a) (hq : q.1+1=k.1) (i : ℕ) (bit : Bool)
  | outgoing (r : Rank a) (hr : r.1=k.1+1) (i : ℕ) (bit : Bool)
  | payload (h : k.1=0) (w : List Bool)
  | path (h : IsSuccLimit k.1) (w : List ℕ)

instance rawSplitDemand_countable [Countable (Rank a)] (k : Rank a) : Countable (RawSplitDemand k) := by
  let f : RawSplitDemand k→
      ({q : Rank a // q.1+1=k.1}×ℕ×Bool) ⊕
        ((({r : Rank a // r.1=k.1+1}×ℕ×Bool)) ⊕ (List Bool⊕List ℕ))
    | .incoming q h i b=>.inl (⟨q,h⟩,i,b)
    | .outgoing r h i b=>.inr (.inl (⟨r,h⟩,i,b))
    | .payload _ w=>.inr (.inr (.inl w))
    | .path _ w=>.inr (.inr (.inr w))
  apply Function.Injective.countable (f:=f)
  intro x y e
  cases x <;> cases y <;> simp_all [f]

def ActualSplitTrialReservoir.kindTag {l b : Bool} : ActualSplitTrialReservoir U l b→ℕ
  | .commonEndpoint _=>0
  | .commonMiddle _=>1
  | .middleD _=>2
  | .endpointPrivate _ _=>3

instance actualSplitTrialReservoir_countable (l b : Bool) : Countable (ActualSplitTrialReservoir U l b) := by
  apply Function.Injective.countable (f:=ActualSplitTrialReservoir.kindTag)
  cases l <;> cases b <;> intro x y e <;> cases x <;> cases y <;>
    simp_all [ActualSplitTrialReservoir.kindTag]

structure ActualTypedSplitRequest (U : CommonMiddleWindow) (k : Rank a) (v : PrintedSplitRole) where
  l : Bool
  b : Bool
  trial : ActualSplitTrialReservoir U l b
  role_eq : trial.role=v
  req : RawSplitDemand k

instance actualTypedSplitRequest_countable [Countable (Rank a)] (v : PrintedSplitRole) :
    Countable (ActualTypedSplitRequest U k v) := by
  let f : ActualTypedSplitRequest U k v→Σ l b : Bool,ActualSplitTrialReservoir U l b×RawSplitDemand k :=
    fun w=>⟨w.l,w.b,w.trial,w.req⟩
  apply Function.Injective.countable (f:=f)
  rintro ⟨l,b,R,h,R₀⟩ ⟨l',b',R',h',R₀'⟩ e
  have el : l=l' := congrArg Sigma.fst e
  subst l'
  simp only [f,Sigma.mk.injEq,heq_eq_eq,true_and] at e
  obtain ⟨rfl,e⟩ := e
  simp_all

def ActualTypedSplitRequest.port {v : PrintedSplitRole} (S : PrintedSchedule L a)
    (t : ActualTypedSplitRequest U k v) : PrintedMixedSplitPort :=
  match t.req with
  | .incoming _ _ i _=>.incoming i
  | .outgoing r h i _=>.outgoing (t.trial.upperPort S k r h i)
  | .payload ..=>.payload
  | .path ..=>.path

def ActualTypedSplitRequest.site {v : PrintedSplitRole}
    (t : ActualTypedSplitRequest U k v) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    ActualMasterSite U S k :=
  match t.req with
  | .incoming q h i _=>t.trial.incomingSite p n q h i
  | .outgoing r h i _=>t.trial.outgoingSite p n r h i
  | .payload h _=>t.trial.payloadSite p n h
  | .path h _=>t.trial.pathSite p n h

theorem ActualTypedSplitRequest.label {v : PrintedSplitRole}
    (gap : PrintedWidthTwo (L:=L) a) (t : ActualTypedSplitRequest U k v)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (t.site p n).splitLabel gap=some ((t.port S).coordinate v ((scheduleNode S k).physicalParentCode p) n) := by
  have h := t.role_eq
  rcases t with ⟨l,b,R,h',req⟩
  cases req with
  | incoming q hq i z=>
    change (R.incomingSite p n q hq i).splitLabel gap=_
    rw [R.incomingSite_label gap p n q hq i,h']
    rfl
  | outgoing r hr i z=>
    change (R.outgoingSite p n r hr i).splitLabel gap=_
    rw [R.outgoingSite_label gap p n r hr i,h']
    rfl
  | payload hq w=>
    change (R.payloadSite p n hq).splitLabel gap=_
    rw [R.payloadSite_label gap p n hq,h']
    rfl
  | path hr w=>
    change (R.pathSite p n hr).splitLabel gap=_
    rw [R.pathSite_label gap p n hr,h']
    rfl

def rawSplitDemandFibre : RawSplitDemand k→Type
  | .incoming .. | .outgoing ..=>Bool
  | .payload ..=>PrintedCantor
  | .path ..=>ℕ→ℕ

theorem ActualTypedSplitRequest.siteFibre {v : PrintedSplitRole}
    (t : ActualTypedSplitRequest U k v) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (t.site p n).Fibre=rawSplitDemandFibre t.req := by
  rcases t with ⟨l,b,R,h,req⟩
  cases req <;> rfl

def RawSplitDemand.test (d : RawSplitDemand k) : Set (rawSplitDemandFibre d) :=
  match d with
  | .incoming _ _ _ b | .outgoing _ _ _ b=>{b}
  | .payload _ w=>printedFiniteWordCylinder w
  | .path _ w=>printedFiniteWordCylinder w

def ActualTypedSplitRequest.openTest {v : PrintedSplitRole}
    (t : ActualTypedSplitRequest U k v) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    Set ((t.site p n).Fibre) :=
  {x | Eq.mp (t.siteFibre p n) x∈t.req.test}

theorem ActualTypedSplitRequest.isOpen_test {v : PrintedSplitRole}
    (t : ActualTypedSplitRequest U k v) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    IsOpen (t.openTest p n) := by
  rcases t with ⟨l,b,R,h,req⟩
  cases req with
  | incoming _ _ _ bit | outgoing _ _ _ bit=>change IsOpen ({bit} : Set Bool); exact isOpen_discrete _
  | payload _ w=>exact printedFiniteWordCylinder_open w
  | path _ w=>exact printedFiniteWordCylinder_open w

theorem ActualTypedSplitRequest.nonempty_test {v : PrintedSplitRole}
    (t : ActualTypedSplitRequest U k v) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (t.openTest p n).Nonempty := by
  rcases t with ⟨l,b,R,h,req⟩
  cases req with
  | incoming _ _ _ bit | outgoing _ _ _ bit=>change ({bit} : Set Bool).Nonempty; exact singleton_nonempty _
  | payload _ w=>exact printedFiniteWordCylinder_nonempty w
  | path _ w=>exact printedFiniteWordCylinder_nonempty w

instance printedSplitRole_countable : Countable PrintedSplitRole := by
  let f : PrintedSplitRole→Bool ⊕ (Unit ⊕ Bool)
    | .common l=>.inl l
    | .middleD=>.inr (.inl ())
    | .endpointPrivate l=>.inr (.inr l)
  apply Function.Injective.countable (f:=f)
  intro x y h
  cases x <;> cases y <;> simp_all [f]

theorem all_actualMaster_split_requests [Countable (Rank a)] (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (v : PrintedSplitRole)
      (p : (scheduleNode S k).physicalParent) (F : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : F=>t.1.port S)→∀ N,∃ n≥N,∀ t : F,A (t.1.site p n)∈t.1.openTest p n}∈residual _ := by
  letI := (scheduleNode S k).physicalParentCode.injective.countable
  apply eventually_countable_forall.mpr
  intro v
  apply eventually_countable_forall.mpr
  intro p
  apply eventually_countable_forall.mpr
  intro F
  apply eventually_countable_forall.mpr
  intro hF
  exact residual_actualMaster_splitTrials gap v ((scheduleNode S k).physicalParentCode p)
    ⟨_,hF⟩ (fun n (t : F)=>t.1.site p n) (fun n t=>t.1.label gap p n)
    (fun n t=>t.1.openTest p n) (fun n t=>t.1.isOpen_test p n) (fun n t=>t.1.nonempty_test p n)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_actualMaster_split_requests