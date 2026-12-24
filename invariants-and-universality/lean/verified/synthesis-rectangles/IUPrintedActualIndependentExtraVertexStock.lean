import IUPrintedMasterExtraMemberStock
import IUPrintedActualOrdinaryVertexTrialsStock
universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

theorem ExtraVertexTrialPort.name_injective_of_extra {l : Bool} {q r : Rank a}
    (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) :
    Injective (ExtraVertexTrialPort.name (U:=U) (l:=l) (q:=q) p c m) := by
  have hs := (((U.endpointPair l).extra_exact l).mp he).1
  let u := ((scheduleNode S r).physicalParentCode p,c)
  have hrow {x y : PrintedJunctionEndMember} (hx : x.2=0) (hy : y.2=0)
      (e : PrintedThreeTowerBit.upperEndpoint true l x (u,m)=
        PrintedThreeTowerBit.upperEndpoint true l y (u,m)) : x=y := by
    by_cases hX : x.1.2.1=true <;> by_cases hY : y.1.2.1=true <;>
      simp [PrintedThreeTowerBit.upperEndpoint,hX,hY] at e
    · exact Prod.ext e (hx.trans hy.symm)
    · exact e
  intro x y e
  apply ExtraVertexTrialPort.port_injective
  rcases x with ⟨d,v⟩ | ⟨t,ht,i⟩ <;> rcases y with ⟨d',v'⟩ | ⟨t',ht',i'⟩
  · exact congrArg Sum.inl (hrow (U.endpointBitRow_singleton l _ v hs)
      (U.endpointBitRow_singleton l _ v' hs) e)
  · have ex : False := by
      simp only [ExtraVertexTrialPort.name,PrintedThreeTowerBit.upperEndpoint,ite_true] at e
      split at e <;> simp at e
    contradiction
  · have ex : False := by
      simp only [ExtraVertexTrialPort.name,PrintedThreeTowerBit.upperEndpoint,ite_true] at e
      split at e <;> simp at e
    contradiction
  · exact congrArg Sum.inr ((PrintedThreeTowerBit.extraAbove.inj e).2.2)

theorem endpointNewExtraRaw_joint_injective {r : Rank a} {l : Bool}
    (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) :
    Injective (fun n => U.endpointNewExtraRaw S k r hr l he p n 0) := by
  intro n m e
  exact congrArg (fun x=>x.2.1) ((U.endpointExtraPosition S k r hr l he).symm.injective e)

theorem endpointNewExtraRaw_parent {r : Rank a} {l : Bool}
    (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (c m : ℕ) :
    (scheduleNode S r).parentSlot (U.endpointNewExtraRaw S k r hr l he p c m)=p := by
  rw [←NodeChart.pairPosition_parentSlot _ ((U.endpointPair l).childAt k r l)]
  change ((U.endpointExtraPosition S k r hr l he) (U.endpointNewExtraRaw S k r hr l he p c m)).1=p
  unfold endpointNewExtraRaw
  rw [Equiv.apply_symm_apply]

theorem endpointExtraRealizes_of_all_requests (A : ActualMasterBank U S k) (l : Bool)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (he : (U.endpointPair l).extra l=true)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ)
    (all : ∀ (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
      (l : Bool) (he : (U.endpointPair l).extra l=true) (p : (scheduleNode S r).physicalParent)
      (F : Finset (ExtraVertexTrialPort U S q r l)) (bits : F→Bool),
      Injective (fun z : F=>z.1.name p 0 0)→∀ N,∃ n≥N,∀ z : F,z.1.read hq hr he p n 0 A=bits z) :
    ∃ n≥N, U.OrdinaryVertexRealizes S k A l l F (U.endpointNewExtraRaw S k r hr l he p n 0) := by
  let B := U.endpointSuccessorPosition S k q hq l
  let f : F.lower⊕F.upper→ExtraVertexTrialPort U S q r l := fun u=>match u with
    | .inl i => .lower (B i.1.2).1 (B i.1.2).2
    | .inr j => .upper j.1.1.1 j.1.1.2 j.1.2
  have hf : Injective f := by
    intro x y e
    rcases x with x|x <;> rcases y with y|y <;>
      simp only [f,ExtraVertexTrialPort.lower.injEq,ExtraVertexTrialPort.upper.injEq,reduceCtorEq] at e
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext
        (Subtype.ext (occurrencePredUnique x.1.1.2 y.1.1.2)) (B.injective (Prod.ext e.1 e.2))))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext e.1) e.2))
  let C := Finset.univ.image f
  have hfi (t : C) : ∃ x, f x=t := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp t.2
    exact ⟨x,e⟩
  let V : F.lower⊕F.upper→Bool := Sum.elim F.lowerValue F.upperValue
  obtain ⟨n,hn,h⟩ := all q r hq hr l he p C (fun t => V (hfi t).choose)
    ((ExtraVertexTrialPort.name_injective_of_extra he p 0 0).comp Subtype.val_injective) N
  have h' (x : F.lower⊕F.upper) : (f x).read hq hr he p n 0 A=V x := by
    let t : C := ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    exact (h t).trans (congrArg V (hf (hfi t).choose_spec))
  let i := U.endpointNewExtraRaw S k r hr l he p n 0
  refine ⟨n,hn,⟨fun j=>?_,fun j=>?_,fun j=>?_⟩⟩
  · have e : j.1.1.1=q := occurrencePredUnique j.1.1.2 (windowSecond_edge k q r hq hr)
    have E := h' (.inl j)
    change A (.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,i,B.symm ((B j.1.2).1,(B j.1.2).2))))=F.lowerValue j at E
    have R := (congrArg (fun t=>A (.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,i,t)))) (B.symm_apply_apply j.1.2)).symm.trans E
    revert R
    exact fun E => by subst_vars; exact E
  · exact h' (.inr j)
  · exact False.elim (j.1.1.down.succ_ne q.1 (by rw [succ_eq_add_one,windowSecond_edge k q r hq hr]))
 
end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointExtraRealizes_of_all_requests
