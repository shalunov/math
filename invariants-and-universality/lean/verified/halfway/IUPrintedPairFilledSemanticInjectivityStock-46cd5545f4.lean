import IUPrintedPairFilledGenericAtMostOmegaStock
import IUPrintedPairPersistentRecordTransferStock
import IUPrintedDiagramSemanticFiberInjectivityStock
import IUPrintedPairAddressFiberUniquenessStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

private theorem pairFiberEq_gives_value (hc : Countable (Rank a)) (x : Diagram D)
    (r : Rank a) (i j : ℕ) (h : x r i=x r j) (hp : ((printedDiagramSpec S).shape r).SameRawParent i j) :
    vertexEq D x x r i j := by
  rw [vertexEq_unfold D x x, h]
  have refl (p : Before r) (i : ℕ) : vertexEq D x x p.1 i i :=
    (alphabetNameEq_actual D x x p.1 i i).mp (alphabetNameEq_refl D L hc x (.actual p.1 i))
  have H (c : Shape r) (v : c.Entry) (hp : c.SameRawParent i j) :
      shapeEq c (fun p=>vertexEq D x x p.1) v v i j := by
    cases c with
    | base => rfl
    | limit _ p _ => exact fun n=>refl (p n) _
    | successor p _ pa =>
      refine ⟨⟨fun i hi=>⟨i,hi,refl p i⟩,fun i hi=>⟨i,hi,refl p i⟩⟩,?_⟩
      cases pa with
      | none => trivial
      | some k =>
        change k.parent i=k.parent j at hp
        change vertexEq D x x k.rank.1 (k.parent i) (k.parent j)
        rw [hp]
        exact refl k.rank _
  exact H _ _ hp

private theorem pairFiberBase_other (x z : Diagram D) (r : Rank a) (h0 : r.1=0) (i j : ℕ)
    (ho : ¬∃ k,i=printedPairAllOldSlot S r k) (hc : ¬∃ k,i=printedPairAllControlSlot S r k)
    (ho' : ¬∃ k,j=printedPairAllOldSlot S r k) (hc' : ¬∃ k,j=printedPairAllControlSlot S r k)
    (h : printedPairFilled S x z r i=printedPairFilled S x z r j) : i=j := by
  have e : (printedDiagramSpec S).shape r=.base h0 := by
    change scheduleShape S r=.base h0
    rw [scheduleShape,dite_eq_left h0]
  unfold printedPairFilled at h
  rw [printedPairAllRankPopulation_other _ _ _ _ _ (fun ⟨k,h⟩=>ho ⟨k,h.symm⟩) (fun ⟨k,h⟩=>hc ⟨k,h.symm⟩),
    printedPairAllRankPopulation_other _ _ _ _ _ (fun ⟨k,h⟩=>ho' ⟨k,h.symm⟩) (fun ⟨k,h⟩=>hc' ⟨k,h.symm⟩)] at h
  have H (c : Shape r) (he : c=.base h0) (f g : c.Entry)
      (h : printedPairPopulationOtherEntry c i f=printedPairPopulationOtherEntry c j g) : i=j := by
    subst c
    have e := congrFun h (i+2)
    change (decide (i=i) : Bool)=decide (i=j) at e
    exact of_decide_eq_true (e.symm.trans (decide_eq_true rfl))
  exact H _ e _ _ h

private theorem pairFiberLimit_other (x z : Diagram D) (r : Rank a) (hL : IsSuccLimit r.1) (i j : ℕ)
    (ho : ¬∃ k,i=printedPairAllOldSlot S r k) (hc : ¬∃ k,i=printedPairAllControlSlot S r k)
    (ho' : ¬∃ k,j=printedPairAllOldSlot S r k) (hc' : ¬∃ k,j=printedPairAllControlSlot S r k)
    (h : printedPairFilled S x z r i=printedPairFilled S x z r j) : i=j := by
  let v := printedPairFinishedAux S x z
  have nO := printedPairNoOccurrence_of_limit S r hL
  have classify (i : ℕ) (ho : ¬∃ k,i=printedPairAllOldSlot S r k)
      (hc : ¬∃ k,i=printedPairAllControlSlot S r k) : ∃ p,i=printedPairLimitMarkerSlot p := by
    obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
    have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
    rcases E with rfl|rfl|rfl
    · exact (ho ⟨j,by rw [printedPairAllOldSlot,dite_eq_right nO]⟩).elim
    · refine ⟨printedPairLimitMarkerWords j,?_⟩
      change pairOrdinarySlot (1,j)=pairOrdinarySlot (1,printedPairLimitMarkerWords.symm (printedPairLimitMarkerWords j))
      rw [Equiv.symm_apply_apply]
    · exact (hc ⟨j,by rw [printedPairAllControlSlot,dite_eq_right nO]⟩).elim
  obtain ⟨p,rfl⟩ := classify i ho hc
  obtain ⟨q,rfl⟩ := classify j ho' hc'
  let e := scheduleShape_limit S r hL
  have read (p : PrintedPairFiniteWord) : Eq.mp (congrArg Shape.Entry e)
      (printedPairFilled S x z r (printedPairLimitMarkerSlot p))=printedPairAddressMarkerPath p :=
    printedPairAllRankPopulation_marker_limit S x v r hL p
  have he := congrArg (Eq.mp (congrArg Shape.Entry e)) h
  rw [read p,read q] at he
  exact congrArg printedPairLimitMarkerSlot (printedPairAddressMarkerPath_injective he)

private theorem pairFiberMarker_ne_free (r : Rank a) (d : ℕ) :
    printedPairMarkerPayload S r≠printedPairFreePayload S r d := by
  intro h
  have he := congrFun h (printedPairAllControlSlot S r (d+2))
  have hn : printedPairAllControlSlot S r (d+2)≠printedPairAllControlSlot S r 1 := by
    intro e
    have h := printedPairAllControlSlot_injective S r e
    omega
  simp only [printedPairMarkerPayload,printedPairFreePayload,hn,or_true,decide_false,decide_true] at he
  contradiction

private theorem pairFiberFreePayload_inj (r : Rank a) :
    Injective (printedPairFreePayload S r) := by
  intro i j h
  have he := congrFun h (printedPairAllControlSlot S r (i+2))
  have hn : printedPairAllControlSlot S r (i+2)≠printedPairAllControlSlot S r 1 := by
    intro e
    have h := printedPairAllControlSlot_injective S r e
    omega
  simp only [printedPairFreePayload,hn,false_or,decide_true,eq_comm (a:=true),decide_eq_true_eq] at he
  exact Nat.add_right_cancel (printedPairAllControlSlot_injective S r he)

theorem printedPairFilled_fiber_injective (hc : Countable (Rank a)) (x z : Diagram D)
    (hx : injectivePrefixValues D a x)
    (r : Rank a) (i j : ℕ) (h : printedPairFilled S x z r i=printedPairFilled S x z r j)
    (hp : ((printedDiagramSpec S).shape r).SameRawParent i j) : i=j := by
  let X := printedPairFilled S x z
  have phi := pairFiberEq_gives_value S hc X r i j h hp
  by_cases hiO : ∃ k,i=printedPairAllOldSlot S r k
  · obtain ⟨k,rfl⟩ := hiO
    obtain ⟨l,rfl,hl⟩ := printedPairFilled_old_image S hc x x z z r k j phi
    exact congrArg (printedPairAllOldSlot S r) (hx r r.2 k l hl)
  by_cases hiC : ∃ k,i=printedPairAllControlSlot S r k
  · obtain ⟨k,rfl⟩ := hiC
    exact ((printedPairFilled_control_unique S x z x z r k j).mp
      (printedPair_value_flip S hc X X r _ _ phi)).symm
  have hjO : ¬∃ k,j=printedPairAllOldSlot S r k := by
    rintro ⟨k,rfl⟩
    obtain ⟨l,hl,_⟩ := printedPairFilled_old_image S hc x x z z r k i
      (printedPair_value_flip S hc X X r _ _ phi)
    exact hiO ⟨l,hl⟩
  have hjC : ¬∃ k,j=printedPairAllControlSlot S r k := by
    rintro ⟨k,rfl⟩
    exact hiC ⟨k,(printedPairFilled_control_unique S x z x z r k i).mp phi⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hL
  · exact pairFiberBase_other S x z r h0 i j hiO hiC hjO hjC h
  · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
    have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
    let s : Rank a := ⟨q,hlt.trans r.2⟩
    obtain ⟨pa,hLt,e⟩ := shape_at_successor (show s.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
    have hR := printedPairFilled_separator_image_of_vertexEq S hc x x z z r s hq' hLt pa e i j phi
    by_cases hiS : ∃ k,i=printedPairUpperSeparatorSlot S r k
    · obtain ⟨l,hl⟩ := hR.mp hiS
      obtain ⟨k,hk⟩ := hiS
      have hv : vertexEq D X X r (printedPairUpperSeparatorSlot S r k) (printedPairUpperSeparatorSlot S r l) := by
        rw [←hk,←hl]
        exact phi
      exact hk.trans ((congrArg (printedPairUpperSeparatorSlot S r)
        (hx s s.2 k l ((printedPairFilled_separator_vertexEq S hc x x z z r s hq' k l).mp hv))).trans hl.symm)
    have hjS := hR.not.mp hiS
    have hPa : (scheduleNode S r).parent=pa := by
      have h' := (printedDiagramAddressData S).nodeParent r
      change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
      rw [e] at h'
      exact h'.symm
    have hp' (k : ParentSpec r) (hk : (scheduleNode S r).parent=some k) : k.parent i=k.parent j := by
      have hK : pa=some k := hPa.symm.trans hk
      rw [e,hK] at hp
      exact hp
    apply printedPair_address_fiber_unique S r i j hp'
    have hh := congrArg (Eq.mp (congrArg Shape.Entry e)) h
    by_cases hi : printedPairActualMarkerSlot S r i <;> by_cases hj : printedPairActualMarkerSlot S r j
    · exact Or.inl ⟨hi,hj⟩
    · have hf : printedPairFreeSlot S r j := ⟨hjO,hjC,hjS,hj⟩
      rw [printedPairFilled_marker_read S x z r ⟨s,hLt⟩ hq' pa e i hi,
        printedPairFilled_free_read S x z r ⟨s,hLt⟩ hq' pa e j hf] at hh
      exact (pairFiberMarker_ne_free S s _ hh).elim
    · have hf : printedPairFreeSlot S r i := ⟨hiO,hiC,hiS,hi⟩
      rw [printedPairFilled_free_read S x z r ⟨s,hLt⟩ hq' pa e i hf,
        printedPairFilled_marker_read S x z r ⟨s,hLt⟩ hq' pa e j hj] at hh
      exact (pairFiberMarker_ne_free S s _ hh.symm).elim
    · have hf : printedPairFreeSlot S r i := ⟨hiO,hiC,hiS,hi⟩
      have hg : printedPairFreeSlot S r j := ⟨hjO,hjC,hjS,hj⟩
      rw [printedPairFilled_free_read S x z r ⟨s,hLt⟩ hq' pa e i hf,
        printedPairFilled_free_read S x z r ⟨s,hLt⟩ hq' pa e j hg] at hh
      exact Or.inr ⟨hf,hg,pairFiberFreePayload_inj S s hh⟩
  · exact pairFiberLimit_other S x z r hL i j hiO hiC hjO hjC h

theorem printedPairFilled_semantically_injective (hc : Countable (Rank a)) (x z : Diagram D)
    (hx : injectivePrefixValues D a x) : injectivePrefixValues D a (printedPairFilled S x z) :=
  injectivePrefixValues_of_fiber_injective D L hc (printedPairFilled S x z) a
    (fun r _=>printedPairFilled_fiber_injective S hc x z hx r)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_semantically_injective
