import IUPrintedPairFilledOldTraceStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

theorem printedPair_noLimit_below_omega (ha : a≤ω) (r : Rank a) :
    ¬IsSuccLimit r.1 := fun h=>(not_lt_of_ge (omega0_le_of_isSuccLimit h)) (r.2.trans_le ha)

theorem printedPair_noOccurrence_below_omega (ha : a≤ω) (r : Rank a) :
    ¬Nonempty (Occurrence L r) := fun ⟨o⟩=>printedPair_noLimit_below_omega ha o.limit o.isLimit

private theorem rawOrdinaryLanes (r : Rank a) (h : ¬Nonempty (Occurrence L r)) (i : ℕ) :
    (∃ k,i=printedPairAllOldSlot S r k) ∨ (∃ k,i=printedPairAllControlSlot S r k) ∨
      ∃ k,i=printedPairUpperSeparatorSlot S r k := by
  obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
  have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  rcases E with rfl|rfl|rfl
  · exact Or.inl ⟨j,by rw [printedPairAllOldSlot,dite_eq_right h]⟩
  · exact Or.inr (Or.inr ⟨j,by rw [printedPairUpperSeparatorSlot,dite_eq_right h]⟩)
  · exact Or.inr (Or.inl ⟨j,by rw [printedPairAllControlSlot,dite_eq_right h]⟩)

private theorem pairBase_other_raw_inj (x z : Diagram D) (r : Rank a) (h0 : r.1=0) (i j : ℕ)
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

/-- The presently constructed filled carrier respects literal raw
injectivity throughout every tower of height at most omega. The
bound is not a count for the full arbitrary-height statement. -/
theorem printedPairFilled_mapsTo_generic_at_most_omega (hc : Countable (Rank a)) (ha : a≤ω) :
    MapsTo (fun x : Diagram D=>printedPairFilled S x x)
      (printedGenericDiagrams D) (printedGenericDiagrams D) := by
  intro x hx r i j h
  let X := printedPairFilled S x x
  change X r i=X r j at h
  have hX := printedGenericDiagrams_injective D a hx
  have phi : vertexEq D X X r i j := by
    rw [vertexEq_unfold D X X]
    rw [h]
    rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hl
    · have e : (printedDiagramSpec S).shape r=.base h0 := by
        change scheduleShape S r=.base h0
        rw [scheduleShape,dite_eq_left h0]
      have H (c : Shape r) (he : c=.base h0) (p : c.Entry) :
          shapeEq c (fun t=>vertexEq D X X t.1) p p i j := by
        subst c
        rfl
      exact H _ e _
    · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
      have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
      let s : Rank a := ⟨q,hlt.trans r.2⟩
      obtain ⟨pa,hLt,e⟩ := shape_at_successor (show s.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
      have hPa : pa=none := by
        have h' := (printedDiagramAddressData S).nodeParent r
        change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
        rw [e,scheduleNode,dite_eq_right (printedPair_noOccurrence_below_omega (L:=L) ha r)] at h'
        exact h'
      subst pa
      have H (c : Shape r) (he : c=.successor ⟨s,hLt⟩ hq' none) (p : c.Entry) :
          shapeEq c (fun t=>vertexEq D X X t.1) p p i j := by
        subst c
        have hRF (i : ℕ) : vertexEq D X X s i i :=
          (alphabetNameEq_actual D X X s i i).mp (alphabetNameEq_refl D L hc X (.actual s i))
        exact ⟨⟨fun i h=>⟨i,h,hRF i⟩,fun i h=>⟨i,h,hRF i⟩⟩,trivial⟩
      exact H _ e _
    · exact (printedPair_noLimit_below_omega ha r hl).elim
  by_cases hiO : ∃ k,i=printedPairAllOldSlot S r k
  · obtain ⟨k,rfl⟩ := hiO
    obtain ⟨l,rfl,hl⟩ := printedPairFilled_old_image S hc x x x x r k j phi
    exact congrArg (printedPairAllOldSlot S r) (hX r r.2 k l hl)
  by_cases hiC : ∃ k,i=printedPairAllControlSlot S r k
  · obtain ⟨k,rfl⟩ := hiC
    exact ((printedPairFilled_control_unique S x x x x r k j).mp
      (printedPair_value_flip S hc X X r _ _ phi)).symm
  have hjO : ¬∃ k,j=printedPairAllOldSlot S r k := by
    rintro ⟨k,rfl⟩
    obtain ⟨l,hl,_⟩ := printedPairFilled_old_image S hc x x x x r k i
      (printedPair_value_flip S hc X X r _ _ phi)
    exact hiO ⟨l,hl⟩
  have hjC : ¬∃ k,j=printedPairAllControlSlot S r k := by
    rintro ⟨k,rfl⟩
    exact hiC ⟨k,(printedPairFilled_control_unique S x x x x r k i).mp phi⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hl
  · exact pairBase_other_raw_inj S x x r h0 i j hiO hiC hjO hjC h
  · have ho := printedPair_noOccurrence_below_omega (L:=L) ha r
    obtain ⟨k,rfl⟩ := (rawOrdinaryLanes S r ho i).resolve_left hiO |>.resolve_left hiC
    obtain ⟨l,rfl⟩ := (rawOrdinaryLanes S r ho j).resolve_left hjO |>.resolve_left hjC
    have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
    have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
    let s : Rank a := ⟨q,hlt.trans r.2⟩
    have ht := (printedPairFilled_separator_vertexEq S hc x x x x r s hq' k l).mp phi
    exact congrArg (printedPairUpperSeparatorSlot S r) (hX s s.2 k l ht)
  · exact (printedPair_noLimit_below_omega ha r hl).elim

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_mapsTo_generic_at_most_omega
