import IUPrintedPairFilledAuxMatchStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

private theorem pairOld_role_agree (r : Rank a) (i j : ℕ) :
    PrintedPairParentRoleAgreement S r (printedPairAllOldSlot S r i) (printedPairAllOldSlot S r j) := by
  constructor
  · exact ⟨fun _=>⟨j,rfl⟩,fun _=>⟨i,rfl⟩⟩
  · intro n
    exact ⟨fun h=>(printedPairAllOldSlot_ne_control S r i n h).elim,
      fun h=>(printedPairAllOldSlot_ne_control S r j n h).elim⟩
  · exact ⟨fun h=>(printedPairAfterZeroFork_ne_old S r i (printedPairActualMarkerSlot_broad S _ _ h)).elim,
      fun h=>(printedPairAfterZeroFork_ne_old S r j (printedPairActualMarkerSlot_broad S _ _ h)).elim⟩

private theorem pairSep_role_agree (r : Rank a) (i j : ℕ) :
    PrintedPairParentRoleAgreement S r (printedPairUpperSeparatorSlot S r i) (printedPairUpperSeparatorSlot S r j) := by
  constructor
  · exact ⟨fun ⟨n,h⟩=>(printedPairUpperSeparatorSlot_ne_old S r i n h).elim,
      fun ⟨n,h⟩=>(printedPairUpperSeparatorSlot_ne_old S r j n h).elim⟩
  · intro n
    exact ⟨fun h=>(printedPairUpperSeparatorSlot_ne_control S r i n h).elim,
      fun h=>(printedPairUpperSeparatorSlot_ne_control S r j n h).elim⟩
  · exact ⟨fun h=>(printedPairUpperSeparatorSlot_ne_fork S r i (printedPairActualMarkerSlot_broad S _ _ h)).elim,
      fun h=>(printedPairUpperSeparatorSlot_ne_fork S r j (printedPairActualMarkerSlot_broad S _ _ h)).elim⟩

private theorem pairLimitMarker_roles (r : Rank a) (hL : IsSuccLimit r.1)
    (p q : PrintedPairFiniteWord) :
    PrintedPairParentRoleAgreement S r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) := by
  constructor
  · exact ⟨fun ⟨i,h⟩=>(printedPairPopulationAtLimitMarker_ne_old S r hL _ i h).elim,
      fun ⟨i,h⟩=>(printedPairPopulationAtLimitMarker_ne_old S r hL _ i h).elim⟩
  · intro n
    exact ⟨fun h=>(printedPairPopulationAtLimitMarker_ne_control S r hL _ n h).elim,
      fun h=>(printedPairPopulationAtLimitMarker_ne_control S r hL _ n h).elim⟩
  · exact ⟨fun ⟨o,_⟩=>(printedPairNoOccurrence_of_limit S r hL ⟨o⟩).elim,
      fun ⟨o,_⟩=>(printedPairNoOccurrence_of_limit S r hL ⟨o⟩).elim⟩

private theorem pairLiteralLimitSlots (r : Rank a) (hL : IsSuccLimit r.1) (i : ℕ) :
    (∃ j,i=printedPairAllOldSlot S r j) ∨ (∃ j,i=printedPairAllControlSlot S r j) ∨
      ∃ p,i=printedPairLimitMarkerSlot p := by
  obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
  have hb : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  have ho := printedPairNoOccurrence_of_limit S r hL
  rcases hb with rfl|rfl|rfl
  · exact Or.inl ⟨j,by rw [printedPairAllOldSlot,dite_eq_right ho]⟩
  · refine Or.inr (Or.inr ⟨printedPairLimitMarkerWords j,?_⟩)
    change pairOrdinarySlot (1,j)=pairOrdinarySlot (1,printedPairLimitMarkerWords.symm (printedPairLimitMarkerWords j))
    rw [Equiv.symm_apply_apply]
  · exact Or.inr (Or.inl ⟨j,by rw [printedPairAllControlSlot,dite_eq_right ho]⟩)

private theorem filledLimitMarker_mate (x y z w : Diagram D) (r : Rank a) (hL : IsSuccLimit r.1)
    (hPre : Prefix D r.1 x y) (p : PrintedPairFiniteWord) :
    ∃ q,vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r
      (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) := by
  obtain ⟨q,_,h⟩ := printedPairFullyMarked_marker_has_mate S x y z w r hL hPre p
  exact ⟨q,(printedPairFilled_persistent_vertexEq S x y z w z w r _ _
    (Or.inr (Or.inl hL)) (Or.inr (Or.inl hL))).mpr h⟩

private theorem pairBase_other_compare (x y z w : Diagram D) (r : Rank a) (h0 : r.1=0)
    (i : ℕ) (ho : ¬∃ k,i=printedPairAllOldSlot S r k) (hc : ¬∃ k,i=printedPairAllControlSlot S r k) :
    vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i i := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let z' := printedPairFinishedAux S x z
  let w' := printedPairFinishedAux S y w
  have e : (printedDiagramSpec S).shape r=.base h0 := by
    change scheduleShape S r=.base h0
    rw [scheduleShape,dite_eq_left h0]
  have H (c : Shape r) (he : c=.base h0) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D X Y t.1) (printedPairPopulationOtherEntry c i f)
        (printedPairPopulationOtherEntry c i g) i i := by
    subst c
    rfl
  rw [vertexEq_unfold D X Y]
  change shapeEq ((printedDiagramSpec S).shape r) _
    (printedPairAllRankPopulation S x z' r i) (printedPairAllRankPopulation S y w' r i) i i
  rw [printedPairAllRankPopulation_other _ _ _ _ _ (fun ⟨k,h⟩=>ho ⟨k,h.symm⟩) (fun ⟨k,h⟩=>hc ⟨k,h.symm⟩),
    printedPairAllRankPopulation_other _ _ _ _ _ (fun ⟨k,h⟩=>ho ⟨k,h.symm⟩) (fun ⟨k,h⟩=>hc ⟨k,h.symm⟩)]
  exact H _ e _ _

/-- Pointwise one-way coverage with literal role recovery. The
strict original prefix is common, but the current original roster
can be properly included, and no raw roster is assumed injective. -/
theorem printedPairFilled_roster_forward_roles (hc : Countable (Rank a)) (x y z w : Diagram D)
    (r : Rank a) (hPre : Prefix D r.1 x y) (hR : ∀ i,∃ j,vertexEq D x y r i j) (i : ℕ) :
    ∃ j,vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j ∧
      PrintedPairParentRoleAgreement S r i j := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let z' := printedPairFinishedAux S x z
  let w' := printedPairFinishedAux S y w
  revert hPre hR i
  let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  induction r using wf.induction with
  | h r ind =>
    intro hPre hR i
    have A := printedPairAllRankPopulation_value_lanes S x y z' w' r
    by_cases hO : ∃ j,i=printedPairAllOldSlot S r j
    · obtain ⟨j,rfl⟩ := hO
      obtain ⟨k,hk⟩ := hR j
      exact ⟨_,(A.old _ _).mpr hk,pairOld_role_agree S r j k⟩
    by_cases hC : ∃ j,i=printedPairAllControlSlot S r j
    · obtain ⟨j,rfl⟩ := hC
      exact ⟨_,(A.control _ _).mpr rfl,PrintedPairParentRoleAgreement.refl S r _⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hL
    · exact ⟨i,pairBase_other_compare S x y z w r h0 i hO hC,PrintedPairParentRoleAgreement.refl S r i⟩
    · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
      have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
      let s : Rank a := ⟨q,hlt.trans r.2⟩
      obtain ⟨pa,hLt,e⟩ := shape_at_successor (show s.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
      by_cases hS : ∃ j,i=printedPairUpperSeparatorSlot S r j
      · obtain ⟨j,rfl⟩ := hS
        obtain ⟨k,hk⟩ := (hPre s hLt).1 j
        exact ⟨_,(printedPairFilled_separator_vertexEq S hc x y z w r s hq' j k).mpr hk,
          pairSep_role_agree S r j k⟩
      have hPa : (scheduleNode S r).parent=pa := by
        have hp := (printedDiagramAddressData S).nodeParent r
        change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at hp
        rw [e] at hp
        exact hp.symm
      have transport : ∃ j,parentEq (fun t=>vertexEq D X Y t.1) pa i j ∧
          printedPairFreeSlotDigit S r i=printedPairFreeSlotDigit S r j ∧
          PrintedPairParentRoleAgreement S r i j ∧ (printedPairFreeSlot S r i↔printedPairFreeSlot S r j) := by
        cases pa with
        | none => exact ⟨i,trivial,rfl,PrintedPairParentRoleAgreement.refl S r i,Iff.rfl⟩
        | some k =>
          obtain ⟨v,hv,hR⟩ := ind k.rank.1 k.rank.2
            (fun t ht=>hPre t (ht.trans k.rank.2)) (hPre k.rank.1 k.rank.2).1 (k.parent i)
          obtain ⟨j,hj,hd,hA,_,hF⟩ := printedPair_child_role_transfer S r k hPa i v hR
          refine ⟨j,?_,hd,hA,hF⟩
          change vertexEq D X Y k.rank.1 (k.parent i) (k.parent j)
          rw [hj]
          exact hv
      obtain ⟨j,he,hd,hA,hF⟩ := transport
      refine ⟨j,printedPairFilled_aux_vertexEq S x y z w r s hq' hLt pa e i j ?_ he,hA⟩
      by_cases hm : printedPairActualMarkerSlot S r i
      · exact Or.inl ⟨hm,hA.marker.mp hm⟩
      · exact Or.inr ⟨⟨hO,hC,hS,hm⟩,hF.mp ⟨hO,hC,hS,hm⟩,hd⟩
    · rcases pairLiteralLimitSlots S r hL i with h|h|⟨p,rfl⟩
      · exact (hO h).elim
      · exact (hC h).elim
      obtain ⟨q,hq⟩ := filledLimitMarker_mate S x y z w r hL hPre p
      exact ⟨_,hq,pairLimitMarker_roles S r hL p q⟩

private theorem filledOld_image_base (x y z w : Diagram D) (r : Rank a) (h0 : r.1=0) (i j : ℕ)
    (h : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r
      (printedPairAllOldSlot S r i) j) : ∃ k,j=printedPairAllOldSlot S r k := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let z' := printedPairFinishedAux S x z
  let w' := printedPairFinishedAux S y w
  have A := printedPairAllRankPopulation_value_lanes S x y z' w' r
  by_cases hO : ∃ j',j=printedPairAllOldSlot S r j'
  · exact hO
  by_cases hC : ∃ j',j=printedPairAllControlSlot S r j'
  · obtain ⟨j',rfl⟩ := hC
    exact (A.oldControl i j' h).elim
  have e : (printedDiagramSpec S).shape r=.base h0 := by
    change scheduleShape S r=.base h0
    rw [scheduleShape,dite_eq_left h0]
  have H (c : Shape r) (he : c=.base h0) (f g : c.Entry) :
      ¬shapeEq c (fun t=>vertexEq D X Y t.1) (printedPairPopulationOldEntry S c f)
        (printedPairPopulationOtherEntry c j g) (printedPairAllOldSlot S r i) j := by
    subst c
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  have hh := (vertexEq_unfold D X Y r _ _).mp h
  change shapeEq ((printedDiagramSpec S).shape r) _
    (printedPairAllRankPopulation S x z' r (printedPairAllOldSlot S r i))
    (printedPairAllRankPopulation S y w' r j) _ _ at hh
  rw [printedPairAllRankPopulation_old,
    printedPairAllRankPopulation_other _ _ _ _ _ (fun ⟨k,h⟩=>hO ⟨k,h.symm⟩) (fun ⟨k,h⟩=>hC ⟨k,h.symm⟩)] at hh
  exact (H _ e _ _ hh).elim

theorem printedPairFilled_old_image (hc : Countable (Rank a)) (x y z w : Diagram D)
    (r : Rank a) (i j : ℕ)
    (h : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r
      (printedPairAllOldSlot S r i) j) :
    ∃ k,j=printedPairAllOldSlot S r k ∧ vertexEq D x y r i k := by
  let z' := printedPairFinishedAux S x z
  let w' := printedPairFinishedAux S y w
  have A := printedPairAllRankPopulation_value_lanes S x y z' w' r
  have hX : ∃ k,j=printedPairAllOldSlot S r k := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hL
    · exact filledOld_image_base S x y z w r h0 i j h
    · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
      have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
      let s : Rank a := ⟨q,hlt.trans r.2⟩
      obtain ⟨pa,hLt,e⟩ := shape_at_successor (show s.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
      exact (printedPairFilled_old_image_of_vertexEq S hc x y z w r s hq' hLt pa e _ _ h).mp ⟨i,rfl⟩
    · rcases pairLiteralLimitSlots S r hL j with ho|⟨j,rfl⟩|⟨q,rfl⟩
      · exact ho
      · exact (A.oldControl i j h).elim
      · have h' := (printedPairFilled_persistent_vertexEq S x y z w z w r _ _
          (Or.inr (Or.inl hL)) (Or.inr (Or.inl hL))).mp h
        exact (printedPairFullyMarked_old_marker_ne S x y z w r hL i q h').elim
  obtain ⟨k,rfl⟩ := hX
  exact ⟨k,rfl,(A.old i k).mp h⟩

theorem printedPairFilled_roster_coverage (hc : Countable (Rank a))
    (x y z w : Diagram D) (r : Rank a) (hPre : Prefix D r.1 x y) :
    (∀ i,∃ j,vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j) ↔
    (∀ i,∃ j,vertexEq D x y r i j) := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := h (printedPairAllOldSlot S r i)
    obtain ⟨k,_,hk⟩ := printedPairFilled_old_image S hc x y z w r i j hj
    exact ⟨k,hk⟩
  · intro h i
    obtain ⟨j,hj,_⟩ := printedPairFilled_roster_forward_roles S hc x y z w r hPre h i
    exact ⟨j,hj⟩

theorem printedPairFilled_prefix_iff (hc : Countable (Rank a)) (x y z w : Diagram D) (b : Ordinal.{u}) :
    Prefix D b (printedPairFilled S x z) (printedPairFilled S y w) ↔ Prefix D b x y := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  constructor
  · intro h r hr
    constructor
    · intro i
      obtain ⟨j,hj⟩ := (h r hr).1 (printedPairAllOldSlot S r i)
      obtain ⟨k,_,hk⟩ := printedPairFilled_old_image S hc x y z w r i j hj
      exact ⟨k,hk⟩
    · intro j
      obtain ⟨i,hi⟩ := (h r hr).2 (printedPairAllOldSlot S r j)
      have hi' := (alphabetNameEq_actual D Y X r _ _).mp
        (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D X Y r _ _).mpr hi))
      obtain ⟨k,_,hk⟩ := printedPairFilled_old_image S hc y x w z r j i hi'
      exact ⟨k,(alphabetNameEq_actual D x y r _ _).mp
        (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D y x r _ _).mpr hk))⟩
  · intro h r hr
    have h' : Prefix D b y x := (prefixEquivalence L hc D b).symm h
    constructor
    · exact (printedPairFilled_roster_coverage S hc x y z w r (fun t ht=>h t (ht.trans hr))).mpr (h r hr).1
    · intro j
      obtain ⟨i,hi⟩ := (printedPairFilled_roster_coverage S hc y x w z r
        (fun t ht=>h' t (ht.trans hr))).mpr (h' r hr).1 j
      exact ⟨i,(alphabetNameEq_actual D X Y r _ _).mp
        (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D Y X r _ _).mpr hi))⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_prefix_iff
