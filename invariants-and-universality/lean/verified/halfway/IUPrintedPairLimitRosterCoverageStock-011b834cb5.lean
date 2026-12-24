import IUPrintedPairAddressMarkerUnconditionalStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

theorem printedPairFullyMarked_old_marker_ne (x y z w : Diagram D)
    (r : Rank a) (hr : IsSuccLimit r.1) (i : ℕ) (p : PrintedPairFiniteWord) :
    ¬vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r
      (printedPairAllOldSlot S r i) (printedPairLimitMarkerSlot p) := by
  let X := printedPairFullyMarked S x z
  let Y := printedPairFullyMarked S y w
  let n := p.1+1
  let t := (scheduleLadder L r hr n).1
  intro h
  have E := (vertexEq_unfold D X Y r _ _).mp h
  have e := scheduleShape_limit S r hr
  have cast (c : Shape r) (hc : c=.limit hr (scheduleLadder L r hr) (S.words r))
      (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D X Y t.1) f g (printedPairAllOldSlot S r i)
        (printedPairLimitMarkerSlot p) →
      ∀ n,vertexEq D X Y (scheduleLadder L r hr n).1
        (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) f))
        (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) g)) := by
    subst c
    exact id
  have hh := cast _ e _ _ E n
  have hP := printedPairAllRankPopulation_old_limit S x (printedPairAddressForkAuxiliary S z) r hr i
  have hQ := printedPairAllRankPopulation_marker_limit S y (printedPairAddressForkAuxiliary S w) r hr p
  change Eq.mp (congrArg Shape.Entry e) (X r (printedPairAllOldSlot S r i))=_ at hP
  change Eq.mp (congrArg Shape.Entry e) (Y r (printedPairLimitMarkerSlot p))=_ at hQ
  rw [hP,hQ,printedPairAllOldSlot_path S r hr] at hh
  exact printedPairForkGap_leftOld_rightFork S X Y t _ _
    (printedPairAfterZeroFork_on_marker_rung S r hr n p le_rfl)
    (fun a k l=>(printedPairAllRankPopulation_value_lanes S x y
      (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) a).control k l)
    ⟨x,printedPairAddressForkAuxiliary S z,rfl⟩ ⟨y,w,rfl⟩ hh

private theorem printedPairLimitSlots_exhaustive (r : Rank a) (hr : IsSuccLimit r.1) (i : ℕ) :
    (∃ j,i=printedPairAllOldSlot S r j) ∨
    (∃ j,i=printedPairAllControlSlot S r j) ∨
    ∃ q,i=printedPairLimitMarkerSlot q := by
  obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
  have H : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  have hoc : ¬Nonempty (Occurrence L r) := printedPairNoOccurrence_of_limit S r hr
  rcases H with rfl|rfl|rfl
  · exact Or.inl ⟨j,by rw [printedPairAllOldSlot,dite_eq_right hoc]⟩
  · refine Or.inr (Or.inr ⟨printedPairLimitMarkerWords j,?_⟩)
    change pairOrdinarySlot (1,j)=pairOrdinarySlot (1,printedPairLimitMarkerWords.symm (printedPairLimitMarkerWords j))
    rw [Equiv.symm_apply_apply]
  · exact Or.inr (Or.inl ⟨j,by rw [printedPairAllControlSlot,dite_eq_right hoc]⟩)

/-- The fully populated nonzero limit roster reflects and preserves
one-way containment on the original limit values once the original
strict prefix is common. Extra controls and finite-prefix markers
are matched, and none can masquerade as an old limit value. -/
theorem printedPairFullyMarked_limit_roster_coverage
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (hPre : Prefix D r.1 x y) :
    (∀ i,∃ j,vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r i j) ↔
      (∀ i,∃ j,vertexEq D x y r i j) := by
  have A := printedPairAllRankPopulation_value_lanes S x y
    (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) r
  constructor
  · intro h i
    obtain ⟨u,hu⟩ := h (printedPairAllOldSlot S r i)
    rcases printedPairLimitSlots_exhaustive S r hr u with ⟨j,rfl⟩|⟨j,rfl⟩|⟨q,rfl⟩
    · exact ⟨j,(A.old _ _).mp hu⟩
    · exact (A.oldControl _ _ hu).elim
    · exact (printedPairFullyMarked_old_marker_ne S x y z w r hr i q hu).elim
  · intro h u
    rcases printedPairLimitSlots_exhaustive S r hr u with ⟨i,rfl⟩|⟨i,rfl⟩|⟨p,rfl⟩
    · obtain ⟨j,hj⟩ := h i
      exact ⟨printedPairAllOldSlot S r j,(A.old _ _).mpr hj⟩
    · exact ⟨printedPairAllControlSlot S r i,(A.control _ _).mpr rfl⟩
    · obtain ⟨q,_,hq⟩ := printedPairFullyMarked_marker_has_mate S x y z w r hr hPre p
      exact ⟨printedPairLimitMarkerSlot q,hq⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFullyMarked_limit_roster_coverage
