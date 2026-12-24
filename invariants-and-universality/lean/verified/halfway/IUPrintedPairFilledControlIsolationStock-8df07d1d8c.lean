import IUPrintedPairFilledPopulationStock
import IUPrintedPairLimitRosterCoverageStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

theorem printedPairAllSeparatorSignature_tag (r : Rank a) (i : ℕ) (c : Shape r)
    (p : c.Entry) (j : ℕ) (hj : j=0 ∨ j=1) :
    printedPairAllSeparatorSignature S r i c p (printedPairAllControlSlot S r j)=true := by
  cases c with
  | base =>
    change Function.extend (printedPairAllControlEmbedding S r)
      (fun i=>if i<2 then true else p (i-2)) (fun _=>false) (printedPairAllControlEmbedding S r j)=true
    rw [(printedPairAllControlEmbedding S r).injective.extend_apply]
    exact ite_eq_left (by omega)
  | successor p' h pa =>
    have hn : ¬∃ k,printedPairUpperSeparatorEmbedding S r k=printedPairAllControlSlot S r j := by
      rintro ⟨k,h⟩
      exact printedPairUpperSeparatorSlot_ne_control S r k j h
    change Function.extend (printedPairUpperSeparatorEmbedding S r) p
      (fun k=>decide (k=printedPairAllControlSlot S r 0 ∨ k=printedPairAllControlSlot S r 1 ∨
        printedPairAddressParentRecordBit S r pa i k)) (printedPairAllControlSlot S r j)=true
    rw [Function.extend_apply' _ _ _ hn,decide_eq_true_eq]
    exact hj.elim (fun h=>Or.inl (congrArg (printedPairAllControlSlot S r) h))
      (fun h=>Or.inr (Or.inl (congrArg (printedPairAllControlSlot S r) h)))
  | limit h l code =>
    exact (printedPairLimitTraceRow_control_read S r h p j).mpr hj

private theorem filledOldRead (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) (printedPairFilled S x z r (printedPairAllOldSlot S r i))=
      printedPairPopOldNeighbors S p.1 (Eq.mp (congrArg Shape.Entry e) (x r i)) := by
  unfold printedPairFilled
  rw [printedPairAllRankPopulation_old]
  have H (c : Shape r) (e' : c=.successor p hs pa) (v : c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOldEntry S c v)=
        printedPairPopOldNeighbors S p.1 (Eq.mp (congrArg Shape.Entry e') v) := by
    subst c
    rfl
  exact H _ e _

theorem printedPairFilled_nonControl_positive_tag (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ)
    (hi : ¬∃ j,i=printedPairAllControlSlot S r j) :
    ∃ n,n<2 ∧ (Eq.mp (congrArg Shape.Entry e) (printedPairFilled S x z r i))
      (printedPairAllControlSlot S p.1 n)=true := by
  by_cases hO : ∃ j,i=printedPairAllOldSlot S r j
  · obtain ⟨j,rfl⟩ := hO
    refine ⟨0,by decide,?_⟩
    rw [filledOldRead S x z r p hs pa e]
    exact (printedPairPopOldNeighbors_support S p.1 _ _).mpr (Or.inr rfl)
  by_cases hS : ∃ j,i=printedPairUpperSeparatorSlot S r j
  · obtain ⟨j,rfl⟩ := hS
    refine ⟨0,by decide,?_⟩
    rw [printedPairFilled_separator_read S x z r p hs pa e]
    exact printedPairAllSeparatorSignature_tag S p.1 j _ _ 0 (Or.inl rfl)
  by_cases hM : printedPairActualMarkerSlot S r i
  · refine ⟨1,by decide,?_⟩
    rw [printedPairFilled_marker_read S x z r p hs pa e i hM]
    simp [printedPairMarkerPayload]
  · refine ⟨1,by decide,?_⟩
    rw [printedPairFilled_free_read S x z r p hs pa e i ⟨hO,hi,hS,hM⟩]
    simp [printedPairFreePayload]

private theorem pairFilledLimit_control_unique (x z y w : Diagram D) (r : Rank a)
    (hL : IsSuccLimit r.1) (i j : ℕ)
    (E : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r j
      (printedPairAllControlSlot S r i)) : j=printedPairAllControlSlot S r i := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let z' := printedPairFinishedAux S x z
  let w' := printedPairFinishedAux S y w
  have A := printedPairAllRankPopulation_value_lanes S x y z' w' r
  by_cases hO : ∃ q,j=printedPairAllOldSlot S r q
  · obtain ⟨q,rfl⟩ := hO
    exact (A.oldControl q i E).elim
  by_cases hC : ∃ q,j=printedPairAllControlSlot S r q
  · obtain ⟨q,rfl⟩ := hC
    exact congrArg (printedPairAllControlSlot S r) ((A.control q i).mp E)
  obtain ⟨⟨b,m⟩,rfl⟩ := pairOrdinarySlot.surjective j
  have hb : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  have ho := printedPairNoOccurrence_of_limit S r hL
  rcases hb with rfl|rfl|rfl
  · exact (hO ⟨m,by rw [printedPairAllOldSlot,dite_eq_right ho]⟩).elim
  · let q := printedPairLimitMarkerWords m
    have hJ : pairOrdinarySlot (1,m)=printedPairLimitMarkerSlot q := by
      change pairOrdinarySlot (1,m)=pairOrdinarySlot (1,printedPairLimitMarkerWords.symm (printedPairLimitMarkerWords m))
      rw [Equiv.symm_apply_apply]
    rw [hJ] at E
    have e := scheduleShape_limit S r hL
    have test (c : Shape r) (he : c=.limit hL (scheduleLadder L r hL) (S.words r))
        (f g : c.Entry) (H : shapeEq c (fun t=>vertexEq D X Y t.1) f g (printedPairLimitMarkerSlot q)
          (printedPairAllControlSlot S r i)) :
        ∀ n,vertexEq D X Y (scheduleLadder L r hL n).1
          (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry he) f))
          (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry he) g)) := by
      subst c
      exact H
    have H := test _ e _ _ ((vertexEq_unfold D X Y r _ _).mp E) 0
    change vertexEq D X Y (scheduleLadder L r hL 0).1
      (prefixRead 0 (S.words r 0) (Eq.mp (congrArg Shape.Entry e)
        (printedPairAllRankPopulation S x z' r (printedPairLimitMarkerSlot q))))
      (prefixRead 0 (S.words r 0) (Eq.mp (congrArg Shape.Entry e)
        (printedPairAllRankPopulation S y w' r (printedPairAllControlSlot S r i)))) at H
    have qL := printedPairAllRankPopulation_marker_limit S x z' r hL q
    change Eq.mp (congrArg Shape.Entry e)
      (printedPairAllRankPopulation S x z' r (printedPairLimitMarkerSlot q))=
      printedPairAddressMarkerPath q at qL
    rw [qL,printedPairAllRankPopulation_control_limit S y w' r hL i,
      printedPairAddressMarkerStemRaw_read S r hL q 0 (Nat.succ_pos _),printedPairAllControlSlot_path S r hL] at H
    exact ((printedPairAllRankPopulation_value_lanes S x y z' w' (scheduleLadder L r hL 0).1).oldControl _ _ H).elim
  · exact (hC ⟨m,by rw [printedPairAllControlSlot,dite_eq_right ho]⟩).elim

/-- A control letter is isolated from the full roster, not only from
the old and control lanes. This includes all auxiliary successor
letters and all finite-prefix markers at real limit stages. -/
theorem printedPairFilled_control_unique (x z y w : Diagram D) (r : Rank a) (i j : ℕ) :
    vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r j
      (printedPairAllControlSlot S r i) ↔ j=printedPairAllControlSlot S r i := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let z' := printedPairFinishedAux S x z
  let w' := printedPairFinishedAux S y w
  constructor
  · revert i j
    let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
    induction r using wf.induction with
    | h r ind =>
      intro i j H
      have A := printedPairAllRankPopulation_value_lanes S x y z' w' r
      by_cases hC : ∃ k,j=printedPairAllControlSlot S r k
      · obtain ⟨k,rfl⟩ := hC
        exact congrArg (printedPairAllControlSlot S r) ((A.control k i).mp H)
      rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hL
      · by_cases hO : ∃ k,j=printedPairAllOldSlot S r k
        · obtain ⟨k,rfl⟩ := hO
          exact (A.oldControl k i H).elim
        have hO' : ¬∃ k,printedPairAllOldSlot S r k=j := fun ⟨k,h⟩=>hO ⟨k,h.symm⟩
        have hC' : ¬∃ k,printedPairAllControlSlot S r k=j := fun ⟨k,h⟩=>hC ⟨k,h.symm⟩
        have test (c : Shape r) (he : c=.base h0) (f g : c.Entry)
            (h : shapeEq c (fun t=>vertexEq D X Y t.1) f g j (printedPairAllControlSlot S r i)) :
          (Eq.mp (congrArg Shape.Entry he) f) 1=(Eq.mp (congrArg Shape.Entry he) g) 1 := by
          subst c
          exact congrFun h 1
        have e : (printedDiagramSpec S).shape r=.base h0 := by
          change scheduleShape S r=.base h0
          rw [scheduleShape,dite_eq_left h0]
        have t := test _ e _ _ ((vertexEq_unfold D X Y r _ _).mp H)
        change (Eq.mp (congrArg Shape.Entry e) (printedPairAllRankPopulation S x z' r j)) 1=
          (Eq.mp (congrArg Shape.Entry e) (printedPairAllRankPopulation S y w' r (printedPairAllControlSlot S r i))) 1 at t
        rw [printedPairAllRankPopulation_other _ _ _ _ _ hO' hC',printedPairAllRankPopulation_control] at t
        have aux (c : Shape r) (hc : c=.base h0) (v : c.Entry) :
            (Eq.mp (congrArg Shape.Entry hc) (printedPairPopulationOtherEntry c j v)) 1=true ∧
            (Eq.mp (congrArg Shape.Entry hc) (printedPairPopulationControlEntry S c i)) 1=false := by
          subst c
          exact ⟨rfl,rfl⟩
        rw [(aux _ e _).1,(aux _ e (z' r j)).2] at t
        contradiction
      · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
        have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
        let v : Rank a := ⟨q,hlt.trans r.2⟩
        obtain ⟨pa,hLt,e⟩ := shape_at_successor (show v.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
        let p : Before r := ⟨v,hLt⟩
        obtain ⟨d,hd,hd'⟩ := printedPairFilled_nonControl_positive_tag S x z r p hq' pa e j hC
        have test (c : Shape r) (he : c=.successor p hq' pa) (f g : c.Entry)
            (h : shapeEq c (fun t=>vertexEq D X Y t.1) f g j (printedPairAllControlSlot S r i)) :
          neighborEq (vertexEq D X Y v) (Eq.mp (congrArg Shape.Entry he) f)
            (Eq.mp (congrArg Shape.Entry he) g) := by
          subst c
          exact h.1
        have hN := test _ e _ _ ((vertexEq_unfold D X Y r _ _).mp H)
        change neighborEq (vertexEq D X Y v)
          (Eq.mp (congrArg Shape.Entry e) (X r j))
          (Eq.mp (congrArg Shape.Entry e) (printedPairAllRankPopulation S y w' r (printedPairAllControlSlot S r i))) at hN
        rw [printedPairAllRankPopulation_control_successor S y w' r p hq' pa e i] at hN
        obtain ⟨k,ht,hk⟩ := hN.1 (printedPairAllControlSlot S v d) hd'
        have htag : k=printedPairAllControlSlot S v (i+2) := of_decide_eq_true ht
        subst k
        have he := ind v hlt (i+2) (printedPairAllControlSlot S v d) hk
        have hn := printedPairAllControlSlot_injective S v he
        omega
      · exact pairFilledLimit_control_unique S x z y w r hL i j H
  · rintro rfl
    exact ((printedPairAllRankPopulation_value_lanes S x y z' w' r).control i i).mpr rfl

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_control_unique
