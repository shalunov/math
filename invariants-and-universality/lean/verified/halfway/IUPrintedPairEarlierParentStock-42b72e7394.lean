import IUPrintedPairFilledExactPrefixStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- An addressed successor's true parent lies strictly below even
its predecessor roster, by the printed two-rank spacing of all
address levels. -/
theorem printedPair_successorParent_strict_before (M : InstantiatedPrintedIntervalTheorem a)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (k : ParentSpec r)
    (e : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hLt⟩ hs (some k)) :
    k.rank.1.1<s.1 := by
  let S := M.schedule
  have hk : (scheduleNode S r).parent=some k := by
    have h' := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
    rw [e] at h'
    exact h'.symm
  by_cases hR : Nonempty (Occurrence M.L r)
  · obtain ⟨⟨t,ht,n,hn⟩⟩ := hR
    have er : (scheduleLadder M.L t ht n).1=r := Subtype.ext hn
    subst r
    cases n with
    | zero =>
      rw [scheduleNode_limitZero] at hk
      contradiction
    | succ n =>
      have hr := (printedPairAddressChild_parent S t ht n k hk 0 0).1
      have sp : (scheduleLadder M.L t ht n).1.1+2 < (scheduleLadder M.L t ht (n+1)).1.1 := by
        apply M.spacing t t ht ht n (n+1)
        have hh := k.rank.2
        rw [hr] at hh
        exact hh
      rw [←hs,←Order.succ_eq_add_one] at sp
      have H := Order.lt_succ_iff.mp sp
      rw [hr]
      exact ((lt_add_one _).trans_le (by
        rw [show (2 : Ordinal.{u})=1+1 by norm_num,←add_assoc]
        exact (lt_add_one _).le)).trans_le H
  · simp only [scheduleNode,dite_eq_right hR,NodeChart.parent] at hk
    contradiction

theorem printedPairFilled_aux_mate_from_earlier (hc : Countable (Rank a)) (x y z w : Diagram D)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (hEarlier : ∀ k,pa=some k→k.rank.1.1<s.1)
    (hPre : Prefix D s.1 x y) (i : ℕ)
    (h : printedPairActualMarkerSlot S r i ∨ printedPairFreeSlot S r i) :
    ∃ j,vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  have hPa : (scheduleNode S r).parent=pa := by
    have h' := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
    rw [e] at h'
    exact h'.symm
  cases pa with
  | none =>
    exact ⟨i,printedPairFilled_aux_vertexEq S x y z w r s hs hLt none e i i
      (h.elim (fun hm=>Or.inl ⟨hm,hm⟩) (fun hf=>Or.inr ⟨hf,hf,rfl⟩)) trivial⟩
  | some k =>
    have hK := hEarlier k rfl
    obtain ⟨p,hp,hR⟩ := printedPairFilled_roster_forward_roles S hc x y z w k.rank.1
      (fun t ht=>hPre t (ht.trans hK)) (hPre k.rank.1 hK).1 (k.parent i)
    obtain ⟨j,hj,hd,hA,_,hF⟩ := printedPair_child_role_transfer S r k hPa i p hR
    have hp' : parentEq (fun t=>vertexEq D X Y t.1) (some k) i j := by
      change vertexEq D X Y k.rank.1 (k.parent i) (k.parent j)
      rw [hj]
      exact hp
    exact ⟨j,printedPairFilled_aux_vertexEq S x y z w r s hs _ (some k) e i j
      (h.elim (fun hm=>Or.inl ⟨hm,hA.marker.mp hm⟩) (fun hf=>Or.inr ⟨hf,hF.mp hf,hd⟩)) hp'⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPair_successorParent_strict_before
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_aux_mate_from_earlier
