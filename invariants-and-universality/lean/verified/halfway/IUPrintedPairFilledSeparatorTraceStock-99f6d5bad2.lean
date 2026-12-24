import IUPrintedPairFilledOldTraceStock
import IUPrintedPairEarlierParentStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

/-- Every positively read column of a separator is common when the
strict original lower prefix is common. This need not be true of
either actual predecessor roster at the split itself. -/
theorem printedPairFilled_separator_signature_has_mate {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (s : Rank a)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) (i n : ℕ)
    (h : printedPairAllSeparatorSignature M.schedule s i ((printedDiagramSpec M.schedule).shape s)
      (x s i) n=true) :
    ∃ m,vertexEq (printedDiagramSpec M.schedule) (printedPairFilled M.schedule x z)
      (printedPairFilled M.schedule y w) s n m := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  have hControl (j : ℕ) : vertexEq D X Y s (printedPairAllControlSlot S s j) (printedPairAllControlSlot S s j) :=
    (printedPairFilled_control_unique S x z y w s j _).mpr rfl
  rcases Ordinal.zero_or_succ_or_isSuccLimit s.1 with h0|⟨q,hq⟩|hL
  · have e : D.shape s=.base h0 := by
      change scheduleShape S s=.base h0
      rw [scheduleShape,dite_eq_left h0]
    have K (c : Shape s) (e : c=.base h0) (v : c.Entry) :
        printedPairAllSeparatorSignature S s i c v n=
          printedPairBaseSeparatorSignature S s (Eq.mp (congrArg Shape.Entry e) v) n := by
      subst c
      rfl
    change printedPairAllSeparatorSignature S s i (D.shape s) (x s i) n=true at h
    rw [K _ e] at h
    by_cases hC : ∃ j,printedPairAllControlEmbedding S s j=n
    · obtain ⟨j,rfl⟩ := hC
      exact ⟨_,hControl j⟩
    · rw [printedPairBaseSeparatorSignature,Function.extend_apply' _ _ _ hC] at h
      contradiction
  · have hq' : q+1=s.1 := by simpa only [Order.succ_eq_add_one] using hq
    have hlt : q<s.1 := by rw [←hq']; exact lt_add_one _
    let t : Rank a := ⟨q,hlt.trans s.2⟩
    obtain ⟨pa,hLt,e⟩ := shape_at_successor (show t.1+1=s.1 from hq') (D.shape s)
    have hPa : (scheduleNode S s).parent=pa := by
      have h' := (printedDiagramAddressData S).nodeParent s
      change parentSpec (D.shape s)=(scheduleNode S s).parent at h'
      rw [e] at h'
      exact h'.symm
    have K (c : Shape s) (e : c=.successor ⟨t,hLt⟩ hq' pa) (v : c.Entry) :
        printedPairAllSeparatorSignature S s i c v n=
          printedPairSuccessorSeparatorSignature S s pa i (Eq.mp (congrArg Shape.Entry e) v) n := by
      subst c
      rfl
    change printedPairAllSeparatorSignature S s i (D.shape s) (x s i) n=true at h
    rw [K _ e] at h
    by_cases hS : ∃ j,printedPairUpperSeparatorEmbedding S s j=n
    · obtain ⟨j,rfl⟩ := hS
      obtain ⟨k,hk⟩ := (hPre t hLt).1 j
      exact ⟨_,(printedPairFilled_separator_vertexEq S hc x y z w s t hq' j k).mpr hk⟩
    · rw [printedPairSuccessorSeparatorSignature,Function.extend_apply' _ _ _ hS,decide_eq_true_eq] at h
      rcases h with rfl|rfl|h
      · exact ⟨_,hControl 0⟩
      · exact ⟨_,hControl 1⟩
      · cases pa with
        | none => exact (show False from h).elim
        | some k =>
          have hn : n=printedPairAddressParentRecordSlot S s i := h
          subst n
          have hk := printedPairAddressParentRecordSlot_actual_marker S s k hPa i
          have hEarlier (k' : ParentSpec s) (h' : (some k : Option (ParentSpec s))=some k') :
              k'.rank.1.1<t.1 := by
            cases Option.some.inj h'
            exact printedPair_successorParent_strict_before M s t hq' hLt k e
          exact printedPairFilled_aux_mate_from_earlier S hc x y z w s t hq' hLt (some k) e hEarlier
            (fun r hr=>hPre r (hr.trans hLt)) _ (Or.inl hk)
  · have e := scheduleShape_limit S s hL
    have K (c : Shape s) (e : c=.limit hL (scheduleLadder M.L s hL) (S.words s)) (v : c.Entry) :
        printedPairAllSeparatorSignature S s i c v n=
          printedPairLimitTraceRow S s (Eq.mp (congrArg Shape.Entry e) v) n := by
      subst c
      rfl
    change printedPairAllSeparatorSignature S s i (D.shape s) (x s i) n=true at h
    rw [K _ e] at h
    rcases (printedPairLimitTraceRow_support S s hL _ n).mp h with ⟨k,rfl,_⟩|⟨k,rfl⟩
    · exact ⟨_,hControl k⟩
    · obtain ⟨q,_,hq⟩ := printedPairFullyMarked_marker_has_mate S x y z w s hL hPre
        (printedPairMarkerOfPath (printedPairOriginalPath S x s hL i) k)
      exact ⟨_,(printedPairFilled_persistent_vertexEq S x y z w z w s _ _
        (Or.inr (Or.inl hL)) (Or.inr (Or.inl hL))).mpr hq⟩

/-- Native separator rows above a split trace exactly the old
predecessor value, not its raw index and not its intersection
with the unequal predecessor roster. -/
theorem printedPairFilled_separator_rawTrace {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (r s : Rank a)
    (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hLt⟩ hs pa)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) (i j : ℕ) :
    PrintedRawSuccessorTrace (printedDiagramSpec M.schedule) r s hs hLt pa e
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w)
        (printedPairUpperSeparatorSlot M.schedule r i) (printedPairUpperSeparatorSlot M.schedule r j) ↔
    vertexEq (printedDiagramSpec M.schedule) x y s i j := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let I := printedPairUpperSeparatorSlot S r i
  let J := printedPairUpperSeparatorSlot S r j
  let f := printedPairSuccessorRead S X r s hs hLt pa e I
  let g := printedPairSuccessorRead S Y r s hs hLt pa e J
  have hEq := printedPairFilled_separator_vertexEq S hc x y z w r s hs i j
  change PrintedRawSuccessorTrace D r s hs hLt pa e X Y I J ↔ _
  constructor
  · intro h
    have H₁ (n : ℕ) (hn : f n=true) : ∃ m,vertexEq D X Y s n m := by
      change (Eq.mp (congrArg Shape.Entry e) (X r I)) n=true at hn
      rw [printedPairFilled_separator_read S x z r ⟨s,hLt⟩ hs pa e i] at hn
      exact printedPairFilled_separator_signature_has_mate M hc x y z w s hPre i n hn
    have hPre' : Prefix D s.1 y x := (prefixEquivalence M.L hc D s.1).symm hPre
    have H₂ (m : ℕ) (hm : g m=true) : ∃ n,vertexEq D X Y s n m := by
      change (Eq.mp (congrArg Shape.Entry e) (Y r J)) m=true at hm
      rw [printedPairFilled_separator_read S y w r ⟨s,hLt⟩ hs pa e j] at hm
      obtain ⟨n,hn⟩ := printedPairFilled_separator_signature_has_mate M hc y x w z s hPre' j m hm
      exact ⟨n,printedPair_value_flip S hc Y X s m n hn⟩
    have hN := (printedPairSharedTrace_iff_neighborEq_on_mates S hc X Y s f g H₁ H₂).mp h.2
    have K (c : Shape r) (he : c=.successor ⟨s,hLt⟩ hs pa) (u v : c.Entry)
        (hu : neighborEq (vertexEq D X Y s) (Eq.mp (congrArg Shape.Entry he) u)
          (Eq.mp (congrArg Shape.Entry he) v)) :
        shapeEq c (fun t=>vertexEq D X Y t.1) u v I J := by
      subst c
      exact ⟨hu,h.1⟩
    exact hEq.mp ((vertexEq_unfold D X Y r I J).mpr (K _ e _ _ hN))
  · intro h
    exact printedPairRawTrace_of_vertexEq S hc X Y r s hs hLt pa e I J (hEq.mpr h)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_separator_rawTrace
