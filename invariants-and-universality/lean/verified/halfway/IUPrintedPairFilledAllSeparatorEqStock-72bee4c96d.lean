import IUPrintedPairFilledSeparatorSuccessorStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

private theorem pairBaseSep_support (r : Rank a) (p : ℕ→Bool) (j : ℕ)
    (h : printedPairBaseSeparatorSignature S r p j=true) : ∃ n,j=printedPairAllControlSlot S r n := by
  by_cases he : ∃ n,printedPairAllControlEmbedding S r n=j
  · obtain ⟨n,hn⟩ := he
    exact ⟨n,hn.symm⟩
  · rw [printedPairBaseSeparatorSignature,Function.extend_apply' _ _ _ he] at h
    contradiction

theorem printedPairFilled_sepSignature_base_neighborEq
    (x y z w : Diagram D) (r : Rank a) (p q : ℕ→Bool) :
    neighborEq (vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r)
      (printedPairBaseSeparatorSignature S r p) (printedPairBaseSeparatorSignature S r q) ↔ p=q := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let C := printedPairAllControlSlot S r
  let F := printedPairBaseSeparatorSignature S r p
  let G := printedPairBaseSeparatorSignature S r q
  change neighborEq (vertexEq D X Y r) F G ↔ p=q
  have read (n : ℕ) : F (C (n+2))=p n ∧ G (C (n+2))=q n :=
    ⟨printedPairBaseSeparatorSignature_read S r p n,printedPairBaseSeparatorSignature_read S r q n⟩
  have ctrl (i j : ℕ) : vertexEq D X Y r (C i) (C j) ↔ i=j :=
    ⟨fun h=>printedPairAllControlSlot_injective S r
        ((printedPairFilled_control_unique S x z y w r j (C i)).mp h),
      fun h=> (printedPairFilled_control_unique S x z y w r j (C i)).mpr (congrArg C h)⟩
  constructor
  · intro h
    funext n
    obtain ⟨hF,hG⟩ := read n
    have h₁ : p n=true → q n=true := by
      intro ht
      obtain ⟨j,hj,hj'⟩ := h.1 (C (n+2)) (hF.trans ht)
      obtain ⟨k,rfl⟩ := pairBaseSep_support S r q j hj
      have he := (ctrl (n+2) k).mp hj'
      have hf : G (C (n+2))=true := by simpa only [←he] using hj
      exact hG.symm.trans hf
    have h₂ : q n=true → p n=true := by
      intro ht
      obtain ⟨j,hj,hj'⟩ := h.2 (C (n+2)) (hG.trans ht)
      obtain ⟨k,rfl⟩ := pairBaseSep_support S r p j hj
      have he := (ctrl k (n+2)).mp hj'
      have hf : F (C (n+2))=true := by simpa only [he] using hj
      exact hF.symm.trans hf
    cases ep : p n <;> cases eq : q n <;> simp_all
  · intro e
    subst q
    constructor
    · intro i hi
      obtain ⟨k,rfl⟩ := pairBaseSep_support S r p i hi
      exact ⟨_,hi,(ctrl k k).mpr rfl⟩
    · intro j hj
      obtain ⟨k,rfl⟩ := pairBaseSep_support S r p j hj
      exact ⟨_,hj,(ctrl k k).mpr rfl⟩

/-- Every genuine successor's actual separator represents precisely
the old value at its immediate predecessor. This is full semantic
comparison, with arbitrary duplicate inputs and arbitrary
off-role auxiliaries. The addressed case includes both the literal
directory placement and the content's encoded old parent. -/
theorem printedPairFilled_separator_vertexEq (hc : Countable (Rank a))
    (x y z w : Diagram D) (r : Rank a) :
    ∀ (s : Rank a),s.1+1=r.1 → ∀ i j,
      vertexEq D (printedPairFilled S x z) (printedPairFilled S y w)
        r (printedPairUpperSeparatorSlot S r i) (printedPairUpperSeparatorSlot S r j) ↔
        vertexEq D x y s i j := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  induction r using wf.induction with
  | h r ind =>
    intro s hs i j
    obtain ⟨pa,hLt,e⟩ := shape_at_successor hs ((printedDiagramSpec S).shape r)
    let p : Before r := ⟨s,hLt⟩
    have hPa : (scheduleNode S r).parent=pa := by
      have h' := (printedDiagramAddressData S).nodeParent r
      change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
      rw [e] at h'
      exact h'.symm
    have hp : parentEq (fun t=>vertexEq D X Y t.1) pa
        (printedPairUpperSeparatorSlot S r i) (printedPairUpperSeparatorSlot S r j) := by
      cases pa with
      | none => trivial
      | some k =>
        change vertexEq D X Y k.rank.1 (k.parent (printedPairUpperSeparatorSlot S r i))
          (k.parent (printedPairUpperSeparatorSlot S r j))
        rw [printedPairUpperSeparatorSlot_parent S r k hPa,printedPairUpperSeparatorSlot_parent S r k hPa]
        exact (printedPairFilled_control_unique S x z y w k.rank.1 0 _).mpr rfl
    have hShape (c : Shape r) (he : c=.successor p hs pa) (f g : c.Entry) :
        shapeEq c (fun t=>vertexEq D X Y t.1) f g (printedPairUpperSeparatorSlot S r i)
          (printedPairUpperSeparatorSlot S r j) ↔
        neighborEq (vertexEq D X Y s) (Eq.mp (congrArg Shape.Entry he) f)
          (Eq.mp (congrArg Shape.Entry he) g) := by
      subst c
      exact and_iff_left hp
    rw [vertexEq_unfold D X Y,hShape _ e,
      printedPairFilled_separator_read S x z r p hs pa e i,
      printedPairFilled_separator_read S y w r p hs pa e j]
    rcases Ordinal.zero_or_succ_or_isSuccLimit s.1 with h0|⟨q,hq⟩|hL
    · have e : (printedDiagramSpec S).shape s=.base h0 := by
        change scheduleShape S s=.base h0
        rw [scheduleShape,dite_eq_left h0]
      have H (c : Shape s) (he : c=.base h0) (f g : c.Entry) :
          (neighborEq (vertexEq D X Y s) (printedPairAllSeparatorSignature S s i c f)
            (printedPairAllSeparatorSignature S s j c g)) ↔
            shapeEq c (fun t=>vertexEq D x y t.1) f g i j := by
        subst c
        exact printedPairFilled_sepSignature_base_neighborEq S x y z w s _ _
      rw [vertexEq_unfold D x y,←H _ e _ _]
    · have hq' : q+1=s.1 := by simpa only [Order.succ_eq_add_one] using hq
      have hlt : q<s.1 := by rw [←hq']; exact lt_add_one _
      let t : Rank a := ⟨q,hlt.trans s.2⟩
      obtain ⟨pa',hLt',e'⟩ := shape_at_successor (show t.1+1=s.1 from hq') ((printedDiagramSpec S).shape s)
      have H (i : ℕ) :
          printedPairAllSeparatorSignature S s i ((printedDiagramSpec S).shape s) (x s i)=
            printedPairSuccessorSeparatorSignature S s pa' i (printedPairSuccessorRead S x s t hq' hLt' pa' e' i) := by
        have K (c : Shape s) (he : c=.successor ⟨t,hLt'⟩ hq' pa') (v : c.Entry) :
            printedPairAllSeparatorSignature S s i c v=
              printedPairSuccessorSeparatorSignature S s pa' i (Eq.mp (congrArg Shape.Entry he) v) := by
          subst c
          rfl
        exact K _ e' _
      have G (i : ℕ) :
          printedPairAllSeparatorSignature S s i ((printedDiagramSpec S).shape s) (y s i)=
            printedPairSuccessorSeparatorSignature S s pa' i (printedPairSuccessorRead S y s t hq' hLt' pa' e' i) := by
        have K (c : Shape s) (he : c=.successor ⟨t,hLt'⟩ hq' pa') (v : c.Entry) :
            printedPairAllSeparatorSignature S s i c v=
              printedPairSuccessorSeparatorSignature S s pa' i (Eq.mp (congrArg Shape.Entry he) v) := by
          subst c
          rfl
        exact K _ e' _
      rw [H i,G j]
      exact printedPairFilled_sepSignature_successor_neighborEq S hc x y z w s t hq' hLt' pa' e' i j
        (ind s hLt t hq')
    · have e := scheduleShape_limit S s hL
      have K (c : Shape s) (he : c=.limit hL (scheduleLadder L s hL) (S.words s)) (v : c.Entry) (i : ℕ) :
          printedPairAllSeparatorSignature S s i c v=
            printedPairLimitTraceRow S s (Eq.mp (congrArg Shape.Entry he) v) := by
        subst c
        rfl
      rw [K _ e,K _ e]
      exact (printedPairFilled_limit_trace_neighborEq S hc x y z w s hL _ _).trans
        (printedPairOriginalPath_vertexEq S x y s hL i j).symm

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_separator_vertexEq
