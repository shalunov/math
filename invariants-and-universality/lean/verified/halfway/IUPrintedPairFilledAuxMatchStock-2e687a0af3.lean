import IUPrintedPairFilledAllSeparatorEqStock
import IUPrintedPairChildRoleTransferStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- Off-role marker/filler vertices may use the exact same descriptor
over matched address parents. This is a native value equation, not
a reindexing or an assertion of equality of parent raw indices. -/
theorem printedPairFilled_aux_vertexEq (x y z w : Diagram D)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i j : ℕ)
    (h : (printedPairActualMarkerSlot S r i ∧ printedPairActualMarkerSlot S r j) ∨
      (printedPairFreeSlot S r i ∧ printedPairFreeSlot S r j ∧
        printedPairFreeSlotDigit S r i=printedPairFreeSlotDigit S r j))
    (hp : parentEq (fun t=>vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) t.1) pa i j) :
    vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let p : Before r := ⟨s,hLt⟩
  have A (c : Shape r) (he : c=.successor p hs pa) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D X Y t.1) f g i j ↔
        neighborEq (vertexEq D X Y s) (Eq.mp (congrArg Shape.Entry he) f)
          (Eq.mp (congrArg Shape.Entry he) g) := by
    subst c
    exact and_iff_left hp
  rw [vertexEq_unfold D X Y,A _ e]
  have H (f : ℕ→Bool) (hf : ∀ n,f n=true→∃ k,n=printedPairAllControlSlot S s k) :
      neighborEq (vertexEq D X Y s) f f := by
    constructor <;> intro n hn
    · obtain ⟨k,rfl⟩ := hf n hn
      exact ⟨_,hn,(printedPairFilled_control_unique S x z y w s k _).mpr rfl⟩
    · obtain ⟨k,rfl⟩ := hf n hn
      exact ⟨_,hn,(printedPairFilled_control_unique S x z y w s k _).mpr rfl⟩
  rcases h with ⟨hi,hj⟩|⟨hi,hj,hd⟩
  · rw [printedPairFilled_marker_read S x z r p hs pa e i hi,
      printedPairFilled_marker_read S y w r p hs pa e j hj]
    exact H _ (fun n hn=>⟨1,of_decide_eq_true hn⟩)
  · rw [printedPairFilled_free_read S x z r p hs pa e i hi,
      printedPairFilled_free_read S y w r p hs pa e j hj,hd]
    exact H _ (fun n hn=>(show n=printedPairAllControlSlot S s 1 ∨
        n=printedPairAllControlSlot S s (printedPairFreeSlotDigit S r j+2) from of_decide_eq_true hn).elim
      (fun h=>⟨1,h⟩) (fun h=>⟨_,h⟩))

theorem printedPairFilled_old_successor_reads (x z : Diagram D)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i : ℕ) :
    let p := printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e (printedPairAllOldSlot S r i)
    p (printedPairAllControlSlot S s 0)=true ∧ p (printedPairAllControlSlot S s 1)=false := by
  rw [printedPairFilled_oldRead S x z r s hs hLt pa e i]
  refine ⟨(printedPairPopOldNeighbors_support S s _ _).mpr (Or.inr rfl),?_⟩
  have h : ¬printedPairPopOldNeighbors S s (printedPairSuccessorRead S x r s hs hLt pa e i)
      (printedPairAllControlSlot S s 1)=true := by
    intro h
    rcases (printedPairPopOldNeighbors_support S s _ _).mp h with ⟨k,hk,_⟩|hk
    · exact printedPairAllOldSlot_ne_control S s k 1 hk.symm
    · exact (by decide : (1 : ℕ)≠0) (printedPairAllControlSlot_injective S s hk)
  exact Bool.eq_false_iff.mpr h

/-- Survivor of control 0 but not control 1: exactly an old row. -/
theorem printedPairFilled_old_successor_role (x z : Diagram D)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i : ℕ) :
    let p := printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e i
    (p (printedPairAllControlSlot S s 0)=true ∧ p (printedPairAllControlSlot S s 1)=false) ↔
      ∃ j,i=printedPairAllOldSlot S r j := by
  let X := printedPairFilled S x z
  let z' := printedPairFinishedAux S x z
  let p : Before r := ⟨s,hLt⟩
  dsimp only
  constructor
  · rintro ⟨h0,h1⟩
    by_contra hO
    by_cases hS : ∃ j,i=printedPairUpperSeparatorSlot S r j
    · have ht := ((printedPairFilled_separator_role S x z r s hs hLt pa e i).mpr hS).2
      rw [h1] at ht
      contradiction
    by_cases hC : ∃ j,i=printedPairAllControlSlot S r j
    · obtain ⟨j,rfl⟩ := hC
      change (Eq.mp (congrArg Shape.Entry e)
        (printedPairAllRankPopulation S x z' r (printedPairAllControlSlot S r j))) (printedPairAllControlSlot S s 0)=true at h0
      rw [printedPairAllRankPopulation_control_successor S x z' r p hs pa e j,decide_eq_true_eq] at h0
      have ht := printedPairAllControlSlot_injective S s h0
      omega
    by_cases hM : printedPairActualMarkerSlot S r i
    · change (Eq.mp (congrArg Shape.Entry e) (X r i)) (printedPairAllControlSlot S s 0)=true at h0
      rw [printedPairFilled_marker_read S x z r p hs pa e i hM,printedPairMarkerPayload,decide_eq_true_eq] at h0
      exact (by decide : (0 : ℕ)≠1) (printedPairAllControlSlot_injective S s h0)
    · change (Eq.mp (congrArg Shape.Entry e) (X r i)) (printedPairAllControlSlot S s 0)=true at h0
      rw [printedPairFilled_free_read S x z r p hs pa e i ⟨hO,hC,hS,hM⟩,
        printedPairFreePayload,decide_eq_true_eq] at h0
      rcases h0 with h|h
      · exact (by decide : (0 : ℕ)≠1) (printedPairAllControlSlot_injective S s h)
      · have ht := printedPairAllControlSlot_injective S s h
        omega
  · rintro ⟨j,rfl⟩
    exact printedPairFilled_old_successor_reads S x z r s hs hLt pa e j

theorem printedPairFilled_old_image_of_vertexEq (hc : Countable (Rank a))
    (x y z w : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i j : ℕ) (h : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j) :
    (∃ k,i=printedPairAllOldSlot S r k) ↔ (∃ k,j=printedPairAllOldSlot S r k) := by
  have h₀ := printedPairFilled_vertexEq_reads_control S x y z w hc r s hs hLt pa e i j h 0
  have h₁ := printedPairFilled_vertexEq_reads_control S x y z w hc r s hs hLt pa e i j h 1
  have H : (printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e i
      (printedPairAllControlSlot S s 1)=false) ↔
    (printedPairSuccessorRead S (printedPairFilled S y w) r s hs hLt pa e j
      (printedPairAllControlSlot S s 1)=false) :=
    Bool.eq_false_iff.trans ((not_congr h₁).trans Bool.eq_false_iff.symm)
  exact (printedPairFilled_old_successor_role S x z r s hs hLt pa e i).symm.trans
    ((and_congr h₀ H).trans (printedPairFilled_old_successor_role S y w r s hs hLt pa e j))

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_aux_vertexEq
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_old_image_of_vertexEq
