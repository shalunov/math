import IUPrintedPairFilledControlIsolationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

def printedPairSuccessorRead (x : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i : ℕ) : ℕ→Bool :=
  Eq.mp (congrArg Shape.Entry e) (x r i)

theorem printedPairFilled_oldRead (x z : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i : ℕ) :
    printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e (printedPairAllOldSlot S r i)=
      printedPairPopOldNeighbors S s (printedPairSuccessorRead S x r s hs hLt pa e i) := by
  unfold printedPairSuccessorRead printedPairFilled
  rw [printedPairAllRankPopulation_old]
  have H (c : Shape r) (e' : c=.successor ⟨s,hLt⟩ hs pa) (v : c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOldEntry S c v)=
        printedPairPopOldNeighbors S s (Eq.mp (congrArg Shape.Entry e') v) := by
    subst c
    rfl
  exact H _ e _

theorem printedPairFilled_separator_role (x z : Diagram D) (r s : Rank a)
    (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i : ℕ) :
    let f := printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e i
    (f (printedPairAllControlSlot S s 0)=true ∧ f (printedPairAllControlSlot S s 1)=true) ↔
      ∃ j,i=printedPairUpperSeparatorSlot S r j := by
  let X := printedPairFilled S x z
  let z' := printedPairFinishedAux S x z
  let p : Before r := ⟨s,hLt⟩
  dsimp only
  constructor
  · rintro ⟨h0,h1⟩
    by_contra hS
    by_cases hO : ∃ j,i=printedPairAllOldSlot S r j
    · obtain ⟨j,rfl⟩ := hO
      rw [printedPairFilled_oldRead] at h1
      rcases (printedPairPopOldNeighbors_support S s _ _).mp h1 with ⟨k,hk,_⟩|hk
      · exact printedPairAllOldSlot_ne_control S s k 1 hk.symm
      · exact (by decide : (1 : ℕ)≠0) (printedPairAllControlSlot_injective S s hk)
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
    change (Eq.mp (congrArg Shape.Entry e) (X r (printedPairUpperSeparatorSlot S r j)))
        (printedPairAllControlSlot S s 0)=true ∧
      (Eq.mp (congrArg Shape.Entry e) (X r (printedPairUpperSeparatorSlot S r j)))
        (printedPairAllControlSlot S s 1)=true
    rw [printedPairFilled_separator_read S x z r p hs pa e j]
    exact ⟨printedPairAllSeparatorSignature_tag S s j _ _ 0 (Or.inl rfl),
      printedPairAllSeparatorSignature_tag S s j _ _ 1 (Or.inr rfl)⟩

theorem printedPairFilled_vertexEq_reads_control (x y z w : Diagram D)
    (hc : Countable (Rank a)) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i j : ℕ)
    (h : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j) (n : ℕ) :
    (printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e i
        (printedPairAllControlSlot S s n)=true) ↔
    (printedPairSuccessorRead S (printedPairFilled S y w) r s hs hLt pa e j
        (printedPairAllControlSlot S s n)=true) := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let p := printedPairSuccessorRead S X r s hs hLt pa e i
  let q := printedPairSuccessorRead S Y r s hs hLt pa e j
  have H (c : Shape r) (he : c=.successor ⟨s,hLt⟩ hs pa) (f g : c.Entry)
      (h' : shapeEq c (fun t=>vertexEq D X Y t.1) f g i j) :
      neighborEq (vertexEq D X Y s) (Eq.mp (congrArg Shape.Entry he) f) (Eq.mp (congrArg Shape.Entry he) g) := by
    subst c
    exact h'.1
  have hN : neighborEq (vertexEq D X Y s) p q :=
    H _ e _ _ ((vertexEq_unfold D X Y r i j).mp h)
  have eqU (k : ℕ) : vertexEq D X Y s k (printedPairAllControlSlot S s n) ↔
      k=printedPairAllControlSlot S s n := printedPairFilled_control_unique S x z y w s n k
  constructor
  · intro hp
    obtain ⟨l,hl,hl'⟩ := hN.1 _ hp
    have hh := (printedPairPopControlNeighbors_support S s 0 l)
    have hc : l=printedPairAllControlSlot S s n := by
      have hE := printedPairFilled_control_unique S y w x z s n l
      exact hE.mp (by
        exact (alphabetNameEq_actual D Y X s l _).mp
          (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D X Y s _ l).mpr hl')))
    exact hc ▸ hl
  · intro hq
    obtain ⟨l,hl,hl'⟩ := hN.2 _ hq
    exact (eqU _).mp hl' ▸ hl

/-- The shared-column trace can read each fixed control even at a
split with incomparable predecessor rosters. -/
theorem printedPairFilled_trace_reads_control (x y z w : Diagram D)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i j : ℕ)
    (h : PrintedRawSuccessorTrace D r s hs hLt pa e (printedPairFilled S x z) (printedPairFilled S y w) i j)
    (n : ℕ) :
    (printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e i
        (printedPairAllControlSlot S s n)=true) ↔
    (printedPairSuccessorRead S (printedPairFilled S y w) r s hs hLt pa e j
        (printedPairAllControlSlot S s n)=true) := by
  let c := printedPairAllControlSlot S s n
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let a₀ := printedPairSuccessorRead S X r s hs hLt pa e i
  let b₀ := printedPairSuccessorRead S Y r s hs hLt pa e j
  have hc (x z : Diagram D) (f : ℕ→Bool) :
      (∃ k,f k=true ∧ vertexEq D (printedPairFilled S x z) (printedPairFilled S x z) s k c) ↔ f c=true :=
    ⟨fun ⟨k,hk,he⟩=>by
        have e' : k=c := (printedPairFilled_control_unique S x z x z s n k).mp he
        rwa [e'] at hk,
      fun h=>⟨c,h,(printedPairFilled_control_unique S x z x z s n c).mpr rfl⟩⟩
  exact (hc x z a₀).symm.trans ((h.2 c c
    ((printedPairFilled_control_unique S x z y w s n c).mpr rfl)).trans (hc y w b₀))

theorem printedPairFilled_separator_image_of_vertexEq (hc : Countable (Rank a))
    (x y z w : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i j : ℕ) (h : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j) :
    (∃ k,i=printedPairUpperSeparatorSlot S r k) ↔ (∃ k,j=printedPairUpperSeparatorSlot S r k) :=
  (printedPairFilled_separator_role S x z r s hs hLt pa e i).symm.trans
    ((and_congr (printedPairFilled_vertexEq_reads_control S x y z w hc r s hs hLt pa e i j h 0)
       (printedPairFilled_vertexEq_reads_control S x y z w hc r s hs hLt pa e i j h 1)).trans
      (printedPairFilled_separator_role S y w r s hs hLt pa e j))

theorem printedPairFilled_separator_image_of_trace
    (x y z w : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i j : ℕ)
    (h : PrintedRawSuccessorTrace D r s hs hLt pa e (printedPairFilled S x z) (printedPairFilled S y w) i j) :
    (∃ k,i=printedPairUpperSeparatorSlot S r k) ↔ (∃ k,j=printedPairUpperSeparatorSlot S r k) :=
  (printedPairFilled_separator_role S x z r s hs hLt pa e i).symm.trans
    ((and_congr (printedPairFilled_trace_reads_control S x y z w r s hs hLt pa e i j h 0)
       (printedPairFilled_trace_reads_control S x y z w r s hs hLt pa e i j h 1)).trans
      (printedPairFilled_separator_role S y w r s hs hLt pa e j))


end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_separator_image_of_trace
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_separator_image_of_vertexEq
