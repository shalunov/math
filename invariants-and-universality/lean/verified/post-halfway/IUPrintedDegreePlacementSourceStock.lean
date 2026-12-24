import IUPrintedDegreePlacementRecordsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreePlacement
open Ordinal Set Function MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

variable {b : Ordinal.{u}} {r : Rank b}

def shapeRecords (s : Shape r) (i : ℕ) (x : s.Entry) (P : PlacementRecord r) : Bool :=
  match s with
  | .base _ => decide (P.2=[] ∧ x P.1=true)
  | .successor p _ pa => decide (successorRecord p pa x i P)
  | .limit _ _ _ => false

theorem shapeRecords_measurable (s : Shape r) (i : ℕ) (P : PlacementRecord r) :
    Measurable (fun x : s.Entry=>shapeRecords s i x P) := by
  cases s with
  | base h =>
    by_cases hp : P.2=[]
    · simpa [shapeRecords,hp] using (measurable_pi_apply P.1 :
        Measurable (fun x : ℕ→Bool=>x P.1))
    · simp [shapeRecords,hp,measurable_const]
  | successor p h pa =>
    change Measurable (fun x : ℕ→Bool=>decide (successorRecord p pa x i P))
    have e : (fun x : ℕ→Bool=>decide (successorRecord p pa x i P)) =
        {x | successorRecord p pa x i P}.piecewise (fun _=>true) (fun _=>false) := by
      funext x
      by_cases h : successorRecord p pa x i P <;> simp [Set.piecewise,h]
    rw [e]
    exact Measurable.piecewise (successorRecord_measurable p pa i P) measurable_const measurable_const
  | limit hl ladder code => exact measurable_const

variable [Countable (Rank b)]

def shapePath (s : Shape r) (x : s.Entry) : ℕ×(ℕ→ℕ) :=
  match s with
  | .base _ => (0,fun _=>0)
  | .successor _ _ _ => (0,fun _=>0)
  | .limit _ L code => (0,fun n=>pathRefEncode r (L n,prefixRead n (code n) x))

theorem shapePath_measurable (s : Shape r) : Measurable (shapePath s) := by
  cases s with
  | base h => exact measurable_const
  | successor q h p => exact measurable_const
  | limit hl L code =>
    apply measurable_const.prodMk
    apply measurable_pi_iff.mpr
    intro n
    exact (measurable_of_countable (fun i=>pathRefEncode r (L n,i))).comp (prefixRead_measurable n (code n))

def isPath (s : Shape r) : Prop :=
  match s with
  | .limit _ _ _ => True
  | _ => False

def pathRanks (D : DiagramSpec b) : Set (Rank b) := {q | isPath (D.shape q)}

/-- Direct transport of the raw presentation: no new source alphabet,
Borel selector, or representative of a class is introduced. -/
def fromDiagram (D : DiagramSpec b) (x : Diagram D) : RawAugmentedPlacement b :=
  (fun q i P=>shapeRecords (D.shape q) i (x q i) P,fun q i=>shapePath (D.shape q) (x q i))

theorem fromDiagram_measurable (D : DiagramSpec b) : Measurable (fromDiagram D) := by
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro q
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro P
    exact (shapeRecords_measurable (D.shape q) i P).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply q))
  · apply measurable_pi_iff.mpr
    intro q
    apply measurable_pi_iff.mpr
    intro i
    exact (shapePath_measurable (D.shape q)).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply q))

theorem fromDiagram_records (D : DiagramSpec b) (x : Diagram D) (s : Shape r)
    (hs : D.shape r=s) (i : ℕ) :
    (fromDiagram D x).1 r i = shapeRecords s i (Eq.mp (congrArg Shape.Entry hs) (x r i)) := by
  subst s
  rfl

theorem fromDiagram_path (D : DiagramSpec b) (x : Diagram D) (s : Shape r)
    (hs : D.shape r=s) (i : ℕ) :
    (fromDiagram D x).2 r i = shapePath s (Eq.mp (congrArg Shape.Entry hs) (x r i)) := by
  subst s
  rfl

theorem fromDiagram_letterEq (D : DiagramSpec b) (x y : Diagram D) (r : Rank b) (i j : ℕ) :
    placementLetterEq (interpretedPlacement (pathRanks D) (fromDiagram D x))
      (interpretedPlacement (pathRanks D) (fromDiagram D y)) r i j ↔ vertexEq D x y r i j := by
  let X := fromDiagram D x
  let Y := fromDiagram D y
  let U := interpretedPlacement (pathRanks D) X
  let V := interpretedPlacement (pathRanks D) Y
  change placementLetterEq U V r i j ↔ vertexEq D x y r i j
  revert i j
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j
    rw [vertexEq_unfold]
    have F (s : Shape r) (e : D.shape r=s) :
        placementLetterEq U V r i j ↔ shapeEq s (fun p=>vertexEq D x y p.1)
          (Eq.mp (congrArg Shape.Entry e) (x r i)) (Eq.mp (congrArg Shape.Entry e) (y r j)) i j := by
      cases s with
      | base h =>
        have empty : IsEmpty (Before r) := ⟨fun p=>not_lt_zero (p.2.trans_eq h)⟩
        have hp : r∉pathRanks D := by simp [pathRanks,e,isPath]
        rw [placementLetter_first_iff_bits empty]
        change (fun n=>U r i (n,[]))=(fun n=>V r j (n,[])) ↔
          Eq.mp (congrArg Shape.Entry e) (x r i)=Eq.mp (congrArg Shape.Entry e) (y r j)
        have hX (n : ℕ) : U r i (n,[])=Eq.mp (congrArg Shape.Entry e) (x r i) n := by
          simp [U,interpretedPlacement,hp,X,fromDiagram_records D x _ e,shapeRecords]
        have hY (n : ℕ) : V r j (n,[])=Eq.mp (congrArg Shape.Entry e) (y r j) n := by
          simp [V,interpretedPlacement,hp,Y,fromDiagram_records D y _ e,shapeRecords]
        simp_rw [hX,hY]
      | successor p h pa =>
        have hp : r∉pathRanks D := by simp [pathRanks,e,isPath]
        have hX : U r i = shapeRecords (.successor p h pa) i (Eq.mp (congrArg Shape.Entry e) (x r i)) := by
          funext P
          simp [U,interpretedPlacement,hp,X,fromDiagram_records D x _ e]
        have hY : V r j = shapeRecords (.successor p h pa) j (Eq.mp (congrArg Shape.Entry e) (y r j)) := by
          funext P
          simp [V,interpretedPlacement,hp,Y,fromDiagram_records D y _ e]
        rw [placementLetterEq_unfold,hX,hY]
        refine (successorRecords_compare _ p pa _ _ i j).trans ?_
        have hh : (fun q : Before r=>placementLetterEq U V q.1)=(fun q=>vertexEq D x y q.1) :=
          funext (fun q=>funext (fun l=>funext (fun k=>propext (ih q.1 q.2 l k))))
        rw [hh,congrFun hh p]
        rfl
      | limit hl L code =>
        have hp : r∈pathRanks D := by simp [pathRanks,e,isPath]
        have hX := fromDiagram_path D x _ e i
        have hY := fromDiagram_path D y _ e j
        rw [show placementLetterEq U V r i j ↔ _ from interpretedPlacement_word_compare
          (pathRanks D) X Y hp i j]
        change ((X.2 r i).1=(Y.2 r j).1 ∧
          ∀ n,PlacementTermMatch U V (pathRefDecode r ((X.2 r i).2 n))
            (pathRefDecode r ((Y.2 r j).2 n))) ↔ _
        change X.2 r i = _ at hX
        change Y.2 r j = _ at hY
        rw [hX,hY]
        simp only [shapePath,pathRefDecode_encode,PlacementTermMatch,PlacementReference.Match,
          true_and,shapeEq]
        exact forall_congr' (fun n=>ih (L n).1 (L n).2 _ _)
    exact F (D.shape r) rfl

theorem fromDiagram_roster (D : DiagramSpec b) (x y : Diagram D) (r : Rank b) :
    PlacementRosterLe (interpretedPlacement (pathRanks D) (fromDiagram D x))
      (interpretedPlacement (pathRanks D) (fromDiagram D y)) r ↔ RawRosterLe D x y r := by
  simp only [PlacementRosterLe,RawRosterLe,fromDiagram_letterEq]

end
end DegreePlacement
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreePlacement.fromDiagram_letterEq
