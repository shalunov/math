import IU1077RouteRemainder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The Boolean is true when traversing a piece in pageEnds order. -/
abbrev Pass := D.PagePiece × Bool

def passEnds (p : D.Pass) : D.PageVertex × D.PageVertex :=
  if p.2 then D.pageEnds p.1 else (D.pageEnds p.1).swap

theorem pass_incident (p : D.Pass) (v : D.PageVertex) :
    D.pageIncident p.1 v ↔ v = (D.passEnds p).1 ∨ v = (D.passEnds p).2 := by
  rcases p with ⟨e,_|_⟩
  · exact or_comm
  exact Iff.rfl

def arcName : (c : Hue) → D.PageArc c → D.PagePiece
  | .raw,e => .inl e
  | .bank,e => .inr (.inl e)

theorem arcName_ends (c : Hue) (e : D.PageArc c) :
    D.pageEnds (D.arcName c e) = (.inl e.val.1,.inl e.val.2) := by cases c <;> rfl

variable {c : Hue} {i j : D.Occ}

theorem stroke_distinct (h : D.Stroke c i j) : i ≠ j := by
  cases c with
  | raw => exact RawStep.ne h
  | bank => exact BankStep.ne h

def sortedArc (h : D.Stroke c i j) : D.PageArc c :=
  if lt : i < j then ⟨(i,j),lt,h⟩
  else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt lt) (D.stroke_distinct h).symm,h.symm⟩

def strokePass (h : D.Stroke c i j) : D.Pass :=
  (D.arcName c (D.sortedArc h),decide (i < j))

theorem sorted_arc_read (h : D.Stroke c i j) :
    ((D.sortedArc h).val = (i,j) ∧ (D.strokePass h).2 = true ∧ i < j) ∨
    ((D.sortedArc h).val = (j,i) ∧ (D.strokePass h).2 = false ∧ j < i) := by
  by_cases lt : i < j
  · left
    simp [strokePass,sortedArc,lt]
  right
  have gt := lt_of_le_of_ne (le_of_not_gt lt) (D.stroke_distinct h).symm
  simp [strokePass,sortedArc,lt,gt]

theorem stroke_ends (h : D.Stroke c i j) :
    D.passEnds (D.strokePass h) = (.inl i,.inl j) := by
  unfold passEnds
  rcases D.sorted_arc_read h with ⟨a,b,_⟩|⟨a,b,_⟩
  · rw [b,ite_eq_left rfl]
    change D.pageEnds (D.arcName c (D.sortedArc h)) = _
    rw [D.arcName_ends,a]
  rw [b,ite_eq_right (by decide)]
  change (D.pageEnds (D.arcName c (D.sortedArc h))).swap = _
  rw [D.arcName_ends,a]
  rfl

theorem stroke_reverse (h : D.Stroke c i j) :
    (D.strokePass h.symm).1 = (D.strokePass h).1 ∧
    (D.strokePass h.symm).2 = !(D.strokePass h).2 := by
  have he : D.sortedArc h.symm = D.sortedArc h := by
    apply Subtype.ext
    rcases D.sorted_arc_read h with ⟨a,_,lt⟩|⟨a,_,lt⟩ <;>
      rcases D.sorted_arc_read h.symm with ⟨b,_,gt⟩|⟨b,_,gt⟩
    · exact (lt_asymm lt gt).elim
    · exact b.trans a.symm
    · exact b.trans a.symm
    exact (lt_asymm lt gt).elim
  refine ⟨congrArg (D.arcName c) he,?_⟩
  rcases lt_or_gt_of_ne (D.stroke_distinct h) with e|e <;>
    simp [strokePass,e,e.not_gt]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
