import IU1077GluedMoves
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)


theorem contract_contour (a : MarkedFace f x) (ha : a ∈ D.faces) :
    D.LocalMove D.root D.root (D.outline a.contour) [] := by
  have hh := (D.face_walk a ha).1
  have he : D.outline a.contour =
      (D.path a ++ D.outline a.rim) ++ (D.path a).reverse.map D.reverseArrow := by
    have ho (p q : List (Port f)) : D.outline (p ++ q) = D.outline p ++ D.outline q :=
      List.map_append
    rw [MarkedFace.contour,ho,ho,← D.banks_turn _ ha]
    simp only [path,outline,turn,List.map_reverse,List.map_map]; rfl
  rw [he]
  have hc := ((LocalMove.triangle a ha).before hh).after hh.reverse
  rw [List.append_nil] at hc
  exact hc.trans (local_undo hh)

theorem contract_faces (l : List (MarkedFace f x)) (h : ∀ a ∈ l, a ∈ D.faces) :
    D.LocalMove D.root D.root (D.outline (l.flatMap MarkedFace.contour)) [] := by
  induction l with
  | nil => exact .keep rfl
  | cons a t ih =>
    have hh := D.contract_contour a (h a (List.mem_cons_self ..))
    rw [List.flatMap_cons,outline,List.map_append]
    exact hh.chain (ih (fun _ hm => h _ (List.mem_cons_of_mem a hm)))

theorem contour_compare :
    D.LocalMove D.root D.root
      (D.outline (D.faces.flatMap MarkedFace.contour) ++ D.perimeter.reverse.map D.reverseArrow)
      [] := by
  have he : D.outline D.ports =
      D.outline (D.faces.flatMap MarkedFace.contour) ++ D.perimeter.reverse.map D.reverseArrow := by
    simp only [ports,perimeter,outline,turn,List.map_append,List.map_reverse,List.map_map]; rfl
  rw [← he]
  apply sewn_move D.sewn
  rw [he]
  exact (D.contract_faces D.faces (fun _ h => h)).valid.1.chain D.literal_boundary.1.reverse

/-- The boundary contracts in the finite graph using just its own
triangular circuits and backtracks. -/
theorem contract_perimeter : D.LocalMove D.root D.root D.perimeter [] := by
  have h := D.literal_boundary.1
  have hf := D.contract_faces D.faces (fun _ k => k)
  have ht : D.LocalMove D.root D.root (D.perimeter.reverse.map D.reverseArrow) [] :=
    (hf.symm.after h.reverse).trans D.contour_compare
  have he := ht.symm.before h
  rw [List.append_nil] at he
  exact he.trans (local_undo h)

end Pattern

theorem signed_move (f : E →* G) (t : Triangle G) (b : Bool) :
    Move f (node f .a t.1) (node f .a t.1) (circuit f t b) [] := by
  have h := Move.face (f := f) t.2 t.1
  cases b with
  | true =>
    have hm := h.chain (.same (Travel.step (.ac t.2) false t.1))
    exact hm.trans (.cancel (.ac t.2) true t.1)
  | false =>
    have hp := h.valid.1
    have hm := h.symm.chain (.same hp.reverse)
    have hu := hp.reverse.undo
    rw [reversed_twice] at hu
    exact hm.trans hu

namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r} {D : Pattern P}
variable {u v : D.Point} {p q : List D.Arrow}

theorem LocalMove.project (h : D.LocalMove u v p q) :
    Move f (D.readPoint u) (D.readPoint v) (p.map D.readArrow) (q.map D.readArrow) := by
  induction h with
  | keep h => exact .same h.read
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | chain _ _ ih ik => rw [List.map_append,List.map_append]; exact .chain ih ik
  | cancel e _ =>
    rw [D.tail_label,List.map_cons,List.map_cons,D.reverse_label]
    exact Move.spur _
  | triangle a _ =>
    have hc := (D.face_read a 0).2.1
    rw [D.read_outline,a.labels_rim,hc,RootedFace.corner]
    have hh : signedVertex f a.face.chamber a.face.positive 0 =
        node f .a a.face.chamber.1 := by cases a.face.positive <;> rfl
    rw [hh]
    exact signed_move ..

theorem projects_original (D : Pattern P) : Move f x x r [] := by
  have h := D.contract_perimeter.project
  rw [D.literal_boundary.2] at h
  exact h

end Pattern
end Sewing
end IU1077.Cap.Development.Incidence
