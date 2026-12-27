import IU1077SideAddresses
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)


/-- A homotopy internal to this finite incidence graph. Besides
backtracking one may erase only a triangular circuit actually in
the recorded list, based at its initial corner. -/
inductive LocalMove : D.Point → D.Point → List D.Arrow → List D.Arrow → Prop
  | keep {u v p} : D.Walk u v p → LocalMove u v p p
  | symm {u v p q} : LocalMove u v p q → LocalMove u v q p
  | trans {u v p q t} : LocalMove u v p q → LocalMove u v q t → LocalMove u v p t
  | chain {u v w p q s t} : LocalMove u v p q → LocalMove v w s t →
      LocalMove u w (p ++ s) (q ++ t)
  | cancel (e) : e ∈ D.edges → LocalMove (D.tail e) (D.tail e) [e,D.reverseArrow e] []
  | triangle (a : MarkedFace f x) : a ∈ D.faces →
      LocalMove (D.corner a 0) (D.corner a 0) (D.outline a.rim) []

variable {D} {u v w : D.Point} {p q s t : List D.Arrow}

theorem LocalMove.valid (h : D.LocalMove u v p q) : D.Walk u v p ∧ D.Walk u v q := by
  induction h with
  | keep h => exact ⟨h,h⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ⟨ih.1,ik.2⟩
  | chain _ _ ih ik => exact ⟨ih.1.chain ik.1,ih.2.chain ik.2⟩
  | cancel e he => exact ⟨⟨he,rfl,D.mate_mem he,rfl,D.tip_reverse e⟩,rfl⟩
  | triangle a ha => exact ⟨(D.face_walk a ha).2,rfl⟩

theorem LocalMove.after (h : D.LocalMove u v p q) (k : D.Walk v w t) :
    D.LocalMove u w (p ++ t) (q ++ t) := .chain h (.keep k)
theorem LocalMove.before (k : D.Walk w u s) (h : D.LocalMove u v p q) :
    D.LocalMove w v (s ++ p) (s ++ q) := .chain (.keep k) h

theorem local_undo (h : D.Walk u v p) :
    D.LocalMove u u (p ++ p.reverse.map D.reverseArrow) [] := by
  induction p generalizing u with
  | nil => exact .keep rfl
  | cons e l ih =>
    obtain ⟨he,rfl,ht⟩ := (show e ∈ D.edges ∧ D.tail e = u ∧ D.Walk (D.tip e) v l from h)
    have ho : D.Walk (D.tail e) (D.tip e) [e] := ⟨he,rfl,rfl⟩
    have hk := ((ih ht).before ho).after ho.reverse
    apply LocalMove.trans _ (.cancel e he)
    simpa only [List.reverse_cons,List.map_append,List.append_assoc,List.cons_append,
      List.nil_append,List.reverse_nil,List.map_cons,List.map_nil] using hk

/-- One sewing pair may be contracted at its indicated position. -/
theorem cut_out {e : D.Arrow} (h : D.Walk u v (p ++ e :: D.reverseArrow e :: q)) :
    D.LocalMove u v (p ++ e :: D.reverseArrow e :: q) (p ++ q) := by
  obtain ⟨w,hw,ht⟩ := h.split
  have he := ht.1
  have hw' := ht.2.1
  have hq : D.Walk (D.tip (D.reverseArrow e)) v q := ht.2.2.2.2
  rw [D.tip_reverse] at hq
  rw [← hw'] at hw
  exact ((LocalMove.cancel e he).after hq).before hw

theorem sewn_move {l : List (Port f)} (hs : Stitched f l) (h : D.Walk u v (D.outline l)) :
    D.LocalMove u v (D.outline l) [] := by
  induction hs with
  | empty => exact .keep h
  | stitch a b c _ _ ih =>
    have he : D.outline (a ++ c :: mate c :: b) =
        D.outline a ++ D.arrow c :: D.reverseArrow (D.arrow c) :: D.outline b := by
      rw [outline,List.map_append]; rfl
    rw [he] at h ⊢
    have hk := cut_out h
    have hl : D.outline a ++ D.outline b = D.outline (a ++ b) := List.map_append.symm
    rw [hl] at hk
    exact hk.trans (ih hk.valid.2)

end Pattern
end Sewing
end IU1077.Cap.Development.Incidence
