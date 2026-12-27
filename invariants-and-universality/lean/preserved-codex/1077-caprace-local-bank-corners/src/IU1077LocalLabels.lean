import IU1077LocalQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

/-- Evaluation uses the original dart of the indexed port. -/
def localDart (j : D.LocalCorner u) : Dart f := (D.localPort u j).dart

theorem local_dart_at (j : D.LocalCorner u) :
    D.localDart u j = (D.port (D.localOcc u j)).dart := by
  rw [D.local_read]
  rfl

theorem local_stem_darts (t : D.Along u) :
    D.localDart u (D.localFront u t) = (D.frontPort u t).dart ∧
    D.localDart u (D.localRear u t) = flip f (D.localDart u (D.localFront u t)) := by
  simp only [localDart,(D.local_stem_ports u t).1,(D.local_stem_ports u t).2.1,
    mate,(D.stem_bank u t).same]
  exact ⟨trivial,trivial⟩

theorem local_rim_dart (i : Fin 3) :
    D.localDart u (D.localRim u i) = (D.tile u).face.side i := by
  rw [localDart,(D.local_rim_port u i).1]
  exact (D.tile u).edge_label i

section PortPath
variable {l : List (Port f)} {a b : Node f}

def cutNode (b : Node f) (l : List (Port f)) (n : ℕ) :=
  (l[n]?.map (fun p => source f p.dart)).getD b

theorem cutNode_first (h : Runs f b (labels l) a) : cutNode b l 0 = a := by
  cases l with
  | nil => exact Eq.symm h
  | cons d l => exact h.1

theorem cutNode_after (h : Runs f b (labels l) a) (i : Fin l.length) :
    cutNode b l (i.val+1) = target f (l.get i).dart := by
  induction l generalizing a with
  | nil => exact Fin.elim0 i
  | cons d l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact cutNode_first (l := l) h.2
    | succ i => exact ih h.2 ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem cutNode_get (b : Node f) (l : List (Port f)) (j : Fin l.length) :
    cutNode b l j.val = source f (l.get j).dart := by
  rw [cutNode,List.getElem?_eq_getElem j.isLt]
  rfl

theorem cutNode_wrap (h : Runs f a (labels l) a) (i : Fin l.length) :
    source f (l.get (cyclicNext i)).dart = target f (l.get i).dart := by
  rw [← cutNode_get a,← cutNode_after h i]
  by_cases e : i.val+1 < l.length
  · rw [show (cyclicNext i).val = i.val+1 from ite_eq_left e]
  rw [show (cyclicNext i).val = 0 from ite_eq_right e,cutNode_first h,
      cutNode,List.getElem?_eq_none (by omega)]
  rfl
end PortPath

theorem local_runs : Runs f x (labels (D.tile u).contour) x := by
  rw [MarkedFace.labels_contour]
  exact (D.tile u).face.closed.runs

theorem local_dart_next (j : D.LocalCorner u) :
    source f (D.localDart u (D.localNext u j)) = target f (D.localDart u j) := by
  let i : Fin (D.tile u).contour.length := ⟨j.val,by rw [D.local_size]; exact j.isLt⟩
  have e : (⟨(D.localNext u j).val,by rw [D.local_size]; exact (D.localNext u j).isLt⟩ :
      Fin (D.tile u).contour.length) = cyclicNext i := by
    apply Fin.ext
    change (D.localNext u j).val =
      (if j.val+1 < (D.tile u).contour.length then j.val+1 else 0)
    rw [D.local_next_val,D.local_size]
  change source f ((D.tile u).contour.get ⟨(D.localNext u j).val,_⟩).dart = _
  rw [e]
  exact cutNode_wrap (D.local_runs u) i

theorem local_join_label (i j : D.LocalCorner u) (h : D.LocalJoin u i j) :
    source f (D.localDart u i) = source f (D.localDart u j) := by
  cases h with
  | tail t =>
    rw [D.local_dart_next,(D.local_stem_darts u t).2]
    obtain ⟨e,s,g,hg⟩ := every_dart f (D.localDart u (D.localFront u t))
    rw [hg]
    cases s <;> rfl
  | tip t =>
    rw [D.local_dart_next,(D.local_stem_darts u t).2]
    obtain ⟨e,s,g,hg⟩ := every_dart f (D.localDart u (D.localFront u t))
    rw [hg]
    cases s <;> rfl

/-- A developed label, with no injectivity or global quotient assertion. -/
def localNode : D.LocalVertex u → Node f :=
  Quot.lift (fun j => source f (D.localDart u j)) (D.local_join_label u)

theorem local_endpoints (j : D.LocalCorner u) :
    D.localNode u (D.localClass u j) = source f (D.localDart u j) ∧
    D.localNode u (D.localClass u (D.localNext u j)) = target f (D.localDart u j) :=
  ⟨rfl,D.local_dart_next u j⟩

theorem local_root_label : D.localNode u (D.localClass u 0) = x := by
  let i : Fin (D.tile u).contour.length := ⟨0,by rw [D.local_size]; omega⟩
  exact (cutNode_get x _ i).symm.trans (cutNode_first (D.local_runs u))

theorem local_triangle_labels (i : Fin 3) :
    D.localNode u (D.localClass u (D.localRim u i)) = (D.tile u).face.corner i ∧
    D.localNode u (D.localClass u (D.localNext u (D.localRim u i))) =
      (D.tile u).face.corner (following i) := by
  rw [(D.local_endpoints u _).1,(D.local_endpoints u _).2,D.local_rim_dart]
  exact (D.tile u).face.incidence i

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
