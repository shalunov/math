import IU1077TieEncoding
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A sequence of quotient corners for a block in the original
orientation. Its two ends are the root even for a zero-length block. -/
structure CutSequence (l : List (Port f)) (c : ℕ → D.Joint) : Prop where
  start : c 0 = D.joint 0
  finish : c l.length = D.joint 0
  endpoints : ∀ {i a}, Raw.At l i a →
    D.encode (some a) = c i ∧ D.encode (some (mate a)) = c (i+1)

theorem face_sequence (u : D.Face) :
    D.CutSequence (D.tile u).contour (fun n => D.joint (D.offset u.val + n)) := by
  constructor
  · rw [Nat.add_zero]
    exact D.joint_offset u.isLt.le
  · rw [← D.offset_next u]
    exact D.joint_offset u.isLt
  intro i a h
  have s := D.in_block u h
  exact ⟨D.encode_at s,D.encode_after s⟩

/-- In the raw list, an exterior port at original index i has its mate
at the final block's reversed index. -/
theorem boundary_occurs {i : ℕ} {a : Port f} (h : Raw.At D.boundary i a) :
    Raw.At D.ports (D.offset D.faces.length + (D.boundary.length - 1 - i)) (mate a) := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [D.full_offset]
  exact index_right _ (index_turn D.boundary ⟨i,hi⟩)

theorem exterior_sequence :
    D.CutSequence D.boundary
      (fun n => D.joint (D.offset D.faces.length + (D.boundary.length - n))) := by
  constructor
  · rw [Nat.sub_zero,← D.ports_length,D.joint_wrap]
  · rw [Nat.sub_self,Nat.add_zero]
    exact D.joint_offset le_rfl
  intro i a h
  have hi := h.lt
  obtain ⟨e,d⟩ := D.encode_turned (D.boundary_occurs h)
  refine ⟨e.trans (congrArg D.joint ?_),d.trans (congrArg D.joint ?_)⟩ <;> omega

variable {D} {l p q : List (Port f)} {c : ℕ → D.Joint} {a : Port f}
theorem Block.sequence (b : D.Block l) : ∃ c, D.CutSequence l c := by
  cases b with
  | outside => exact ⟨_,D.exterior_sequence⟩
  | around u hu =>
    obtain ⟨i,rfl⟩ := List.get_of_mem hu
    exact ⟨_,D.face_sequence i⟩

theorem CutSequence.suffix (s : D.CutSequence (p ++ q) c) :
    D.encode q.head? = c p.length := by
  cases q with
  | nil =>
    have he := s.finish
    rw [List.append_nil] at he
    exact he.symm
  | cons a q =>
    have ha : Raw.At (p ++ a :: q) p.length a :=
      index_right p (show Raw.At (a :: q) 0 a from rfl)
    exact (s.endpoints ha).1

theorem Block.first_encoded (h : D.Block l) : D.encode none = D.encode l.head? := by
  obtain ⟨c,s⟩ := h.sequence
  have e := CutSequence.suffix (p := []) (q := l) s
  exact s.start.symm.trans e.symm

theorem Block.next_encoded (h : D.Block (p ++ a :: q)) :
    D.encode (some (mate a)) = D.encode q.head? := by
  obtain ⟨c,s⟩ := h.sequence
  have ha : Raw.At (p ++ a :: q) p.length a :=
    index_right p (show Raw.At (a :: q) 0 a from rfl)
  have ss : D.CutSequence ((p ++ [a]) ++ q) c := by
    rw [List.append_assoc]
    exact s
  have he := ss.suffix
  rw [List.length_append,List.length_singleton] at he
  exact (s.endpoints ha).2.trans he.symm

theorem Tie.encoded {u v : Option (Port f)} (e : D.Tie u v) : D.encode u = D.encode v := by
  cases e with
  | seam s => exact s.encoded
  | first h => exact h.first_encoded
  | next h => exact h.next_encoded

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
