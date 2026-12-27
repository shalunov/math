import IU1077RawTree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Positions count all ports, including both occurrences of each cut stem. -/
abbrev Occ := Fin D.ports.length
def port (u : D.Occ) := D.ports.get u
def reading (u : D.Occ) := D.arrow (D.port u)

theorem port_injective : Function.Injective D.port :=
  fun _ _ he => D.sewn.distinct.get_inj_iff.mp he

def offset (n : ℕ) := ((D.faces.take n).flatMap MarkedFace.contour).length

theorem offset_mono {i j : ℕ} (h : i ≤ j) : D.offset i ≤ D.offset j := by
  have hs : D.faces.take i ++ (D.faces.take j).drop i = D.faces.take j := by
    simpa only [List.take_take,min_eq_left h] using List.take_append_drop i (D.faces.take j)
  unfold offset
  conv => rhs; rw [← hs,List.flatMap_append,List.length_append]
  exact Nat.le_add_right ..

theorem offset_next (u : D.Face) :
    D.offset (u.val + 1) = D.offset u.val + (D.tile u).contour.length := by
  unfold offset
  rw [List.take_succ_eq_append_getElem u.isLt,List.flatMap_append,List.flatMap_singleton,
    List.length_append]
  rfl

theorem block_before {u v : D.Face} (h : u < v) :
    D.offset u.val + (D.tile u).contour.length ≤ D.offset v.val := by
  rw [← D.offset_next u]
  exact D.offset_mono h

def stemWidth (u : D.Face) := (D.tile u).front.length
abbrev Along (u : D.Face) := Fin (D.stemWidth u)

theorem rear_width (u : D.Face) : (D.tile u).rear.length = D.stemWidth u := by
  have he := congrArg List.length ((D.tile u).rear_label.trans (D.tile u).front_label.symm)
  simp only [labels,List.length_map] at he
  exact he

theorem block_size (u : D.Face) :
    (D.tile u).contour.length = D.stemWidth u + 3 + D.stemWidth u := by
  simp only [MarkedFace.contour,List.length_append,turn,List.length_map,List.length_reverse,
    D.rear_width u]
  rfl

theorem index_left {l : List (Port f)} {i : ℕ} {a : Port f} (q : List (Port f))
    (h : Raw.At l i a) : Raw.At (l ++ q) i a := by
  unfold Raw.At
  rw [List.getElem?_append_left h.lt]
  exact h

theorem index_right {l : List (Port f)} {i : ℕ} {a : Port f} (p : List (Port f))
    (h : Raw.At l i a) : Raw.At (p ++ l) (p.length+i) a := by
  unfold Raw.At
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  exact h

theorem index_turn (l : List (Port f)) (i : Fin l.length) :
    Raw.At (turn l) (l.length - 1 - i.val) (mate (l.get i)) := by
  apply List.getElem?_eq_some_iff.mpr
  have hi := i.isLt
  refine ⟨by simp only [turn,List.length_map,List.length_reverse]; omega,?_⟩
  simp only [turn,List.getElem_map,List.getElem_reverse,List.get_eq_getElem]
  congr 2
  omega

theorem in_block (u : D.Face) {i : ℕ} {a : Port f} (h : Raw.At (D.tile u).contour i a) :
    Raw.At D.ports (D.offset u.val + i) a := by
  have split : D.faces = D.faces.take u.val ++ [D.tile u] ++ D.faces.drop (u.val+1) := by
    have hh := List.take_append_drop (u.val+1) D.faces
    rw [List.take_succ_eq_append_getElem u.isLt] at hh
    exact hh.symm
  unfold ports
  conv => arg 1; rw [split,List.flatMap_append,List.flatMap_append,List.flatMap_singleton]
  exact index_left _ (index_left _ (index_right _ h))

def frontPort (u : D.Face) (t : D.Along u) := (D.tile u).front.get t
def rearPort (u : D.Face) (t : D.Along u) :=
  (D.tile u).rear.get ⟨t.val,by rw [D.rear_width]; exact t.isLt⟩

theorem stem_zip (u : D.Face) (t : D.Along u) :
    (D.frontPort u t,D.rearPort u t) ∈ (D.tile u).front.zip (D.tile u).rear := by
  have ht : t.val < ((D.tile u).front.zip (D.tile u).rear).length := by
    rw [List.length_zip,D.rear_width]
    exact lt_min t.isLt t.isLt
  have h := List.getElem_mem ht
  rw [List.getElem_zip] at h
  exact h

theorem stem_bank (u : D.Face) (t : D.Along u) :
    D.Bank (D.frontPort u t) (D.rearPort u t) :=
  ⟨D.tile u,D.tile_mem u,D.stem_zip u t⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
