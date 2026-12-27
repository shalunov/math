import IU1077GluedContraction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)


theorem side_supported (a : D.Address) : D.atSide a ∈ D.edges := by
  have h : D.atSide a ∈ D.sides := (D.mem_layout _).mpr ⟨a,rfl⟩
  obtain ⟨b,hb,he⟩ := List.mem_map.mp h
  exact ⟨b,D.ends_sublist.subset hb,he⟩

theorem size_formula : D.sides.length = P.faces.length * 3 + r.length := by
  rw [D.size_sides,D.literal_length,D.count_faces]

theorem root_mem : D.root ∈ D.vertices := .inl rfl

theorem vertex_readback (i : D.Face) (j : Fin 3) :
    D.corner (D.tile i) j ∈ D.vertices ∧
    D.readPoint (D.corner (D.tile i) j) = (D.tile i).face.corner j :=
  ⟨(D.endpoints (D.side_supported (.inl (i,j)))).1,(D.face_read _ j).2.1⟩

theorem exterior_readback (k : Fin D.perimeter.length) :
    D.readArrow (D.perimeter.get k) = r.get (k.cast D.literal_length) := by
  have he := D.literal_boundary.2
  have eq (s : List (Dart f)) (h : D.perimeter.map D.readArrow = s)
      (hl : D.perimeter.length = s.length) :
      D.readArrow (D.perimeter.get k) = s.get (k.cast hl) := by
    subst s; simp
  exact eq r he D.literal_length

/-- A finite connected incidence graph, actual oriented triangular
attaching maps, and a literal exterior with a contraction inside
that same graph. No surface or curvature requirement is imposed. -/
theorem incidence_data :
    Finite ↥D.vertices ∧ Finite ↥D.edges ∧
    (∀ v ∈ D.vertices, ∃ q, D.Walk D.root v q) ∧
    D.faces.map MarkedFace.face = P.faces ∧
    (∀ i : D.Face, D.Walk D.root (D.corner (D.tile i) 0) (D.path (D.tile i)) ∧
      (D.path (D.tile i)).map D.readArrow = (D.tile i).face.stem ∧
      ∀ j, D.side (D.tile i) j ∈ D.edges ∧
        D.tip (D.side (D.tile i) j) = D.corner (D.tile i) (following j) ∧
        D.readArrow (D.side (D.tile i) j) = (D.tile i).face.side j ∧
        D.readPoint (D.corner (D.tile i) j) = (D.tile i).face.corner j) ∧
    Function.Involutive D.pair ∧ (∀ i, D.pair i ≠ i) ∧
    (∀ i, D.atSide (D.pair i) = D.reverseArrow (D.atSide i)) ∧
    D.Walk D.root D.root D.perimeter ∧ D.perimeter.map D.readArrow = r ∧
    D.LocalMove D.root D.root D.perimeter [] :=
  ⟨D.finite_vertices,D.finite_edges,fun _ h => D.connected_vertices h,D.same_faces,
    D.oriented_tile,D.matching.1,D.matching.2,D.pair_read,D.literal_boundary.1,
    D.literal_boundary.2,D.contract_perimeter⟩

end Pattern
end Sewing

open Sewing
variable {x : Node f} {r : List (Dart f)}

/-- The combinatorial gluing works trace by trace, with no change of
chamber occurrences or of the prescribed exterior. -/
theorem BoundaryTrace.glue (t : BoundaryTrace f x x r []) :
    ∃ D : Pattern t.preDiagram, D.faces.map MarkedFace.face = t.faces ∧
      D.faces.length ≤ t.length ∧ D.Walk D.root D.root D.perimeter ∧
      D.perimeter.map D.readArrow = r ∧ D.LocalMove D.root D.root D.perimeter [] := by
  obtain ⟨D⟩ := pattern t.preDiagram
  exact ⟨D,D.same_faces,D.count_faces.trans_le t.bound,D.literal_boundary.1,
    D.literal_boundary.2,D.contract_perimeter⟩

theorem contraction_iff_gluing :
    Move f x x r [] ↔ ∃ P : PreDiagram f x r, Nonempty (Pattern P) := by
  constructor
  · intro h
    obtain ⟨t⟩ := h.decompose
    exact ⟨t.preDiagram,pattern _⟩
  rintro ⟨P,⟨D⟩⟩
  exact D.projects_original

theorem spur_filling (h : Backtrack f x x r []) :
    ∃ (P : PreDiagram f x r) (D : Pattern P), D.faces = [] ∧
      D.Walk D.root D.root D.perimeter ∧ D.perimeter.map D.readArrow = r ∧
      D.LocalMove D.root D.root D.perimeter [] := by
  let P : PreDiagram f x r := ⟨[],h⟩
  obtain ⟨D⟩ := pattern P
  have hn : D.faces = [] := List.length_eq_zero_iff.mp D.count_faces
  exact ⟨P,D,hn,D.literal_boundary.1,D.literal_boundary.2,D.contract_perimeter⟩

/-- This existence statement is upstairs only. The trace comes
from the original relator comparison and contraction. -/
theorem upstairs_glued {x : Node up} {r : List (Dart up)} (h : Travel up x x r) :
    ∃ (t : BoundaryTrace up x x r []) (D : Pattern t.preDiagram),
      Finite ↥D.vertices ∧ Finite ↥D.edges ∧
      D.faces.map MarkedFace.face = t.faces ∧ D.faces.length ≤ t.length ∧
      Backtrack up x x r (bouquet t.faces) ∧
      Function.Involutive D.pair ∧ (∀ i, D.pair i ≠ i) ∧
      (∀ i, D.atSide (D.pair i) = D.reverseArrow (D.atSide i)) ∧
      D.Walk D.root D.root D.perimeter ∧ D.perimeter.map D.readArrow = r ∧
      D.LocalMove D.root D.root D.perimeter [] := by
  obtain ⟨t⟩ := upstairs_trace h
  obtain ⟨D,hf,hn,hw,he,hm⟩ := t.glue
  exact ⟨t,D,D.finite_vertices,D.finite_edges,hf,hn,t.preDiagram.readback,
    D.matching.1,D.matching.2,D.pair_read,hw,he,hm⟩

end IU1077.Cap.Development.Incidence
