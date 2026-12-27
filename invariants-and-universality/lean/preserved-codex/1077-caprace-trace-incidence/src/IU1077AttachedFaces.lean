import IU1077SeamWalk
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)


def side (a : MarkedFace f x) (i : Fin 3) := D.arrow (a.edge i)
def corner (a : MarkedFace f x) (i : Fin 3) := D.tail (D.side a i)
def path (a : MarkedFace f x) := D.outline a.front

theorem face_walk (a : MarkedFace f x) (ha : a ∈ D.faces) :
    D.Walk D.root (D.corner a 0) (D.path a) ∧
    D.Walk (D.corner a 0) (D.corner a 0) (D.outline a.rim) := by
  have h := Block.walk (D := D) (.around a ha)
  have ho (p q : List (Port f)) : D.outline (p ++ q) = D.outline p ++ D.outline q :=
    List.map_append
  rw [MarkedFace.contour,ho,ho] at h
  obtain ⟨w,hw,ht⟩ := h.split
  obtain ⟨v,hv,hr⟩ := hw.split
  have hs : v = w := hv.unique (by rw [D.banks _ ha]; exact ht.of_turn)
  have he : D.corner a 0 = v := hr.2.1
  subst w; subst v
  exact ⟨hv,hr⟩

theorem attached (a : MarkedFace f x) (ha : a ∈ D.faces) (j : Fin 3) :
    D.side a j ∈ D.edges ∧ D.tip (D.side a j) = D.corner a (following j) := by
  have h := (D.face_walk a ha).2
  change D.Walk _ _ [D.side a 0,D.side a 1,D.side a 2] at h
  simp only [Walk] at h
  obtain ⟨h₀,_,h₁,e₀,h₂,e₁,e₂⟩ := h
  fin_cases j
  · exact ⟨h₀,e₀.symm⟩
  · exact ⟨h₁,e₁.symm⟩
  exact ⟨h₂,e₂⟩

theorem face_read (a : MarkedFace f x) (j : Fin 3) :
    D.readArrow (D.side a j) = a.face.side j ∧
    D.readPoint (D.corner a j) = a.face.corner j ∧
    D.readPoint (D.tip (D.side a j)) = a.face.corner (following j) := by
  have he : D.readArrow (D.side a j) = a.face.side j := a.edge_label j
  rw [corner,D.tail_label,D.tip_label,he]
  exact ⟨rfl,a.face.incidence j⟩

theorem path_read (a : MarkedFace f x) : (D.path a).map D.readArrow = a.face.stem :=
  (D.read_outline _).trans a.front_label

/-- Actual face indices, including repeats. -/
abbrev Face := Fin D.faces.length

def tile (i : D.Face) := D.faces.get i

theorem count_faces : D.faces.length = P.faces.length := by
  have he := congrArg List.length D.same_faces
  rwa [List.length_map] at he

theorem tile_mem (i : D.Face) : D.tile i ∈ D.faces := List.get_mem D.faces i

theorem oriented_tile (i : D.Face) :
    D.Walk D.root (D.corner (D.tile i) 0) (D.path (D.tile i)) ∧
    (D.path (D.tile i)).map D.readArrow = (D.tile i).face.stem ∧
    ∀ j, D.side (D.tile i) j ∈ D.edges ∧
      D.tip (D.side (D.tile i) j) = D.corner (D.tile i) (following j) ∧
      D.readArrow (D.side (D.tile i) j) = (D.tile i).face.side j ∧
      D.readPoint (D.corner (D.tile i) j) = (D.tile i).face.corner j := by
  have hm := D.tile_mem i
  refine ⟨(D.face_walk _ hm).1,D.path_read _,fun j => ?_⟩
  obtain ⟨ha,hb⟩ := D.attached _ hm j
  obtain ⟨hc,hd,_⟩ := D.face_read (D.tile i) j
  exact ⟨ha,hb,hc,hd⟩

variable {D}
theorem Walk.reach {v : D.Point} {p : List D.Arrow} (h : D.Walk D.root v p)
    {e} (he : e ∈ p) : ∃ q, D.Walk D.root (D.tail e) q := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp he
  obtain ⟨z,hz,hr⟩ := h.split
  exact ⟨s,by rw [show D.tail e = z from hr.2.1]; exact hz⟩

variable (D)
theorem connected_edge {e} (he : e ∈ D.edges) : ∃ q, D.Walk D.root (D.tail e) q := by
  obtain ⟨a,ha,rfl⟩ := he
  rcases List.mem_append.mp (show a ∈ D.faces.flatMap MarkedFace.contour ++ turn D.boundary
      from ha) with h|h
  · obtain ⟨b,hb,hk⟩ := List.mem_flatMap.mp h
    exact (Block.walk (D := D) (.around b hb)).reach (List.mem_map.mpr ⟨a,hk,rfl⟩)
  have hw := D.literal_boundary.1.reverse
  have heq : D.perimeter.reverse.map D.reverseArrow = D.outline (turn D.boundary) := by
    simp only [perimeter,outline,turn,List.map_reverse,List.map_map]; rfl
  rw [heq] at hw
  exact hw.reach (List.mem_map.mpr ⟨a,h,rfl⟩)

theorem connected_vertices {v} (hv : v ∈ D.vertices) : ∃ q, D.Walk D.root v q := by
  rcases hv with h|⟨e,he,rfl⟩
  · exact ⟨[],Eq.symm h⟩
  exact D.connected_edge he

end Pattern
end Sewing
end IU1077.Cap.Development.Incidence
