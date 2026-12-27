import IU1077SewnPorts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing

variable {x : Node f} {r : List (Dart f)}

/-- Both banks of the cut along the stem are indexed from root
to triangle. The second bank is traversed backwards in the contour. -/
structure MarkedFace (f : E →* G) (x : Node f) where
  face : RootedFace f x
  front : List (Port f)
  rear : List (Port f)
  edge : Fin 3 → Port f
  front_label : labels front = face.stem
  rear_label : labels rear = face.stem
  edge_label : ∀ i, (edge i).dart = face.side i

namespace MarkedFace
def rim (a : MarkedFace f x) := [a.edge 0,a.edge 1,a.edge 2]
def contour (a : MarkedFace f x) := a.front ++ a.rim ++ turn a.rear

theorem labels_rim (a : MarkedFace f x) : labels a.rim = a.face.rim := by
  rw [rim,labels,List.map_cons,List.map_cons,List.map_cons,List.map_nil,
    a.edge_label,a.edge_label,a.edge_label]
  rfl

theorem labels_contour (a : MarkedFace f x) : labels a.contour = a.face.contour := by
  have h (p q : List (Port f)) : labels (p++q) = labels p ++ labels q := List.map_append
  rw [contour,h,h,labels_turn,a.front_label,a.labels_rim,a.rear_label]; rfl

theorem mark_rim (a : RootedFace f x) (L : List (Port f)) (h : labels L = a.rim) :
    ∃ e : Fin 3 → Port f, (∀ i, (e i).dart = a.side i) ∧ [e 0,e 1,e 2] = L := by
  change L.map Port.dart = [a.side 0,a.side 1,a.side 2] at h
  rcases L with _|⟨u,_|⟨v,_|⟨w,_|⟨_,_⟩⟩⟩⟩ <;> simp only [List.map_cons,List.map_nil,
    List.cons.injEq,reduceCtorEq,and_true,and_false] at h
  refine ⟨![u,v,w],?_,rfl⟩
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem mark_face (a : RootedFace f x) (L : List (Port f)) (h : labels L = a.contour) :
    ∃ b : MarkedFace f x, b.face = a ∧ b.contour = L := by
  rw [RootedFace.contour,labels] at h
  obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp h
  obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp hp
  obtain ⟨e,he,rfl⟩ := mark_rim a v hv
  have ht : labels (turn q) = a.stem := by
    rw [labels_turn,labels,hq,reversed_twice]
  refine ⟨⟨a,u,turn q,e,hu,ht,he⟩,rfl,?_⟩
  change _ ++ turn (turn q) = _
  rw [turn_turn]; rfl

theorem mark_all (A : List (RootedFace f x)) (L : List (Port f)) (h : labels L = bouquet A) :
    ∃ B : List (MarkedFace f x), B.map MarkedFace.face = A ∧ B.flatMap contour = L := by
  induction A generalizing L with
  | nil =>
    have hl : L = [] := List.map_eq_nil_iff.mp h
    exact ⟨[],rfl,hl.symm⟩
  | cons a A ih =>
    change L.map Port.dart = a.contour ++ bouquet A at h
    obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp h
    obtain ⟨b,he,ht⟩ := mark_face a p hp
    obtain ⟨B,hB,hq'⟩ := ih q hq
    exact ⟨b::B,by rw [List.map_cons,he,hB],by rw [List.flatMap_cons,ht,hq']⟩

end MarkedFace

/-- A finite presentation by occurrences. The exterior is indexed in
the requested direction and occurs reversed along the sewing contour. -/
structure Pattern (P : PreDiagram f x r) where
  faces : List (MarkedFace f x)
  boundary : List (Port f)
  same_faces : faces.map MarkedFace.face = P.faces
  literal : labels boundary = r
  sewing : Stitched f (faces.flatMap MarkedFace.contour ++ turn boundary)

theorem pattern (P : PreDiagram f x r) : Nonempty (Pattern P) := by
  obtain ⟨L,hL,hs⟩ := mark (sew P)
  obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp hL
  obtain ⟨B,hB,rfl⟩ := MarkedFace.mark_all _ p hp
  refine ⟨⟨B,turn q,hB,?_,?_⟩⟩
  · rw [labels_turn,labels,hq,reversed_twice]
  rw [turn_turn]; exact hs

end Sewing
end IU1077.Cap.Development.Incidence
