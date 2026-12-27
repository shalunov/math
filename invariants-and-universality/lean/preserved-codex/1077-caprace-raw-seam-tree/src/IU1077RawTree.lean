import IU1077RawContour
import IU1077RawEdges
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

theorem empty_connected : Connected ([] : List (Port f)) := by
  intro x y
  rw [empty_root x,empty_root y]
  exact ⟨_,.nil _⟩

theorem empty_acyclic : Acyclic ([] : List (Port f)) := by
  intro x es r _
  cases r with
  | nil => rfl
  | step d _ =>
    obtain ⟨_,_,s,_⟩ := d
    exact (Nat.not_lt_zero _ s.lt).elim

/-- The induction adds one leaf and one fresh seam in the actual incidence relation. -/
theorem tree_induction (h : Stitched f L) : Connected L ∧ Acyclic L := by
  induction h with
  | empty => exact ⟨empty_connected,empty_acyclic⟩
  | stitch p q a h hf ih => exact ⟨connected_step h hf ih.1,acyclic_step h hf ih.2⟩

theorem no_loop (hc : Acyclic L) {x y : Vertex L} (d : Link L k x y) : x ≠ y := by
  rintro rfl
  have eq := hc _ [k] (.step d (.nil _)) (by simp)
  cases eq

theorem no_parallel (h : Stitched f L) (hc : Acyclic L) {x y : Vertex L}
    (d : Link L k x y) (d' : Link L l x y) : k = l := by
  by_contra ne
  have eq := hc _ [k,l] (.step d (.step (reverse_link h d') (.nil _))) (by simp [ne])
  cases eq

/-- A finite nonempty connected undirected incidence multigraph with no
nonempty closed trail. Keys range exactly over the supported seam classes.
Both orientations, uniqueness of endpoints up to reversal, and exclusion
of loops and parallel edges are explicit. -/
structure Tree (L : List (Port f)) : Prop where
  rooted : Nonempty (Vertex L)
  finiteV : Finite (Vertex L)
  finiteE : Finite (Edge L)
  paired : ∀ e : Edge L, ∃ u v : Fin L.length, u ≠ v ∧ L[v] = mate L[u] ∧
    ∀ w, seam L w = e ↔ w = u ∨ w = v
  symmetric : ∀ {k x y}, Link L k x y → Link L k y x
  endpoints : ∀ {k x y z w}, Link L k x y → Link L k z w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)
  traversal : Route L (corner L 0) (L.map Port.key) (corner L 0)
  connected : Connected L
  acyclic : Acyclic L
  loopless : ∀ {k x y}, Link L k x y → x ≠ y
  simple : ∀ {k l x y}, Link L k x y → Link L l x y → k = l

end Raw

theorem Stitched.raw_tree {L : List (Port f)} (h : Stitched f L) : Raw.Tree L := by
  obtain ⟨hc,ha⟩ := Raw.tree_induction h
  exact ⟨⟨Raw.corner L 0⟩,Raw.finite_vertices L,Raw.finite_edges L,Raw.two_occurrences h,
    Raw.reverse_link h,Raw.same_seam h,Raw.circuit L,hc,ha,Raw.no_loop ha,Raw.no_parallel h ha⟩

/-- The raw contour is used before any bank identifications. -/
theorem Pattern.ports_tree {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
    (D : Pattern P) : Raw.Tree D.ports := D.sewn.raw_tree

theorem Pattern.raw_contour {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
    (D : Pattern P) :
    (∀ i j k l : Fin D.ports.length, i < j → j < k → k < l →
      ¬ (D.ports[k] = mate D.ports[i] ∧ D.ports[l] = mate D.ports[j])) ∧
    Raw.Tree D.ports :=
  ⟨D.ports_noncrossing,D.ports_tree⟩

/-- The particular trace and pattern supplied by the frozen upstairs proof
have the raw tree and noncrossing properties on that very pattern. -/
theorem upstairs_raw_contour {x : Node up} {r : List (Dart up)} (h : Travel up x x r) :
    ∃ (t : BoundaryTrace up x x r []) (D : Pattern t.preDiagram),
      D.perimeter.map D.readArrow = r ∧
      (∀ i j k l : Fin D.ports.length, i < j → j < k → k < l →
        ¬ (D.ports[k] = mate D.ports[i] ∧ D.ports[l] = mate D.ports[j])) ∧
      Raw.Tree D.ports := by
  obtain ⟨t,D,_,_,_,_,_,_,_,_,_,he,_⟩ := upstairs_glued h
  exact ⟨t,D,he,D.raw_contour⟩

end IU1077.Cap.Development.Incidence.Sewing
