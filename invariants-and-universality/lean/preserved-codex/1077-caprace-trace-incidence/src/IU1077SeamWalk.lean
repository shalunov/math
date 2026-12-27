import IU1077SeamVertices
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing
namespace Pattern
variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
variable (D : Pattern P)


/-- A walk in the glued finite incidence graph. The edges must be in
the finite support, and endpoints must agree as quotient vertices. -/
def Walk (u v : D.Point) : List D.Arrow → Prop
  | [] => u = v
  | a::l => a ∈ D.edges ∧ D.tail a = u ∧ Walk (D.tip a) v l

variable {D} {u v w : D.Point} {p q : List D.Arrow}

theorem Walk.read (h : D.Walk u v p) :
    Travel f (D.readPoint u) (D.readPoint v) (p.map D.readArrow) := by
  apply Runs.path
  induction p generalizing u with
  | nil => rw [Walk] at h; rw [h]; rfl
  | cons a p ih =>
    rw [Walk] at h
    rw [List.map_cons,Runs,← D.tail_label,← D.tip_label,h.2.1]
    exact ⟨rfl,ih h.2.2⟩

theorem Walk.split (h : D.Walk u v (p ++ q)) :
    ∃ z, D.Walk u z p ∧ D.Walk z v q := by
  induction p generalizing u with
  | nil => exact ⟨u,rfl,h⟩
  | cons a p ih =>
    rw [List.cons_append,Walk] at h
    obtain ⟨z,hz,hv⟩ := ih h.2.2
    exact ⟨z,⟨h.1,h.2.1,hz⟩,hv⟩

theorem Walk.chain (h : D.Walk u v p) (k : D.Walk v w q) : D.Walk u w (p ++ q) := by
  induction p generalizing u with
  | nil => rw [Walk] at h; rw [h]; exact k
  | cons a p ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem Walk.unique (h : D.Walk u v p) (k : D.Walk u w p) : v = w := by
  induction p generalizing u with
  | nil => rw [Walk] at h k; exact h.symm.trans k
  | cons a p ih => exact ih h.2.2 k.2.2

theorem Walk.reverse (h : D.Walk u v p) : D.Walk v u (p.reverse.map D.reverseArrow) := by
  induction p generalizing u with
  | nil => rw [Walk] at h; exact Eq.symm h
  | cons a p ih =>
    rw [List.reverse_cons,List.map_append]
    apply (ih h.2.2).chain
    exact ⟨D.mate_mem h.1,rfl,(D.tip_reverse a).trans h.2.1⟩

theorem Walk.of_turn {l : List (Port f)} (h : D.Walk u v (D.outline (turn l))) :
    D.Walk v u (D.outline l) := by
  have ht : (D.outline (turn l)).reverse.map D.reverseArrow = D.outline (turn (turn l)) := by
    simp only [outline,turn,List.map_reverse,List.map_map]; rfl
  rw [turn_turn] at ht
  exact ht ▸ h.reverse

theorem Block.mem {l} (h : D.Block l) {a : Port f} (ha : a ∈ l) : a ∈ D.ports := by
  cases h with
  | around t ht => exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,ha⟩)
  | outside =>
    have hm : mate a ∈ D.ports :=
      List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩)
    simpa only [mate_mate] using D.sewn.closed _ hm

theorem Block.rest {s l} (h : D.Block (s ++ l)) :
    D.Walk (D.point l.head?) D.root (D.outline l) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have ha := h.mem (List.mem_append_right _ (List.mem_cons_self ..))
    have ht : D.tip (D.arrow a) = D.point l.head? := Quot.sound (Tie.next h)
    refine ⟨⟨a,ha,rfl⟩,rfl,?_⟩
    rw [ht]
    exact ih (s := s ++ [a]) (by rw [List.append_assoc]; exact h)

theorem Block.walk {l} (h : D.Block l) : D.Walk D.root D.root (D.outline l) := by
  have he : D.root = D.point l.head? := Quot.sound (.first h)
  have ht := Block.rest (s := []) (l := l) (D := D) (by rw [List.nil_append]; exact h)
  rw [← he] at ht
  exact ht

variable (D)
def perimeter := D.outline D.boundary

theorem literal_boundary :
    D.Walk D.root D.root D.perimeter ∧ D.perimeter.map D.readArrow = r :=
  ⟨Block.walk (.outside), (D.read_outline _).trans D.literal⟩

theorem literal_length : D.perimeter.length = r.length := by
  have h := congrArg List.length D.literal_boundary.2
  rwa [List.length_map] at h

end Pattern
end Sewing
end IU1077.Cap.Development.Incidence
