import IU1077BankPairing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The value at the cut before position n, with the terminal cut based at none. -/
def cutPoint (n : ℕ) : D.Point := D.point D.ports[n]?

theorem full_offset : D.offset D.faces.length = (D.faces.flatMap MarkedFace.contour).length := by
  simp [offset]

theorem ports_length : D.ports.length = D.offset D.faces.length + D.boundary.length := by
  simp [ports,D.full_offset,turn]

theorem offset_le (i : ℕ) (hi : i ≤ D.faces.length) : D.offset i ≤ D.ports.length := by
  rw [D.ports_length]
  exact (D.offset_mono hi).trans (Nat.le_add_right ..)

theorem occ_at (i : D.Occ) : Raw.At D.ports i.val (D.port i) :=
  List.getElem?_eq_getElem i.isLt

theorem cut_before {i : ℕ} {a : Port f} (h : Raw.At D.ports i a) :
    D.cutPoint i = D.point (some a) := congrArg D.point h

theorem cut_supported (i : ℕ) : D.cutPoint i ∈ D.vertices := by
  unfold cutPoint
  cases he : D.ports[i]? with
  | none => exact Or.inl rfl
  | some a =>
    have h : Raw.At D.ports i a := he
    exact Or.inr ⟨D.arrow a,⟨a,h.mem,rfl⟩,rfl⟩

/-- A suffix of the face list, followed by the exterior in the direction
in which it actually occurs, is a closed walk at the common root. -/
theorem suffix_walk (l : List (MarkedFace f x)) (hl : ∀ a ∈ l, a ∈ D.faces) :
    D.Walk D.root D.root (D.outline (l.flatMap MarkedFace.contour ++ turn D.boundary)) := by
  induction l with
  | nil =>
    have hw : D.Walk D.root D.root (D.outline D.boundary) := Block.walk .outside
    have ht : D.outline (turn D.boundary) = (D.outline D.boundary).reverse.map D.reverseArrow := by
      simp only [outline,turn,List.map_reverse,List.map_map]; rfl
    rw [List.flatMap_nil,List.nil_append,ht]
    exact hw.reverse
  | cons a l ih =>
    have hw : D.Walk D.root D.root (D.outline a.contour) :=
      Block.walk (.around a (hl a (List.mem_cons_self ..)))
    rw [List.flatMap_cons,List.append_assoc,outline,List.map_append]
    exact hw.chain (ih (fun b hb => hl b (List.mem_cons_of_mem a hb)))

theorem ports_walk : D.Walk D.root D.root (D.outline D.ports) :=
  D.suffix_walk D.faces (fun _ h => h)

variable {D} {l : List (Port f)} {u : D.Point}
theorem Walk.head_point (h : D.Walk u D.root (D.outline l)) : D.point l[0]? = u := by
  cases l with
  | nil => exact (show u = D.root from h).symm
  | cons a l => exact h.2.1

theorem Walk.next_point (h : D.Walk u D.root (D.outline l)) {i : ℕ} {a : Port f}
    (ha : Raw.At l i a) : D.point l[i+1]? = D.point (some (mate a)) := by
  induction l generalizing u i with
  | nil => exact (Nat.not_lt_zero _ ha.lt).elim
  | cons b l ih =>
    have sw : D.Walk (D.tip (D.arrow b)) D.root (D.outline l) := h.2.2
    cases i with
    | zero =>
      have he : b = a := Option.some.inj ha
      subst b
      exact sw.head_point
    | succ i => exact ih sw ha

variable (D)
theorem cut_zero : D.cutPoint 0 = D.root := D.ports_walk.head_point

theorem cut_last : D.cutPoint D.ports.length = D.root := by
  simp [cutPoint,root]

theorem cut_after {i : ℕ} {a : Port f} (h : Raw.At D.ports i a) :
    D.cutPoint (i+1) = D.point (some (mate a)) := D.ports_walk.next_point h

theorem cut_offset (i : ℕ) : D.cutPoint (D.offset i) = D.root := by
  have hw := D.suffix_walk (D.faces.drop i) (fun _ h => List.mem_of_mem_drop h)
  have eq : D.ports = (D.faces.take i).flatMap MarkedFace.contour ++
      ((D.faces.drop i).flatMap MarkedFace.contour ++ turn D.boundary) := by
    rw [← List.append_assoc,← List.flatMap_append,List.take_append_drop]; rfl
  unfold cutPoint offset
  rw [eq,List.getElem?_append_right (le_refl _),Nat.sub_self]
  exact hw.head_point

theorem cut_compatible : Raw.Compatible D.ports D.cutPoint := by
  refine ⟨D.cut_last.trans D.cut_zero.symm,?_⟩
  intro i j a s t
  rw [D.cut_before s,D.cut_after t,mate_mate]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
