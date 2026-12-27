import IU1077RotationCycles
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Before entry n of a walk, using its terminal vertex at the final cut. -/
def walkCut (v : D.Point) (l : List D.Arrow) (n : ℕ) :=
  (l[n]?.map D.tail).getD v

variable {D} {u v : D.Point} {l : List D.Arrow}

theorem Walk.first_cut (h : D.Walk u v l) : D.walkCut v l 0 = u := by
  cases l with
  | nil => exact Eq.symm h
  | cons a l => exact h.2.1

theorem Walk.after_cut (h : D.Walk u v l) (i : Fin l.length) :
    D.walkCut v l (i.val+1) = D.tip (l.get i) := by
  induction l generalizing u with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact h.2.2.first_cut
    | succ i =>
      have ht : i < l.length := Nat.lt_of_succ_lt_succ hi
      exact ih h.2.2 ⟨i,ht⟩

theorem Walk.cyclic_cut (h : D.Walk v v l) (i : Fin l.length) :
    D.tail (l.get (cyclicNext i)) = D.tip (l.get i) := by
  have atIndex (j : Fin l.length) : D.walkCut v l j.val = D.tail (l.get j) := by
    rw [walkCut,List.getElem?_eq_getElem j.isLt]
    rfl
  rw [← atIndex,← h.after_cut i]
  by_cases hi : i.val+1 < l.length
  · rw [show (cyclicNext i).val = i.val+1 from ite_eq_left hi]
  have hz : (cyclicNext i).val = 0 := ite_eq_right hi
  rw [hz,h.first_cut,walkCut,List.getElem?_eq_none (by omega)]
  rfl

variable (D)
theorem exterior_walk :
    D.Walk D.root D.root (List.ofFn (fun i => D.atSide (D.onExterior i))) ∧
    List.ofFn (fun i => D.atSide (D.onExterior i)) = D.perimeter.reverse.map D.reverseArrow := by
  have e : List.ofFn (fun i => D.atSide (D.onExterior i)) =
      D.perimeter.reverse.map D.reverseArrow := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_reverse]
    change D.reverseArrow (D.perimeter.get (Fin.rev ⟨i,_⟩)) = _
    apply congrArg D.reverseArrow
    simp only [List.get_eq_getElem,Fin.val_rev]
    congr 1
    omega
  exact ⟨e.symm ▸ D.literal_boundary.1.reverse,e⟩

theorem rim_walk (u : D.Face) :
    D.Walk (D.corner (D.tile u) 0) (D.corner (D.tile u) 0)
      (List.ofFn (fun j => D.atSide (D.onRim u j))) := by
  simp only [List.ofFn_succ,List.ofFn_zero]
  exact (D.face_walk (D.tile u) (D.tile_mem u)).2

theorem triangle_continuity (u : D.Face) (j : Fin 3) :
    D.tail (D.atSide (D.sigma (.inl (u,j)))) = D.tip (D.atSide (.inl (u,j))) :=
  ((D.oriented_tile u).2.2 j).2.1.symm

theorem exterior_continuity (k : Fin D.perimeter.length) :
    D.tail (D.atSide (D.sigma (.inr k))) = D.tip (D.atSide (.inr k)) := by
  have e := D.literal_boundary.1.cyclic_cut (cyclicPrev k)
  rw [next_prev] at e
  rw [D.sigma_exterior,atSide,atSide,D.tip_reverse]
  exact e.symm

theorem sigma_endpoints (a : D.Address) :
    D.tail (D.atSide (D.sigma a)) = D.tip (D.atSide a) := by
  rcases a with ⟨u,j⟩|k
  · exact D.triangle_continuity u j
  exact D.exterior_continuity k

theorem sigma_joint (a : D.Address) :
    D.joint (D.site (D.sigma a)).val = D.joint ((D.site a).val+1) := by
  rw [← (D.inverse_address (D.sigma a)).1,← (D.inverse_address a).2,D.sigma_endpoints]

theorem rho_joint (a : D.Address) :
    D.joint (D.site (D.rho a)).val = D.joint (D.site a).val :=
  (D.sigma_joint (D.pair a)).trans (D.joint_pair a).2

theorem rho_tail (a : D.Address) :
    D.tail (D.atSide (D.rho a)) = D.tail (D.atSide a) := by
  rw [← (D.equiv_address (D.rho a)).1,D.rho_joint,(D.equiv_address a).1]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
