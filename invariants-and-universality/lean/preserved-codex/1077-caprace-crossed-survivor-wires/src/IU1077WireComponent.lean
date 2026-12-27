import IU1077WireNeighbors
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem wire_saturated (s : D.Survivor) {i j : D.Occ} (h : D.RawBank i j) :
    i ∈ D.routeOcc s ↔ j ∈ D.routeOcc s := by
  rcases h with e|e
  · exact D.route_step_iff s e
  exact D.route_step_iff s e

theorem wire_rawBank_positions (s : D.Survivor) {i j : D.Occ}
    (hi : i ∈ D.routeOcc s) (hj : j ∈ D.routeOcc s) (e : D.RawBank i j) :
    let k := (D.wirePos s i hi).val
    let l := (D.wirePos s j hj).val
    l = k+1 ∨ k = l+1 := by
  rcases e with h|h
  · exact (D.wire_stroke_indices s hi hj h).imp And.left And.left
  exact (D.wire_stroke_indices s hi hj h).imp And.left And.left

theorem wire_step_at (s : D.Survivor) {i j : D.Occ}
    (hi : i ∈ D.routeOcc s) (hj : j ∈ D.routeOcc s)
    (h : (D.wirePos s j hj).val = (D.wirePos s i hi).val + 1) : D.RawBank i j := by
  have hl := D.wirePos_bound s hj
  have hk : (D.wirePos s i hi).val < (D.routeWord s).length := by omega
  have e := D.wire_adjacent s _ hk
  have he := (D.wirePos_unique s hj _ hk).mpr h.symm
  rwa [D.wirePos_read s hi,he] at e

theorem wire_rawBank_iff (s : D.Survivor) {i j : D.Occ}
    (hi : i ∈ D.routeOcc s) (hj : j ∈ D.routeOcc s) :
    D.RawBank i j ↔ (D.wirePos s j hj).val = (D.wirePos s i hi).val + 1 ∨
      (D.wirePos s i hi).val = (D.wirePos s j hj).val + 1 := by
  refine ⟨D.wire_rawBank_positions s hi hj,?_⟩
  rintro (e|e)
  · exact D.wire_step_at s hi hj e
  rcases D.wire_step_at s hj hi e with g|g
  · exact .inl g.symm
  exact .inr g.symm

theorem wire_connected (s : D.Survivor) (k : ℕ) (hk : k ≤ (D.routeWord s).length) :
    Relation.EqvGen D.RawBank (D.site s.val) (D.wireAt s k hk) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .trans _ _ _ (ih (by omega)) (.rel _ _ (D.wire_adjacent s k hk))

theorem wire_closed (s : D.Survivor) {i j : D.Occ} (h : Relation.EqvGen D.RawBank i j) :
    i ∈ D.routeOcc s ↔ j ∈ D.routeOcc s := by
  induction h with
  | rel _ _ e => exact D.wire_saturated s e
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

theorem wire_component (s : D.Survivor) :
    D.rawBankComponent (D.site s.val) = {i | i ∈ D.routeOcc s} := by
  apply Set.ext
  intro i
  change Relation.EqvGen D.RawBank (D.site s.val) i ↔ i ∈ D.routeOcc s
  refine ⟨fun e => (D.wire_closed s e).mp (D.route_start s),fun hi => ?_⟩
  have h := D.wire_connected s _ (D.wirePos_bound s hi)
  rwa [D.wirePos_read s hi] at h

theorem wire_free_sites (s : D.Survivor) :
    D.site s.val ≠ D.site (D.pair s.val) ∧
    {i : D.Occ | i ∈ D.routeOcc s ∧ D.FreeOcc i} = {D.site s.val,D.site (D.pair s.val)} := by
  have h := D.two_free_sites (a := s.val) (i := D.site s.val) (.refl _)
  rw [D.wire_component] at h
  exact h

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
