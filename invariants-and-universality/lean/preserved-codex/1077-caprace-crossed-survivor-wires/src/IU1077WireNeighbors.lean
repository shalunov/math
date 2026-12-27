import IU1077WireLetters
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem wire_start_free (s : D.Survivor) : D.FreeOcc (D.wireAt s 0 (Nat.zero_le _)) :=
  D.site_free _

theorem wire_end_free (s : D.Survivor) :
    D.FreeOcc (D.wireAt s (D.routeWord s).length le_rfl) := by
  rw [D.wireAt_end]
  exact D.site_free _

/-- The full coloured neighbour list at position k, with no fictitious
predecessor at zero or successor at the last occurrence. -/
theorem wire_neighbors (s : D.Survivor) (k : ℕ) (hk : k ≤ (D.routeWord s).length)
    (c : Hue) (j : D.Occ) :
    D.Stroke c (D.wireAt s k hk) j ↔
      (∃ h : k < (D.routeWord s).length, c = wireHue k ∧ j = D.wireAt s (k+1) h) ∨
      (∃ p : ℕ, ∃ h : p < (D.routeWord s).length,
        k = p+1 ∧ c = wireHue p ∧ j = D.wireAt s p h.le) := by
  constructor
  · intro e
    by_cases hc : c = wireHue k
    · subst c
      have lt : k < (D.routeWord s).length := by
        by_contra bad
        have he : k = (D.routeWord s).length := by omega
        subst k
        have last : wireHue (D.routeWord s).length = .bank := by rw [D.wire_odd,wireHue_odd]
        rw [last] at e
        exact D.wire_end_free s _ e
      exact .inl ⟨lt,rfl,e.unique (D.wire_stroke s k lt)⟩
    cases k with
    | zero =>
      cases c with
      | raw => exact (hc rfl).elim
      | bank => exact (D.wire_start_free s _ e).elim
    | succ p =>
      have h := wireHue_other hc
      subst c
      exact .inr ⟨p,hk,rfl,rfl,e.unique (D.wire_stroke s p hk).symm⟩
  rintro (⟨h,rfl,rfl⟩|⟨p,h,rfl,rfl,rfl⟩)
  · exact D.wire_stroke s k h
  exact (D.wire_stroke s p h).symm

theorem wire_interior_steps (s : D.Survivor) (p : ℕ) (hp : p+1 < (D.routeWord s).length) :
    let i := D.wireAt s (p+1) hp.le
    let l := D.wireAt s p (by omega)
    let r' := D.wireAt s (p+2) hp
    D.Stroke (wireHue p) i l ∧ D.Stroke (wireHue (p+1)) i r' ∧
      wireHue p ≠ wireHue (p+1) ∧ l ≠ r' := by
  refine ⟨(D.wire_stroke s p hp.le).symm,D.wire_stroke s (p+1) hp,wireHue_alternates p,?_⟩
  intro eq
  have e : p = p+2 := (D.route_spec s).2.2.1.getElem_inj_iff.mp eq
  omega

theorem wire_stroke_indices (s : D.Survivor) {i j : D.Occ} {c : Hue}
    (hi : i ∈ D.routeOcc s) (hj : j ∈ D.routeOcc s) (e : D.Stroke c i j) :
    let k := (D.wirePos s i hi).val
    let l := (D.wirePos s j hj).val
    (l = k+1 ∧ c = wireHue k) ∨ (k = l+1 ∧ c = wireHue l) := by
  dsimp only
  have st := e
  rw [← D.wirePos_read s hi] at st
  rcases (D.wire_neighbors s _ _ c j).mp st with ⟨h,hc,hj'⟩|⟨p,h,hk,hc,hj'⟩
  · exact .inl ⟨((D.wirePos_unique s hj _ h).mp hj'.symm).symm,hc⟩
  have hp := (D.wirePos_unique s hj p h.le).mp hj'.symm
  exact .inr ⟨by rw [← hp,hk],by rw [← hp,hc]⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
