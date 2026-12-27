import IU1077WireInvariant
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Walk to any prescribed endpoint of the kth occurrence. The proof
uses the original letter at each step, with its actual colour. -/
theorem wire_prefix (s : D.Survivor) (k : ℕ) (hk : k ≤ (D.routeWord s).length) (b : Bool) :
    Relation.EqvGen D.Crossed (D.site s.val,xor (wireParity k) b) (D.wireAt s k hk,b) := by
  induction k generalizing b with
  | zero =>
    cases b <;> exact .refl _
  | succ k ih =>
    rw [wireParity_adjacent (l := k) (.inr rfl)]
    have e := (D.crossed_stroke (D.wire_stroke s k hk) (!b)).1
    rw [Bool.not_not] at e
    exact .trans _ _ _ (ih (by omega) (!b)) (.rel _ _ e)

theorem wire_anchor (s : D.Survivor) (p : D.Occ × Bool) (hp : p.1 ∈ D.routeOcc s) :
    Relation.EqvGen D.Crossed (D.site s.val,D.wireBit s p hp) p := by
  have h := D.wire_prefix s _ (D.wirePos_bound s hp) p.2
  rw [D.wirePos_read s hp] at h
  exact h

theorem wire_complete (s : D.Survivor) {p q : D.Occ × Bool}
    (hp : p.1 ∈ D.routeOcc s) (hq : q.1 ∈ D.routeOcc s)
    (e : D.wireBit s p hp = D.wireBit s q hq) :
    Relation.EqvGen D.Crossed p q := by
  have link := D.wire_anchor s p hp
  rw [e] at link
  exact .trans _ _ _ (.symm _ _ link) (D.wire_anchor s q hq)

/-- The right endpoint can be supplied without assuming membership.
Projection and saturation force it onto this exact same route. -/
theorem wire_reach_iff (s : D.Survivor) (p q : D.Occ × Bool) (hp : p.1 ∈ D.routeOcc s) :
    Relation.EqvGen D.Crossed p q ↔
      ∃ hq : q.1 ∈ D.routeOcc s, D.wireBit s p hp = D.wireBit s q hq := by
  constructor
  · intro e
    have hq := (D.wire_closed s (D.crossed_project e)).mp hp
    exact ⟨hq,D.wire_invariant s e hp hq⟩
  rintro ⟨hq,h⟩
  exact D.wire_complete s hp hq h

theorem wire_same_site (s : D.Survivor) {i : D.Occ} (hi : i ∈ D.routeOcc s) (b c : Bool) :
    Relation.EqvGen D.Crossed (i,b) (i,c) ↔ b = c := by
  constructor
  · intro e
    have h := D.wire_invariant s e hi hi
    change xor (wireParity (D.wirePos s i hi).val) b =
      xor (wireParity (D.wirePos s i hi).val) c at h
    cases he : wireParity (D.wirePos s i hi).val <;> rw [he] at h <;> cases b <;> cases c <;> first | rfl | cases h
  rintro rfl
  exact .refl _

theorem wire_ends_bit (s : D.Survivor) (b : Bool) :
    D.wireBit s (D.site s.val,b) (D.route_start s) = b ∧
    D.wireBit s (D.site (D.pair s.val),b) (D.route_finish s) = !b := by
  change xor (wireParity (D.wirePos s _ (D.route_start s)).val) b = b ∧
    xor (wireParity (D.wirePos s _ (D.route_finish s)).val) b = !b
  rw [(D.wire_ends s).1,(D.wire_ends s).2,wireParity_odd]
  cases b <;> exact ⟨rfl,rfl⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
