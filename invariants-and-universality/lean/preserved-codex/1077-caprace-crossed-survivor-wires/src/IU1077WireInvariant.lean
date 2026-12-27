import IU1077WireComponent
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- False marks the before endpoint and true the after endpoint. Only
a genuine raw or bank crossing is allowed. Each crossing flips the side. -/
def Crossed (p q : D.Occ × Bool) : Prop :=
  D.RawBank p.1 q.1 ∧ q.2 = !p.2

theorem crossed_iff (i j : D.Occ) (b c : Bool) :
    D.Crossed (i,b) (j,c) ↔
      (D.rawMate i = j ∨ D.bankMate i = some j) ∧ c = !b :=
  and_congr (D.rawBank_iff i j) Iff.rfl

theorem crossed_stroke {i j : D.Occ} {c : Hue} (e : D.Stroke c i j) (b : Bool) :
    D.Crossed (i,b) (j,!b) ∧ D.Crossed (j,!b) (i,b) := by
  cases c with
  | raw => exact ⟨⟨.inl e,rfl⟩,⟨.inl e.symm,(Bool.not_not _).symm⟩⟩
  | bank => exact ⟨⟨.inr e,rfl⟩,⟨.inr e.symm,(Bool.not_not _).symm⟩⟩

theorem crossed_project {p q : D.Occ × Bool} (h : Relation.EqvGen D.Crossed p q) :
    Relation.EqvGen D.RawBank p.1 q.1 := by
  induction h with
  | rel _ _ e => exact .rel _ _ e.1
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ig => exact .trans _ _ _ ih ig

def wireParity (k : ℕ) : Bool := decide (k % 2 = 1)

theorem wireParity_even (n : ℕ) : wireParity (2*n) = false := by
  simp [wireParity,show 2*n % 2 = 0 by omega]

theorem wireParity_odd (n : ℕ) : wireParity (2*n+1) = true := by
  simp [wireParity,show (2*n+1) % 2 = 1 by omega]

theorem wireParity_next (k : ℕ) : wireParity (k+1) = !wireParity k := by
  by_cases e : k % 2 = 0
  · simp [wireParity,e,show (k+1)%2 = 1 by omega]
  simp [wireParity,show k%2 = 1 by omega,show (k+1)%2 = 0 by omega]

theorem wireParity_adjacent {k l : ℕ} (h : l = k+1 ∨ k = l+1) (b : Bool) :
    xor (wireParity k) b = xor (wireParity l) (!b) := by
  rcases h with rfl|rfl
  · rw [wireParity_next]
    cases wireParity k <;> cases b <;> rfl
  rw [wireParity_next]
  cases wireParity l <;> cases b <;> rfl

/-- This bit uses the unique position in the given survivor list.
The membership proof excludes every occurrence outside the list. -/
def wireBit (s : D.Survivor) (p : D.Occ × Bool) (h : p.1 ∈ D.routeOcc s) : Bool :=
  xor (wireParity (D.wirePos s p.1 h).val) p.2

theorem crossed_invariant (s : D.Survivor) {p q : D.Occ × Bool}
    (hp : p.1 ∈ D.routeOcc s) (hq : q.1 ∈ D.routeOcc s) (e : D.Crossed p q) :
    D.wireBit s p hp = D.wireBit s q hq := by
  unfold wireBit
  rw [e.2]
  exact wireParity_adjacent (D.wire_rawBank_positions s hp hq e.1) _

theorem wire_invariant (s : D.Survivor) {p q : D.Occ × Bool}
    (e : Relation.EqvGen D.Crossed p q) (hp : p.1 ∈ D.routeOcc s) (hq : q.1 ∈ D.routeOcc s) :
    D.wireBit s p hp = D.wireBit s q hq := by
  induction e with
  | rel _ _ g => exact D.crossed_invariant s hp hq g
  | refl => rfl
  | symm _ _ _ ih => exact (ih hq hp).symm
  | trans _ _ _ g _ ih ig =>
    have mid := (D.wire_closed s (D.crossed_project g)).mp hp
    exact (ih hp mid).trans (ig mid hq)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
