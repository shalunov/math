import RestrictedNames
import Homogeneous

open Set Cardinal
open InvariantsUniversality.HomogeneousHost
open scoped Classical

namespace Pins
universe u x y
variable {X : Type x} [MeasurableSpace X] [StandardBorelSpace X]

/-- The two numbered conditions with the original regular-open tests. -/
theorem bound_equivalence (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    BoundOn κ F univ ↔
    ∀ H : Set (ℕ → X), MeasurableSet H →
      HomogeneousOn (jump F).r (Comparable F) H → BoundOn κ (jump F) H := by
  constructor
  · intro h H mH hom
    apply (boundOn_iff κ _ (meas_jump F mF) mH).mpr
    exact (sharp F mF κ hk).mp ((supports_iff_host κ F mF).mpr h) H mH hom
  · intro h
    apply (supports_iff_host κ F mF).mp
    apply (sharp F mF κ hk).mpr
    intro H mH hom
    exact (boundOn_iff κ _ (meas_jump F mF) mH).mp (h H mH hom)

theorem countable_bound_iff_ground (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) {H : Set X} (mH : MeasurableSet H) :
    BoundOn (ℵ₀ : Cardinal.{u}) E H ↔ GroundOn.{u,x} E H :=
  (boundOn_iff _ E mE mH).trans ((pinned_iff_supports _).symm.trans
    (groundOn_iff E mE mH).symm)

/-- Ground pins belong to the specified Borel restriction. -/
theorem ground_equivalence (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    GroundOn.{u,x} F univ ↔
    ∀ H : Set (ℕ → X), MeasurableSet H →
      HomogeneousOn (jump F).r (Comparable F) H → GroundOn.{u,x} (jump F) H := by
  rw [← countable_bound_iff_ground F mF MeasurableSet.univ,
      bound_equivalence F mF ℵ₀ le_rfl]
  exact forall_congr' fun H => forall_congr' fun mH => forall_congr' fun _ =>
    countable_bound_iff_ground _ (meas_jump F mF) mH

/-- Both colors of the induced partition. In fact the lower reduction
F ≤_B E is unnecessary for this implication. -/
theorem induced_upper (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (bound : BoundOn κ F univ)
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid Y) (ρ : Y → ℕ → X) (mρ : Measurable ρ)
    (red : ∀ a b, E.r a b ↔ (jump F).r (ρ a) (ρ b))
    (H : Set Y) (mH : MeasurableSet H)
    (hom : HomogeneousOn E.r (fun a b => Comparable F (ρ a) (ρ b)) H) :
    BoundOn κ E H :=
  (boundOn_iff κ E (reduction_borel F mF E mρ red) mH).mpr
    (pull_bound F mF κ hk ((supports_iff_host κ F mF).mpr bound) E ρ mρ red H mH hom)

/-- Invariants and Universality §3.5.1, pins:bound.
The support cardinal is the size of the forcing preorder. -/
theorem printed_pins_bound (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    (BoundOn κ F univ ↔ ∀ H : Set (ℕ → X), MeasurableSet H →
      HomogeneousOn (jump F).r (Comparable F) H → BoundOn κ (jump F) H) ∧
    (GroundOn.{u,x} F univ ↔ ∀ H : Set (ℕ → X), MeasurableSet H →
      HomogeneousOn (jump F).r (Comparable F) H → GroundOn.{u,x} (jump F) H) ∧
    (BoundOn κ F univ → ∀ {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
      (E : Setoid Y), (∃ f : X → Y, Measurable f ∧ ∀ a b, F.r a b ↔ E.r (f a) (f b)) →
      ∀ ρ : Y → ℕ → X, Measurable ρ → (∀ a b, E.r a b ↔ (jump F).r (ρ a) (ρ b)) →
      ∀ H : Set Y, MeasurableSet H →
        HomogeneousOn E.r (fun a b => Comparable F (ρ a) (ρ b)) H → BoundOn κ E H) := by
  refine ⟨bound_equivalence F mF κ hk,ground_equivalence F mF,?_⟩
  intro b Y _ _ E _ ρ mρ r H mH h
  exact induced_upper F mF κ hk b E ρ mρ r H mH h

end Pins
#print axioms Pins.bound_equivalence
#print axioms Pins.countable_bound_iff_ground
#print axioms Pins.ground_equivalence
#print axioms Pins.induced_upper
#check Pins.printed_pins_bound
#print axioms Pins.printed_pins_bound
