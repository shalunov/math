import G53Main

/-! Independent use of the printed statement. The first test spells out
both the action hypothesis and the activity test from rigid subgroup orbits. -/
noncomputable section
open G53 Set
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable (action : ∀ g : Γ, Measurable (fun x : X => g • x))
include action

example (h : ∀ x : X, ∀ D : Set (ℕ → Bool),
    D ⊆ {r | ∀ n, ((fun g : Γ => g • x) '' (Kv (pref r n) : Set Γ)).Infinite} ∩
      range (fun g : Γ => move g o) →
    D.Nonempty → ∃ y ∈ D, ∃ U : Set (ℕ → Bool), IsOpen U ∧ y ∈ U ∧ ∀ z ∈ D, z ∈ U → y = z) :
    ∃ F : ℕ → X → X → Prop,
      (∀ n, Equivalence (F n)) ∧
      (∀ n, MeasurableSet {z : X × X | F n z.1 z.2}) ∧
      (∀ n x, {y | F n x y}.Finite) ∧
      (∀ n x y, F n x y → ∃ g : Γ, g • x = y) ∧
      (∀ n m, n ≤ m → ∀ x y, F n x y → F m x y) ∧
      (∀ x y, (∃ g : Γ, g • x = y) ↔ ∃ n, F n x y) ∧
      (∀ x y, (∃ g : Γ, g • x = y) ↔ ∃ n, ∀ m ≥ n, F m x y) :=
  G53.appendix_A_5_3 action h

example (R : ℕ → X → Set Sing)
    (mb : ∀ i, MeasurableSet {z : X × Sing | z.2 ∈ R i z.1})
    (eq : ∀ i s, (s = a ∨ s = b ∨ s = c ∨ s = d) → ∀ x, R i (s • x) = shift s '' R i x)
    (sc : ∀ i x, Scattered (Subtype.val '' R i x))
    (cover : ∀ x, {p : Sing | p.val ∈ paths x} ⊆ ⋃ i, R i x) :
    Weiss.Hyperfinite (fun x y : X => ∃ g : Γ, g • x = y) :=
  G53.scattered_layers action R mb eq sc cover

example (A : ℕ → X → Set Sing)
    (fin : ∀ n x, (A n x).Finite)
    (mb : ∀ n, MeasurableSet {z : X × Sing | z.2 ∈ A n z.1})
    (cov : ∀ x s, (s = a ∨ s = b ∨ s = c ∨ s = d) →
      ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x)
    (inc : ∀ x, o ∈ paths x → ∃ m, ∀ n ≥ m, pole ∈ A n x) :
    Weiss.Hyperfinite (fun x y : X => ∃ g : Γ, g • x = y) :=
  G53.finite_ray_criterion action A fin mb cov inc

example (U : Set X) (mb : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (ct : ∀ x ∈ U, (paths x).Countable) :
    Weiss.Hyperfinite (fun x y => x = y ∨ (x ∈ U ∧ y ∈ U ∧ ∃ g : Γ, g • x = y)) :=
  G53.countable_paths_on action U mb inv ct

#print axioms G53.appendix_A_5_3
#print axioms G53.appendix_A_5_3_complete
#print axioms G53.appendix_A_5_3_on
#print axioms G53.scattered_layers
#print axioms G53.countable_paths
#print axioms G53.finite_ray_criterion
#print axioms G53.restricted_criterion
#print axioms G53.path_section_bound
#print axioms G53.cover_selection
#print axioms G53.scatter_cover
#print axioms G53.endpoints_finite
#print axioms G53.singular_iff
#print axioms G53.free_not_scattered
