import G53Theorem
import G53Bound
import G53Free

/-! The public statement of Edition XII A.5.3, with explicit witnesses.
The combined entry point includes the finite-ray criterion, the quantitative
calculation, the scope guard and the restricted forms of the theorem. -/
noncomputable section
namespace G53
open Set Weiss

universe u
variable {X : Type u} [MeasurableSpace X]

def Exhausts (E : X → X → Prop) : Prop :=
  ∃ F : ℕ → X → X → Prop,
    (∀ n, Equivalence (F n)) ∧
    (∀ n, MeasurableSet {z : X × X | F n z.1 z.2}) ∧
    (∀ n x, {y | F n x y}.Finite) ∧
    (∀ n x y, F n x y → E x y) ∧
    (∀ n m, n ≤ m → ∀ x y, F n x y → F m x y) ∧
    (∀ x y, E x y ↔ ∃ n, F n x y) ∧
    (∀ x y, E x y ↔ ∃ n, ∀ m ≥ n, F m x y)

theorem exhaustion {E : X → X → Prop} (h : Hyperfinite E) : Exhausts E := by
  obtain ⟨F,hF,mono,e⟩ := h.monotone_witness
  refine ⟨F,fun n => (hF n).equiv,fun n => (hF n).borel,fun n => (hF n).finite,
    fun n x y t => (e x y).mpr ⟨n,t⟩,mono,e,?_⟩
  intro x y
  rw [e]
  exact ⟨fun ⟨n,t⟩ => ⟨n,fun m le => mono n m le x y t⟩,
    fun ⟨n,t⟩ => ⟨n,t n le_rfl⟩⟩

variable [StandardBorelSpace X] [MulAction Γ X]

/-- The main numbered assertion with literal orbit pairs and all the quantifiers. -/
theorem appendix_A_5_3 (act : ∀ g : Γ, Measurable (fun x : X => g • x))
    (h : ∀ x : X, Scattered (paths x ∩ singular)) :
    ∃ F : ℕ → X → X → Prop,
      (∀ n, Equivalence (F n)) ∧
      (∀ n, MeasurableSet {z : X × X | F n z.1 z.2}) ∧
      (∀ n x, {y | F n x y}.Finite) ∧
      (∀ n x y, F n x y → ∃ g : Γ, g • x = y) ∧
      (∀ n m, n ≤ m → ∀ x y, F n x y → F m x y) ∧
      (∀ x y, (∃ g : Γ, g • x = y) ↔ ∃ n, F n x y) ∧
      (∀ x y, (∃ g : Γ, g • x = y) ↔ ∃ n, ∀ m ≥ n, F m x y) :=
  exhaustion (scattered_singular_rays act h)

/-- A.5.3 on U. Off U all equivalence classes are singletons. -/
theorem appendix_A_5_3_on (act : BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U) :
    ((∀ x ∈ U, Scattered (paths x ∩ singular)) → Exhausts (On (Orbit Γ) U)) ∧
    ((∀ x ∈ U, (paths x).Countable) → Exhausts (On (Orbit Γ) U)) ∧
    (ScatteredCover U → Exhausts (On (Orbit Γ) U)) ∧
    (∀ A : ℕ → X → Set Sing, (∀ n x, x ∈ U → (A n x).Finite) →
      (∀ n, MeasurableSet {z : X × Sing | z.1 ∈ U ∧ z.2 ∈ A n z.1}) →
      (∀ x ∈ U, ∀ s, Gen s → ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x) →
      (∀ x ∈ U, pole ∈ P x → ∃ m, ∀ n ≥ m, pole ∈ A n x) →
      Exhausts (On (Orbit Γ) U)) :=
  ⟨fun h => exhaustion (scattered_on act U mbU inv h),
   fun h => exhaustion (countable_paths_on act U mbU inv h),
   fun h => exhaustion (layers_on act U mbU inv h),
   fun A f b t o => exhaustion (restricted_criterion act U mbU inv A f b t o)⟩

/-- One kernel root for the complete theorem and its supporting criterion. -/
theorem appendix_A_5_3_complete (act : BorelAction Γ X) :
    ((∀ x : X, Scattered (paths x ∩ singular)) → Exhausts (Orbit Γ : X → X → Prop)) ∧
    ((∀ x : X, (paths x).Countable) → Exhausts (Orbit Γ : X → X → Prop)) ∧
    (∀ R : ℕ → X → Set Sing,
      (∀ j, MeasurableSet {z : X × Sing | z.2 ∈ R j z.1}) →
      (∀ j s, Gen s → ∀ x, R j (s • x) = shift s '' R j x) →
      (∀ j x, ScatteredSing (R j x)) → (∀ x, P x ⊆ ⋃ j, R j x) →
      Exhausts (Orbit Γ : X → X → Prop)) ∧
    (∀ A : ℕ → X → Set Sing, (∀ n x, (A n x).Finite) →
      (∀ n, MeasurableSet {z : X × Sing | z.2 ∈ A n z.1}) →
      (∀ x s, Gen s → ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x) →
      (∀ x, pole ∈ P x → ∃ m, ∀ n ≥ m, pole ∈ A n x) →
      Exhausts (Orbit Γ : X → X → Prop)) ∧
    (∀ U : Set X, MeasurableSet U → (∀ (g : Γ) x, x ∈ U → g • x ∈ U) →
      ((∀ x ∈ U, Scattered (paths x ∩ singular)) → Exhausts (On (Orbit Γ) U)) ∧
      ((∀ x ∈ U, (paths x).Countable) → Exhausts (On (Orbit Γ) U)) ∧
      (ScatteredCover U → Exhausts (On (Orbit Γ) U)) ∧
      (∀ A : ℕ → X → Set Sing, (∀ n x, x ∈ U → (A n x).Finite) →
        (∀ n, MeasurableSet {z : X × Sing | z.1 ∈ U ∧ z.2 ∈ A n z.1}) →
        (∀ x ∈ U, ∀ s, Gen s → ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x) →
        (∀ x ∈ U, pole ∈ P x → ∃ m, ∀ n ≥ m, pole ∈ A n x) →
        Exhausts (On (Orbit Γ) U))) ∧
    (∀ A : X → Set Sing, ∀ m x, (A x).Finite → ∀ v : Node, v.length = m →
      active x v →
      ((fun g : Γ => sec g v) '' {g | Path (permit A m) x g}).Finite ∧
      ((fun g : Γ => sec g v) '' {g | Path (permit A m) x g}).ncard ≤
        2 * 4 ^ (A x ∩ {p : Sing | pref p.val v.length = v}).ncard) ∧
    (∀ x : X, ∀ v : Node, active x v ↔
      active x (v ++ [false]) ∨ active x (v ++ [true])) ∧
    (∀ v : Node, Nonempty (Kv v ≃* K)) ∧
    singular.Countable ∧ (∀ p : Ray, p ∈ singular ↔ ∃ n, ∀ i ≥ n, p i = true) ∧
    ((∀ x : X, Function.Injective fun g : Γ => g • x) →
       ∀ x : X, ¬ Scattered (paths x ∩ singular)) :=
  ⟨appendix_A_5_3 act,fun h => exhaustion (countable_paths act h),
   fun R mb cov sc incl => exhaustion (scattered_layers act R mb cov sc incl),
   fun A f mb cov inc => exhaustion (finite_ray_criterion act A f mb cov inc),
   appendix_A_5_3_on act,fun _ _ _ f _ len av => path_section_bound f len av,
   active_children,fun v => ⟨rigidEquiv v⟩,singular_countable,singular_iff,free_not_scattered⟩

end G53
