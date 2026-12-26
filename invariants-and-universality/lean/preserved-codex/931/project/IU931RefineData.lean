import IU931Forward

/-! The two inputs prior to the refinements in Grebík §7. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set
open JPCube (Cantor)

universe u w

/-- Countable Borel covers by chain-independent sets, with the jump
scale allowed to vary over the cover and with the endpoint scale. -/
def PropertyIC (G : Type w) [Group G] [MetricSpace G]
    (X : Type u) [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ i, ∃ (A : ℕ → Set X) (m : ℕ → ℕ), (∀ j, MeasurableSet (A j)) ∧
    (∀ x, ∃ j, x ∈ A j) ∧ ∀ j, HIndependent G i (m j) (A j)

/-- An indexed G₀ homomorphism, with one distinguished word of length n
at stage n, dense in each label. Only the specified edges are required. -/
def IndexedGZero (G : Type w) [Group G] [MetricSpace G]
    (X : Type u) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ (k f : ℕ → ℕ) (s : ℕ → Cantor) (φ : Cantor → X), Continuous φ ∧
    (∀ (i a : ℕ) (x : Cantor), ∃ n ≥ a, k n = i ∧ ∀ j < a, s n j = x j) ∧
    ∀ (n : ℕ) (x y : Cantor), (∀ j < n, x j = s n j) → x n = false →
      y n = true → (∀ j, j ≠ n → x j = y j) →
        move (delta G (k n)) (φ x) (φ y) ∧ ¬move (delta G (f (k n))) (φ x) (φ y)

theorem HIndependent.mono {G : Type w} [Group G] [MetricSpace G]
    {X : Type u} [MulAction G X] {i m n : ℕ} {A B : Set X}
    (h : HIndependent G i m A) (sub : B ⊆ A) (le : m ≤ n) :
    HIndependent G i n B := by
  intro x y l nd last mem chain
  apply h x y l nd last (fun z hz => sub (mem z hz))
  refine chain.imp ?_
  rintro _ _ ⟨g, hg, e⟩
  exact ⟨g, Metric.ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) le) hg, e⟩

end InvariantsUniversality.ProductsAndOrbit931
