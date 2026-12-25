module
public import IU1183CollapseInputs
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

def SwapData (Y : Type u) [MetricSpace Y] : Prop :=
  ∃ (P : Y → Y → Y → Y) (S : Y → Y → ℝ → Y → Y),
    Continuous (fun p : Y × Y × Y => P p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : Y × Y × ℝ × Y => S p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (∀ x y, P x y x = x) ∧
    (∀ x y z, dist z (P x y z) ≤ dist x y) ∧
    (∀ x y t z, P x y (S x y t z) = P x y z) ∧
    (∀ x y t, Involutive (S x y t)) ∧
    (∀ x y, S x y 1 x = y) ∧
    (∀ x y t z, t ≤ 0 → S x y t z = z) ∧
    ∀ x y t z, dist (S x y t z) z ≤ dist x y

/-- Point motion by jointly continuous involutions, localized to a
prescribed neighborhood of the diagonal, with a switch at level zero. -/
def LocalMotion (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
    ∃ D : Set (Y × Y), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ a : Y → Y, Continuous a → (∀ y, (y,a y) ∈ D) →
        ∃ M : Y → ℝ → Y → Y, Continuous (fun p : Y × ℝ × Y => M p.1 p.2.1 p.2.2) ∧
          (∀ y t, Involutive (M y t)) ∧ (∀ y, M y 1 (a y) = y) ∧
          (∀ y t z, t ≤ 0 → M y t z = z) ∧ ∀ y t z, (z,M y t z) ∈ R
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

