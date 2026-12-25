module
public import IU1183Slide
public import IU1183NearShrink
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type w} [MetricSpace X]


def LowControl (p : Y → X) (E : Type v) [NormedAddCommGroup E] : Prop :=
  let A := Y × MetricCone E
  ∀ R : Set (A × A), (∀ z, R ∈ 𝓝 (z,z)) →
    ∃ (T : A ≃ₜ A) (a : Y → ℝ) (D : Set (X × X)),
      (∀ z, p (T z).1 = p z.1) ∧ Continuous a ∧ (∀ y, 0 < a y) ∧ (∀ y, a y ≤ 1) ∧
      (∀ x, D ∈ 𝓝 (x,x)) ∧
      ∀ x : X, ∃ U ∈ 𝓝 x, ∀ z w : A, ∀ s ∈ U, ∀ t ∈ U, (s,p z.1) ∈ D → (t,p w.1) ∈ D →
        z.2.val.1 ≤ a z.1 → w.2.val.1 ≤ a w.1 → (T z,T w) ∈ R

def UpperControl (p : Y → X) (E : Type v) [NormedAddCommGroup E] : Prop :=
  let A := Y × MetricCone E
  ∀ D : Set (X × X), (∀ x, D ∈ 𝓝 (x,x)) →
    ∃ (F : A → A) (K : Set X) (r : A → X), NearHomeo F ∧ RimOver r K ∧
      (∀ z, r (F z) = p z.1) ∧ (∀ z, (p z.1,p (F z).1) ∈ D)

end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

