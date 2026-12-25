module
public import IU1183Motion
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

/-- Bing's condition with open control in the target. The second condition
is on inverse images of neighborhoods, also for a nonproper collapse. -/
def Shrinks {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (p : A → B) : Prop :=
  ∀ R : Set (A × A), (∀ a, R ∈ 𝓝 (a,a)) →
  ∀ S : Set (B × B), (∀ b, S ∈ 𝓝 (b,b)) →
  ∃ f : A ≃ₜ A, (∀ a, (p a,p (f a)) ∈ S) ∧
    ∀ b, ∃ V ∈ 𝓝 b, ∀ x y, p x ∈ V → p y ∈ V → (f x,f y) ∈ R
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

