module
public import IU1183ShrinkDef
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

/-- The shrinking condition with the moving homeomorphism fixed on T. -/
def ShrinksFix {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (p : A → B) (T : Set A) : Prop :=
  ∀ R : Set (A × A), (∀ a, R ∈ 𝓝 (a,a)) →
  ∀ S : Set (B × B), (∀ b, S ∈ 𝓝 (b,b)) →
  ∃ f : A ≃ₜ A, Set.EqOn f id T ∧ (∀ a, (p a,p (f a)) ∈ S) ∧
    ∀ b, ∃ V ∈ 𝓝 b, ∀ x y, p x ∈ V → p y ∈ V → (f x,f y) ∈ R

theorem ShrinksFix.shrinks {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    {p : A → B} {T : Set A} (h : ShrinksFix p T) : Shrinks p := by
  intro R hR S hS
  obtain ⟨f,_,hf⟩ := h R hR S hS
  exact ⟨f,hf⟩

#print axioms ShrinksFix.shrinks
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

