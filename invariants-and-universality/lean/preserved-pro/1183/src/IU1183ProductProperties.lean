module
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open Set Function Topology TopologicalSpace
universe v u i w

/-- Extension across closed subspaces of metric spaces in universe `v`.
The domain universe and target universe are independent. -/
def MetricExtensor (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ {D : Type v} [MetricSpace D] {A : Set D}, IsClosed A → ∀ f : A → Y,
    Continuous f → ∃ g : D → Y, Continuous g ∧ ∀ a : A, g a = f a

/-- A closed embedding in a metric space has a continuous left inverse.
Composing this inverse with the embedding retracts onto the embedded copy. -/
theorem MetricExtensor.retraction {Y : Type u} [TopologicalSpace Y] (hy : MetricExtensor.{v,u} Y)
    {D : Type v} [MetricSpace D] {j : Y → D} (hj : IsClosedEmbedding j) :
    ∃ r : D → Y, Continuous r ∧ LeftInverse r j := by
  classical
  let q (z : range j) : Y := z.2.choose
  have he (z : range j) : j (q z) = z.val := z.2.choose_spec
  have hq : Continuous q := by
    rw [hj.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun z => (he z).symm
  obtain ⟨r,hr,e⟩ := hy hj.isClosed_range q hq
  refine ⟨r,hr,?_⟩
  intro y
  let z : range j := ⟨j y,mem_range_self y⟩
  exact (e z).trans (hj.isEmbedding.injective (he z))

theorem MetricExtensor.product {I : Type i} (Y : I → Type u) [∀ a, TopologicalSpace (Y a)]
    (h : ∀ a, MetricExtensor.{v,u} (Y a)) : MetricExtensor.{v,max i u} (∀ a, Y a) := by
  intro D _ A hA f hf
  choose g hg he using fun a => h a hA (fun x => f x a) ((continuous_apply a).comp hf)
  exact ⟨fun z a => g a z,continuous_pi hg,fun x => funext fun a => he a x⟩

theorem MetricExtensor.of_homeomorph {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (h : MetricExtensor.{v,u} X) (e : X ≃ₜ Y) :
    MetricExtensor.{v,w} Y := by
  intro D _ A hA f hf
  obtain ⟨g,hg,he⟩ := h hA (e.symm ∘ f) (e.symm.continuous.comp hf)
  refine ⟨e ∘ g,e.continuous.comp hg,?_⟩
  intro a
  rw [comp_apply,he,comp_apply,e.apply_symm_apply]

/-- The two orders of forming the product with the countable power agree
by the coordinate permutation. -/
def power_permutation {I : Type i} (Y : I → Type u) [∀ a, TopologicalSpace (Y a)] :
    (∀ a, ℕ → Y a) ≃ₜ (ℕ → ∀ a, Y a) where
  toFun f n a := f a n
  invFun f a n := f n a
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun n => continuous_pi fun a =>
    (continuous_apply n).comp (continuous_apply a)
  continuous_invFun := continuous_pi fun a => continuous_pi fun n =>
    (continuous_apply a).comp (continuous_apply n)

/-- Topological properties used before the Hilbert recognition step. -/
def HilbertCriteria (Y : Type u) [TopologicalSpace Y] : Prop :=
  Nonempty Y ∧ IsCompletelyMetrizableSpace Y ∧ ¬ CompactSpace Y ∧
    MetricExtensor.{v,u} Y ∧ Nonempty (Y ≃ₜ (ℕ → Y))

/-- All five properties pass to nonempty countable products. -/
theorem product_criteria {I : Type i} [Nonempty I] [Countable I] (Y : I → Type u)
    [∀ a, TopologicalSpace (Y a)] (h : ∀ a, HilbertCriteria.{v,u} (Y a)) :
    HilbertCriteria.{v,max i u} (∀ a, Y a) := by
  classical
  let : ∀ a, Nonempty (Y a) := fun a => (h a).1
  let : ∀ a, IsCompletelyMetrizableSpace (Y a) := fun a => (h a).2.1
  refine ⟨⟨fun a => Classical.arbitrary (Y a)⟩,inferInstance,?_,
    MetricExtensor.product Y (fun a => (h a).2.2.2.1),?_⟩
  · intro hc
    let a := Classical.arbitrary I
    exact (h a).2.2.1 (Function.Surjective.compactSpace
      (continuous_apply a) (Function.surjective_eval (β := Y) a))
  · let e (a) := (h a).2.2.2.2.some
    exact ⟨(Homeomorph.piCongrRight e).trans (power_permutation Y)⟩

theorem HilbertCriteria.of_homeomorph {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (h : HilbertCriteria.{v,u} X) (e : X ≃ₜ Y) :
    HilbertCriteria.{v,w} Y := by
  let : IsCompletelyMetrizableSpace X := h.2.1
  refine ⟨h.1.map e,e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace,?_,
    MetricExtensor.of_homeomorph h.2.2.2.1 e,?_⟩
  · intro hc
    exact h.2.2.1 (Function.Surjective.compactSpace e.symm.continuous e.symm.surjective)
  · exact ⟨(e.symm.trans h.2.2.2.2.some).trans (Homeomorph.piCongrRight fun _ => e)⟩

#check MetricExtensor
#check HilbertCriteria
#check product_criteria
#print axioms MetricExtensor.retraction
#print axioms MetricExtensor.product
#print axioms MetricExtensor.of_homeomorph
#print axioms power_permutation
#print axioms product_criteria
#print axioms HilbertCriteria.of_homeomorph
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
