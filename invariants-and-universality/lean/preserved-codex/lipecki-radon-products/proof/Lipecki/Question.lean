import Lipecki.Products

open Set MeasureTheory
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
noncomputable section
namespace InvariantsUniversality.MeasureGeometry.Lipecki

inductive Geometry
  | norm
  | banachWeak

/-- For the weak case we use the **weak space of the normed dual**.
Its functionals run through the continuous bidual. -/
@[instance_reducible] def factorTopology (geometry : Geometry) (Z : Type*) [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] : TopologicalSpace (radon Z) :=
  match geometry with
  | .norm => TopologicalSpace.induced (fun m : radon Z => m.val) inferInstance
  | .banachWeak => TopologicalSpace.induced
      (fun m : radon Z => toWeakSpace ℝ (Ambient Z) m.val) inferInstance

variable {I J : Type*} (X : I → Type*) (Y : J → Type*)
  [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
  [∀ j, TopologicalSpace (Y j)] [∀ j, CompactSpace (Y j)] [∀ j, T2Space (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)] [∀ j, Nonempty (Y j)]

/-- Lipecki (2013), question after Theorem 14.7, p. 53, as answered at
`geo:q:products`. For either product topology, the given affine homeomorphism
matches precisely the nontrivial factors and acts on them by affine homeomorphisms. -/
theorem lipecki_14_7 (geometry : Geometry) :
    let _ := fun i => factorTopology geometry (X i)
    let _ := fun j => factorTopology geometry (Y j)
    ∀ T : (∀ i, radon (X i)) ≃ₜ (∀ j, radon (Y j)),
      IsAffineTupleEquiv (fun _ => radon_convex) T.toEquiv →
      ∃ (σ : Active X ≃ Active Y) (g : ∀ i : Active X, radon (X i.val) ≃ₜ radon (Y (σ i).val)),
        (∀ i x, g i (x i.val) = T x (σ i).val) ∧
        (∀ i (u v : radon (X i.val)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1),
          (g i ⟨a • u.val + b • v.val, radon_convex u.property v.property ha hb hab⟩).val =
            a • (g i u).val + b • (g i v).val) := by
  intro τ υ T hT
  obtain ⟨σ,f,coord,aff,homeos⟩ := radon_products X Y T.toEquiv hT
  choose g hg using homeos τ υ T.continuous T.symm.continuous
  have eq (i : Active X) (u : radon (X i.val)) : g i u = f i u :=
    DFunLike.congr_fun (hg i) u
  refine ⟨σ,g,?_,?_⟩
  · intro i x
    rw [eq]
    exact coord i x
  · intro i u v a b ha hb hab
    rw [eq,eq,eq]
    exact aff i u v a b ha hb hab

end InvariantsUniversality.MeasureGeometry.Lipecki
