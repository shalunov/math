import Lipecki.Question
open InvariantsUniversality.MeasureGeometry.Lipecki
open InvariantsUniversality.MeasureGeometry.ExtremeProducts

variable {I J : Type*} (X : I → Type*) (Y : J → Type*)
  [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
  [∀ j, TopologicalSpace (Y j)] [∀ j, CompactSpace (Y j)] [∀ j, T2Space (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)] [∀ j, Nonempty (Y j)]

-- Ordinary subtype topology from the normed continuous dual.
theorem norm_client
    (T : (∀ i, radon (X i)) ≃ₜ (∀ j, radon (Y j)))
    (h : IsAffineTupleEquiv (fun _ => radon_convex) T.toEquiv) :
    ∃ (σ : {i // Nontrivial (X i)} ≃ {j // Nontrivial (Y j)})
      (g : ∀ i : {i // Nontrivial (X i)}, radon (X i.val) ≃ₜ radon (Y (σ i).val)),
      (∀ i x, g i (x i.val) = T x (σ i).val) ∧
      (∀ i (u v : radon (X i.val)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1),
        (g i ⟨a • u.val + b • v.val, radon_convex u.property v.property ha hb hab⟩).val =
          a • (g i u).val + b • (g i v).val) :=
  lipecki_14_7 X Y .norm T h

-- Weak topology pulled back along the inclusion into the weak space of C(K)*.
theorem banach_weak_client :
    let _ := fun i => TopologicalSpace.induced
      (fun m : radon (X i) => toWeakSpace ℝ (C(X i, ℝ) →L[ℝ] ℝ) m.val) inferInstance
    let _ := fun j => TopologicalSpace.induced
      (fun m : radon (Y j) => toWeakSpace ℝ (C(Y j, ℝ) →L[ℝ] ℝ) m.val) inferInstance
    ∀ T : (∀ i, radon (X i)) ≃ₜ (∀ j, radon (Y j)),
      IsAffineTupleEquiv (fun _ => radon_convex) T.toEquiv →
      ∃ (σ : {i // Nontrivial (X i)} ≃ {j // Nontrivial (Y j)})
        (g : ∀ i : {i // Nontrivial (X i)}, radon (X i.val) ≃ₜ radon (Y (σ i).val)),
        (∀ i x, g i (x i.val) = T x (σ i).val) ∧
        (∀ i (u v : radon (X i.val)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1),
          (g i ⟨a • u.val + b • v.val, radon_convex u.property v.property ha hb hab⟩).val =
            a • (g i u).val + b • (g i v).val) :=
  lipecki_14_7 X Y .banachWeak

#check norm_client
#check banach_weak_client
#print axioms norm_client
#print axioms banach_weak_client
