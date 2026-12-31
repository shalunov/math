import Lipecki.Extremes
import Mathlib.Analysis.LocallyConvex.WeakSpace

open Set Function MeasureTheory
open scoped Classical
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
noncomputable section
namespace InvariantsUniversality.MeasureGeometry.Lipecki

variable {I J : Type*} (X : I → Type*) (Y : J → Type*)
  [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
  [∀ j, TopologicalSpace (Y j)] [∀ j, CompactSpace (Y j)] [∀ j, T2Space (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)] [∀ j, Nonempty (Y j)]

/-- Nontrivial bases give exactly the nontrivial probability factors. -/
abbrev Active := {i : I // Nontrivial (X i)}

theorem active_iff (i : I) : Nontrivial (X i) ↔ Nontrivial (radon (X i)) := by
  refine ⟨fun h => radon_nontrivial,fun h => ?_⟩
  by_contra e
  have := not_nontrivial_iff_subsingleton.mp e
  have := radon_subsingleton (X := X i)
  exact not_nontrivial_iff_subsingleton.mpr this h

def trim : (∀ i, radon (X i)) ≃ (∀ i : Active X, radon (X i.val)) where
  toFun x i := x i.val
  invFun x i := if h : Nontrivial (X i) then x ⟨i,h⟩
    else ⟨_,point_mem (Classical.arbitrary (X i))⟩
  left_inv x := by
    funext i
    dsimp
    split
    · rfl
    · rename_i h
      have := not_nontrivial_iff_subsingleton.mp h
      have := radon_subsingleton (X := X i)
      exact Subsingleton.elim _ _
  right_inv x := by
    funext i
    exact dite_eq_left i.property

theorem trim_inverse (x : ∀ i : Active X, radon (X i.val)) (i : Active X) :
    (trim X).symm x i.val = x i :=
  congrFun ((trim X).apply_symm_apply x) i

theorem trim_mix (x y : ∀ i : Active X, radon (X i.val))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (trim X).symm (fun i => ⟨a • (x i).val + b • (y i).val,
      radon_convex (x i).property (y i).property ha hb hab⟩) =
    (fun i => ⟨a • ((trim X).symm x i).val + b • ((trim X).symm y i).val,
      radon_convex ((trim X).symm x i).property ((trim X).symm y i).property ha hb hab⟩) := by
  apply (trim X).injective
  rw [Equiv.apply_symm_apply]
  funext i
  apply Subtype.ext
  change _ = a • ((trim X).symm x i.val).val + b • ((trim X).symm y i.val).val
  rw [trim_inverse,trim_inverse]

theorem trim_continuous (τ : ∀ i, TopologicalSpace (radon (X i))) :
    let _ := τ
    let _ := fun i : Active X => τ i.val
    Continuous (trim X) ∧ Continuous (trim X).symm := by
  intro τ₁ τ₂
  constructor
  · exact continuous_pi (fun i => continuous_apply i.val)
  · apply continuous_pi
    intro i
    by_cases h : Nontrivial (X i)
    · have e : (fun x => (trim X).symm x i) = (fun x => x ⟨i,h⟩) :=
        funext (fun x => trim_inverse X x ⟨i,h⟩)
      rw [e]
      exact continuous_apply _
    · have := not_nontrivial_iff_subsingleton.mp h
      have := radon_subsingleton (X := X i)
      have e : (fun x => (trim X).symm x i) =
          (fun _ => (⟨_,point_mem (Classical.arbitrary (X i))⟩ : radon (X i))) :=
        funext (fun _ => Subsingleton.elim _ _)
      rw [e]
      exact continuous_const

/-- The underlying factor permutation is determined without topological hypotheses.
The same factor maps are homeomorphisms for every choice of factor topologies
making the original map a homeomorphism. Singletons can occur on either side. -/
theorem radon_products
    (T : (∀ i, radon (X i)) ≃ (∀ j, radon (Y j)))
    (hT : IsAffineTupleEquiv (fun _ => radon_convex) T) :
    ∃ (σ : Active X ≃ Active Y) (f : ∀ i : Active X, radon (X i.val) ≃ radon (Y (σ i).val)),
      (∀ i x, f i (x i.val) = T x (σ i).val) ∧
      (∀ i (u v : radon (X i.val)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1),
        (f i ⟨a • u.val + b • v.val, radon_convex u.property v.property ha hb hab⟩).val =
          a • (f i u).val + b • (f i v).val) ∧
      (∀ (τ : ∀ i, TopologicalSpace (radon (X i))) (υ : ∀ j, TopologicalSpace (radon (Y j))),
        let _ := τ
        let _ := υ
        Continuous T → Continuous T.symm →
          ∀ i, ∃ g : radon (X i.val) ≃ₜ radon (Y (σ i).val), g.toEquiv = f i) := by
  let S := (trim X).symm.trans (T.trans (trim Y))
  have hS : IsAffineTupleEquiv (fun _ => radon_convex) S := by
    intro x y a b ha hb hab j
    simp only [S,Equiv.trans_apply,trim_mix X x y a b ha hb hab]
    exact hT _ _ a b ha hb hab j.val
  have hx (i : Active X) : ExtremePairConditions (radon (X i.val)) := by
    have := i.property
    exact radon_conditions
  have hy (j : Active Y) : ExtremePairConditions (radon (Y j.val)) := by
    have := j.property
    exact radon_conditions
  obtain ⟨σ,f,hf,ha,hc⟩ := printed_extreme_product_reconstruction
    (fun _ => radon_convex) (fun _ => radon_convex) hx hy
    (fun _ => extreme_exists) (fun _ => extreme_exists)
    (fun i => (active_iff X i.val).mp i.property)
    (fun j => (active_iff Y j.val).mp j.property) S hS
  have coord (i : Active X) (x : ∀ i, radon (X i)) : f i (x i.val) = T x (σ i).val := by
    have h := hf i (trim X x)
    simp only [S,Equiv.trans_apply,Equiv.symm_apply_apply] at h
    exact h
  refine ⟨σ,f,coord,ha,?_⟩
  intro τ υ τ₁ υ₁ hT₁ hT₂
  have cx := trim_continuous X τ
  have cy := trim_continuous Y υ
  exact hc (fun i => τ i.val) (fun j => υ j.val)
    (cy.1.comp (hT₁.comp cx.2)) (cx.1.comp (hT₂.comp cy.2))

end InvariantsUniversality.MeasureGeometry.Lipecki
