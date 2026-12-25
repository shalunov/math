import IUPrinted15121ActualJointPrimitiveExtensionByOriginalNamedDiagramCompactness
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

open Set

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G : Type u} [AlgebraOf σ A] [AlgebraOf σ G]

/-- For one actual embedding into the next stage, all primitive
requests with old parameters that remain possible over that next
stage have already been realized there. Requests that were individually
possible before the step are not required to coexist. -/
def ActualPrimitiveSuccessorProperty {H : Type u} [AlgebraOf σ H]
    (j : Hom σ G H) : Prop :=
  ∀ {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m) (a : Fin n → G),
    φ.CanRealizeInResidualExtension (A := A) (j.toFun ∘ a) →
      ∃ b : Fin m → H, φ.realizesAt (j.toFun ∘ a) b

theorem actual_primitive_successor [Finite σ.Op] [Finite A] [Nonempty A] [Nonempty G]
    (hG : IsResidualOf σ A G) :
    ∃ (H : Type u) (iH : AlgebraOf σ H),
      let _ : AlgebraOf σ H := iH
      IsResidualOf σ A H ∧ ∃ j : Hom σ G H, Function.Injective j.toFun ∧
        ActualPrimitiveSuccessorProperty (A := A) j := by
  classical
  let C : Set (Set (ActualPrimitiveDemand σ G)) :=
    {S | ActualJointPrimitiveExtension (A := A) S}
  let ident : Hom σ G G := ⟨id,fun _ _ => rfl⟩
  have hEmpty : (∅ : Set (ActualPrimitiveDemand σ G)) ∈ C :=
    ⟨G,inferInstance,hG,ident,Function.injective_id,fun _ h => h.elim⟩
  have hUpper : ∀ c ⊆ C, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hChain hne
    refine ⟨⋃₀ c,?_,fun _ hs => Set.subset_sUnion_of_mem hs⟩
    apply actualJointPrimitiveExtension_of_finite
    intro F hF hFc
    obtain ⟨s,hs,hFs⟩ := hChain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hF hFc
    obtain ⟨H,iH,hH,j,hj,hAll⟩ := hc hs
    exact ⟨H,iH,hH,j,hj,fun q hq => hAll q (hFs hq)⟩
  obtain ⟨S,_,hMax⟩ := zorn_subset_nonempty C hUpper ∅ hEmpty
  have hS : ActualJointPrimitiveExtension (A := A) S := hMax.prop
  obtain ⟨H,iH,hH,j,hj,hAll⟩ := hS
  let _ : AlgebraOf σ H := iH
  refine ⟨H,iH,hH,j,hj,?_⟩
  intro n m φ a hExt
  obtain ⟨K,iK,hK,e,b,he,hb⟩ := hExt
  let _ : AlgebraOf σ K := iK
  let q : ActualPrimitiveDemand σ G := ⟨n,m,φ,a⟩
  have hAdd : insert q S ∈ C := by
    refine ⟨K,iK,hK,BooleanPower.compose e j,he.comp hj,?_⟩
    intro r hr
    rcases Set.mem_insert_iff.1 hr with rfl | hr
    · exact ⟨b,hb⟩
    · exact r.realizedAlong_comp j e he (hAll r hr)
  have hEq : insert q S = S := hMax.eq_of_superset hAdd (Set.subset_insert q S)
  exact hAll q (hEq ▸ Set.mem_insert q S)

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_primitive_successor
