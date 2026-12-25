import IUPrinted15121ActualMaximalCompatiblePrimitiveSuccessor
import IUPrinted15121ActualNativeIncreasingChainFiniteTuplePlacement
import IUPrinted15121ActualPrimitiveClosedModelsSatisfyBurrisScheme

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

structure ActualResidualStage (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] where
  Carrier : Type u
  [algebra : AlgebraOf σ Carrier]
  [inhabitedCarrier : Nonempty Carrier]
  residual : IsResidualOf σ A Carrier

attribute [instance] ActualResidualStage.algebra ActualResidualStage.inhabitedCarrier

structure ActualPrimitiveNextStage {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]
    (S : ActualResidualStage σ A) where
  target : ActualResidualStage σ A
  edge : Hom σ S.Carrier target.Carrier
  edge_injective : Function.Injective edge.toFun
  realizesRemaining : ActualPrimitiveSuccessorProperty (A := A) edge

variable {σ : Signature.{v}} {A G : Type u}
  [AlgebraOf σ A] [AlgebraOf σ G] [Finite σ.Op] [Finite A] [Nonempty A]

def actualChoosePrimitiveNextStage (S : ActualResidualStage σ A) :
    ActualPrimitiveNextStage S :=
  Classical.choice (show Nonempty (ActualPrimitiveNextStage S) from by
    obtain ⟨H,iH,hH,j,hj,hNext⟩ := actual_primitive_successor S.residual
    let T : ActualResidualStage σ A := ActualResidualStage.mk H (algebra := iH) (inhabitedCarrier := Nonempty.map j.toFun inferInstance) hH
    exact ⟨⟨T,j,hj,hNext⟩⟩)

private def residualTower [Nonempty G] (hG : IsResidualOf σ A G) : ℕ → ActualResidualStage σ A :=
  Nat.rec (motive := fun _ => ActualResidualStage σ A) (ActualResidualStage.mk G hG)
    (fun _ X => (actualChoosePrimitiveNextStage X).target)

/-- The actual original residual algebra embeds into a primitive-closed
residual algebra via the native increasing limit, with its given
operation interpretations. Each finite tuple is placed in one stage. -/
theorem actual_residual_has_primitive_closed_enlargement [Nonempty G]
    (hG : IsResidualOf σ A G) :
    ∃ (H : Type u) (iH : AlgebraOf σ H),
      let _ : AlgebraOf σ H := iH
      IsResidualOf σ A H ∧ ActualPrimitiveClosed σ A H ∧
        ∃ j : Hom σ G H, Function.Injective j.toFun := by
  let S := residualTower hG
  let stage (n : ℕ) := (S n).Carrier
  let _ : ∀ n, AlgebraOf σ (stage n) := fun n => (S n).algebra
  let edge (n : ℕ) : Hom σ (stage n) (stage (n+1)) :=
    (actualChoosePrimitiveNextStage (S n)).edge
  have hEdge (n : ℕ) : Function.Injective (edge n).toFun :=
    (actualChoosePrimitiveNextStage (S n)).edge_injective
  let step := actualNativeResidualChainStepOfHom stage edge hEdge
  let I := actualNativeResidualChainCarrier stage step
  let iI : AlgebraOf σ I := actualNativeResidualChainAlgebra stage step
  let _ : AlgebraOf σ I := iI
  let incl (n : ℕ) : Hom σ (stage n) I := actualNativeResidualChainInclusion stage step n
  have hIncl (n : ℕ) : Function.Injective (incl n).toFun :=
    actualNativeResidualChainInclusion_injective stage step n
  have hI : IsResidualOf σ A I :=
    actualNativeResidual_increasing_chain_limit stage step (fun n => (S n).residual)
  refine ⟨I,iI,hI,?_,incl 0,hIncl 0⟩
  intro n m φ a hExt
  obtain ⟨i,x,_,hNext⟩ := actualNativeResidualChainInclusion_finite_tuple_with_next stage step a
  have hSame : (incl (i+1)).toFun ∘ ((edge i).toFun ∘ x) = a := hNext
  have hAt : φ.CanRealizeInResidualExtension (A := A) ((edge i).toFun ∘ x) := by
    obtain ⟨K,iK,hK,f,b,hf,hb⟩ := hExt
    let _ : AlgebraOf σ K := iK
    refine ⟨K,iK,hK,BooleanPower.compose f (incl (i+1)),b,hf.comp (hIncl (i+1)),?_⟩
    change φ.realizesAt (f.toFun ∘ ((incl (i+1)).toFun ∘ ((edge i).toFun ∘ x))) b
    rw [hSame]
    exact hb
  obtain ⟨b,hb⟩ := (actualChoosePrimitiveNextStage (S i)).realizesRemaining φ x hAt
  refine ⟨(incl (i+1)).toFun ∘ b, ?_⟩
  rw [← hSame]
  exact (φ.realizesAt_iff_of_injective_hom (incl (i+1)) (hIncl (i+1)) _ b).2 hb

/-- Cofinality of the actual Burris scheme in the same native residual
class. This produces a model, not only a truth transfer conditional on
having a model of the desired companion. -/
theorem actual_companion_cofinal_hom [Nonempty G]
    (hG : IsResidualOf σ A G) :
    ∃ (H : Type u) (iH : AlgebraOf σ H),
      let _ : AlgebraOf σ H := iH
      IsResidualOf σ A H ∧ H ⊨ ActualCompanion.theory σ A ∧
        ∃ j : Hom σ G H, Function.Injective j.toFun := by
  obtain ⟨H,iH,hH,hClosed,j,hj⟩ := actual_residual_has_primitive_closed_enlargement hG
  let _ : AlgebraOf σ H := iH
  exact ⟨H,iH,hH,
    (ActualCompanion.actual_scheme_models_iff_residual_primitive_closed (A := A) (G := H)).2
      ⟨hH,hClosed⟩,j,hj⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_residual_has_primitive_closed_enlargement
#print axioms InvariantsUniversality.ResidualDetector.actual_companion_cofinal_hom
