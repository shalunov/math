import IUPrinted15121ActualNativeResidualDirectedUnionsOfSubalgebraImages
import IUPrinted15123ActualNativeLanguageStructureInverseAndHomRead
import Mathlib.ModelTheory.DirectLimit

open scoped FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v

noncomputable section

variable {σ : Signature.{v}} {A : Type u} [aAlg : AlgebraOf σ A]
variable (G : ℕ → Type u) [∀ n, AlgebraOf σ (G n)]
/-- Convert the actual native adjacent Hom maps to stock embeddings of
exactly the same operation language, including its nullary symbols. -/
def actualNativeResidualChainStepOfHom
    (edge : ∀ n, Hom σ (G n) (G (n+1))) (hEdge : ∀ n, Function.Injective (edge n).toFun) :
    ∀ n : ℕ, G n ↪[σ.actualFirstOrderLanguage] G (n+1) :=
  fun n =>
    { toFun := (edge n).toFun
      inj' := hEdge n
      map_fun' := by
        intro k o a
        exact (edge n).preserves o.val (fun i => a (Fin.cast o.property i))
      map_rel' := fun r => Empty.elim r }

variable (step : ∀ n : ℕ, G n ↪[σ.actualFirstOrderLanguage] G (n+1))

local notation "maps" => FirstOrder.Language.DirectedSystem.natLERec step

/-- The stock directed limit in the exact original operations language.
The transition maps are the given actual embeddings, with no enlargement
of the signature or replacement by arbitrary functions. -/
abbrev actualNativeResidualChainCarrier : Type u :=
  FirstOrder.Language.DirectLimit G maps

local notation "Glim" => actualNativeResidualChainCarrier G step

def actualNativeResidualChainAlgebra : AlgebraOf σ Glim :=
  actualAlgebraOfFirstOrderStructure
    (inferInstance : σ.actualFirstOrderLanguage.Structure Glim)

attribute [local instance] actualNativeResidualChainAlgebra
attribute [local instance high] FirstOrder.Language.DirectLimit.instStructureDirectLimit

def actualNativeResidualChainInclusion (i : ℕ) :
    @Hom σ (G i) Glim (inferInstance : AlgebraOf σ (G i)) (actualNativeResidualChainAlgebra G step) where
  toFun := FirstOrder.Language.DirectLimit.of σ.actualFirstOrderLanguage ℕ G maps i
  preserves o a :=
    (FirstOrder.Language.DirectLimit.of σ.actualFirstOrderLanguage ℕ G maps i).map_fun'
      ⟨o, rfl⟩ a

theorem actualNativeResidualChainInclusion_injective (i : ℕ) :
    Function.Injective (actualNativeResidualChainInclusion G step i).toFun :=
  (FirstOrder.Language.DirectLimit.of σ.actualFirstOrderLanguage ℕ G maps i).injective

theorem actualNativeResidualChainInclusion_coherent {i j : ℕ} (h : i ≤ j) (x : G i) :
    (actualNativeResidualChainInclusion G step j).toFun (maps i j h x) =
      (actualNativeResidualChainInclusion G step i).toFun x :=
  FirstOrder.Language.DirectLimit.of_f (f := maps) (hij := h)

theorem actualNativeResidualChainInclusion_step_coherent (i : ℕ) (x : G i) :
    (actualNativeResidualChainInclusion G step (i+1)).toFun (step i x) =
      (actualNativeResidualChainInclusion G step i).toFun x := by
  have hStep : maps i (i+1) (Nat.le_succ i) x = step i x := by
    simp only [FirstOrder.Language.DirectedSystem.coe_natLERec, Nat.leRecOn_succ']
  exact (congrArg (actualNativeResidualChainInclusion G step (i+1)).toFun hStep.symm).trans
    (actualNativeResidualChainInclusion_coherent G step (Nat.le_succ i) x)

theorem actualNativeResidualChainInclusion_cover (x : Glim) :
    ∃ i, x ∈ Set.range (actualNativeResidualChainInclusion G step i).toFun := by
  obtain ⟨i, z, hz⟩ := FirstOrder.Language.DirectLimit.exists_of (f := maps) x
  exact ⟨i, ⟨z, hz⟩⟩

/-- The genuine increasing-chain carrier belongs to the original native
residual class. Neither elementary embeddings nor existential closure
are assumed in this directed-limit construction. -/
theorem actualNativeResidual_increasing_chain_limit [Finite A] [Nonempty A]
    (hStage : ∀ n, IsResidualOf σ A (G n)) :
    @IsResidualOf σ A Glim aAlg (actualNativeResidualChainAlgebra G step) := by
  letI : AlgebraOf σ Glim := actualNativeResidualChainAlgebra G step
  refine actualResidualOf_directed_union_of_images G (actualNativeResidualChainInclusion G step)
    (actualNativeResidualChainInclusion_injective G step) ?_
    (actualNativeResidualChainInclusion_cover G step) hStage
  intro i j
  refine ⟨max i j, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨maps i (max i j) (le_max_left i j) x, actualNativeResidualChainInclusion_coherent G step _ x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨maps j (max i j) (le_max_right i j) x, actualNativeResidualChainInclusion_coherent G step _ x⟩

#print axioms actualNativeResidualChainInclusion_step_coherent
#print axioms actualNativeResidual_increasing_chain_limit

end
end InvariantsUniversality.ResidualDetector
