import IUCubicCore
import Mathlib.LinearAlgebra.Contraction

/-!
# The coordinate span in the algebraic tensor product

Identify U ⊗ V* with linear maps V → U, evaluating at the last variable.
This proves faithfulness of the function model, including an identification
of the two spans on exactly the same oriented pairs.
-/

noncomputable section
open scoped TensorProduct

namespace IUCubic

universe u v
variable {K : Type u} [Field K] {V W Z : Type v}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]
  (β : V →ₗ[K] V →ₗ[K] W)

/-- The subspace β*(W*), with its inherited operations as scalar forms. -/
def tensorU : Submodule K (V → V → K) where
  carrier := U β
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨m, rfl⟩
    exact ⟨l + m, rfl⟩
  smul_mem' := by
    rintro r _ ⟨l, rfl⟩
    exact ⟨r • l, rfl⟩

/-- The pure tensor (a ∧ b) ⊗ c, requiring the indicated pair in U. -/
def wedgeTensor {a b : Module.Dual K V} (h : wedge a b ∈ U β) (c : Module.Dual K V) :
    (tensorU β) ⊗[K] Module.Dual K V :=
  (⟨wedge a b, h⟩ : tensorU β) ⊗ₜ[K] c

inductive TensorGen : (tensorU β) ⊗[K] Module.Dual K V → Prop
  | left {a b : Module.Dual K V} (h : wedge a b ∈ U β) : TensorGen (wedgeTensor β h a)
  | right {a b : Module.Dual K V} (h : wedge a b ∈ U β) : TensorGen (wedgeTensor β h b)
  | diff {a b c : Module.Dual K V} (h : wedge a b ∈ U β) (g : wedge b c ∈ U β) :
      TensorGen (wedgeTensor β h c - wedgeTensor β g a)

/-- The printed span as a subspace of the algebraic tensor product. -/
def tensorJ : Submodule K ((tensorU β) ⊗[K] Module.Dual K V) :=
  Submodule.span K {d | TensorGen β d}

variable [FiniteDimensional K V]

def tensorEquiv : (tensorU β) ⊗[K] Module.Dual K V ≃ₗ[K] V →ₗ[K] tensorU β :=
  TensorProduct.comm K _ _ ≪≫ₗ dualTensorHomEquiv K V (tensorU β)

def tensorEval : (tensorU β) ⊗[K] Module.Dual K V →ₗ[K] V → V → V → K where
  toFun d x y t := (tensorEquiv β d t).val x y
  map_add' := by
    intro d e
    funext x y t
    rw [map_add]
    rfl
  map_smul' := by
    intro r d
    funext x y t
    rw [map_smul]
    rfl

theorem tensorEval_injective : Function.Injective (tensorEval β) := by
  intro d e h
  apply (tensorEquiv β).injective
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext x y
  exact congrFun (congrFun (congrFun h x) y) t

theorem tensorEval_wedgeTensor {a b : Module.Dual K V} (h : wedge a b ∈ U β)
    (c : Module.Dual K V) :
    tensorEval β (wedgeTensor β h c) = term a b c := by
  funext x y t
  change (tensorEquiv β (wedgeTensor β h c) t).val x y = wedge a b x y * c t
  rw [tensorEquiv, LinearEquiv.trans_apply, wedgeTensor, TensorProduct.comm_tmul,
    dualTensorHomEquiv_tmul]
  exact mul_comm _ _

theorem tensorEval_map_tensorJ : (tensorJ β).map (tensorEval β) = J (U β) := by
  unfold tensorJ J
  rw [Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext f
  constructor
  · rintro ⟨d, hd, rfl⟩
    cases hd with
    | left h =>
      rw [tensorEval_wedgeTensor]
      exact Gen.left h
    | right h =>
      rw [tensorEval_wedgeTensor]
      exact Gen.right h
    | diff h g =>
      rw [map_sub, tensorEval_wedgeTensor, tensorEval_wedgeTensor]
      exact Gen.diff h g
  · intro hf
    cases hf with
    | left h => exact ⟨_, TensorGen.left h, tensorEval_wedgeTensor β h _⟩
    | right h => exact ⟨_, TensorGen.right h, tensorEval_wedgeTensor β h _⟩
    | diff h g =>
      exact ⟨_, TensorGen.diff h g, by
        rw [map_sub, tensorEval_wedgeTensor, tensorEval_wedgeTensor]⟩

variable (τ : W →ₗ[K] V →ₗ[K] Z) (χ : Module.Dual K Z)

/-- Tχ is the tensor associated to t ↦ β*(χ ∘ τ(·, t)). -/
def tensorT : (tensorU β) ⊗[K] Module.Dual K V :=
  (tensorEquiv β).symm {
    toFun := fun t => ⟨fun x y => χ (τ (β x y) t), χ.comp (τ.flip t), rfl⟩
    map_add' := by
      intro t r
      apply Subtype.ext
      funext x y
      change χ (τ (β x y) (t + r)) = χ (τ (β x y) t) + χ (τ (β x y) r)
      rw [map_add, map_add]
    map_smul' := by
      intro r t
      apply Subtype.ext
      funext x y
      change χ (τ (β x y) (r • t)) = r • χ (τ (β x y) t)
      rw [map_smul, map_smul] }

theorem tensorEval_tensorT : tensorEval β (tensorT β τ χ) = T β τ χ := by
  funext x y t
  change (tensorEquiv β (tensorT β τ χ) t).val x y = _
  rw [tensorT, LinearEquiv.apply_symm_apply]
  rfl

/-- Transfer the test in either direction with no condition on characteristic. -/
theorem tensorT_mem_iff : tensorT β τ χ ∈ tensorJ β ↔ T β τ χ ∈ J (U β) := by
  rw [← tensorEval_tensorT, ← tensorEval_map_tensorJ]
  constructor
  · exact Submodule.mem_map_of_mem
  · rintro ⟨d, hd, he⟩
    exact tensorEval_injective β he ▸ hd

end IUCubic
