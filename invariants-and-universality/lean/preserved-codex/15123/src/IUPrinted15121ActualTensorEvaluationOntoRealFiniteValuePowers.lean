import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped TensorProduct BigOperators Classical

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v w
noncomputable section

variable {R : Type v} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
variable {X : Type u} [TopologicalSpace X]

/-- Pointwise scalar multiplication on the actual locally constant
functions, bundled in its real two linear arguments. -/
def tensorEvaluationBilinear :
    M →ₗ[R] LocallyConstant X R →ₗ[R] LocallyConstant X M where
  toFun a :=
    { toFun := fun b => b.map (fun r => r • a)
      map_add' b c := LocallyConstant.ext (fun x => add_smul (b x) (c x) a)
      map_smul' r b := LocallyConstant.ext (fun x => mul_smul r (b x) a) }
  map_add' a b := by
    ext c x
    exact smul_add (c x) a b
  map_smul' r a := by
    ext c x
    exact smul_comm (c x) r a

def actualTensorEvaluation :
    M ⊗[R] LocallyConstant X R →ₗ[R] LocallyConstant X M :=
  TensorProduct.lift (tensorEvaluationBilinear (R := R) (M := M))

@[simp] theorem actualTensorEvaluation_tmul (a : M) (b : LocallyConstant X R) (x : X) :
    actualTensorEvaluation (a ⊗ₜ[R] b) x = b x • a := rfl

/-- The characteristic function of the real clopen a-level of f. -/
def levelIndicator (f : LocallyConstant X M) (a : M) : LocallyConstant X R :=
  LocallyConstant.charFn R (f.isLocallyConstant.isClopen_fiber a)

theorem levelIndicator_at (f : LocallyConstant X M) (a : M) (x : X) :
    (levelIndicator f a : LocallyConstant X R) x = if f x = a then 1 else 0 := by
  classical
  by_cases h : f x = a
  · rw [ite_eq_left h]
    exact Set.indicator_of_mem (show x ∈ {z | f z = a} from h) (1 : X → R)
  · rw [ite_eq_right h]
    exact Set.indicator_of_notMem (show x ∉ {z | f z = a} from h) (1 : X → R)

/-- Every actual locally constant M-valued function is the image of
the finite sum of the pure tensors of its original level values and
their characteristic functions. -/
theorem actualTensorEvaluation_surjective [Finite M] :
    Function.Surjective (actualTensorEvaluation (R := R) (M := M) (X := X)) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  intro f
  refine ⟨∑ a : M, a ⊗ₜ[R] levelIndicator f a,?_⟩
  apply LocallyConstant.ext
  intro x
  have he := map_sum ((LocallyConstant.evalₗ R x).comp actualTensorEvaluation)
    (fun a : M => a ⊗ₜ[R] levelIndicator f a) Finset.univ
  change actualTensorEvaluation (∑ a : M, a ⊗ₜ[R] levelIndicator f a) x =
    ∑ a : M, actualTensorEvaluation (a ⊗ₜ[R] levelIndicator f a) x at he
  rw [he]
  simp only [actualTensorEvaluation_tmul,levelIndicator_at]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro a _ h
    rw [ite_eq_right (Ne.symm h),zero_smul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- No pure-tensor approximation is assumed: every tensor has an
actual finite list of simple tensors. This is the support needed to
refine its own finitely many clopen partitions. -/
theorem actualTensor_finite_simple_tensor_list
    (t : M ⊗[R] LocallyConstant X R) :
    ∃ l : List (M × LocallyConstant X R),
      (l.map (fun p => p.1 ⊗ₜ[R] p.2)).sum = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨[],rfl⟩
  | tmul a b => exact ⟨[(a,b)],by simp⟩
  | add a b ha hb =>
    obtain ⟨l,hl⟩ := ha
    obtain ⟨m,hm⟩ := hb
    exact ⟨l ++ m,by rw [List.map_append,List.sum_append,hl,hm]⟩

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actualTensorEvaluation_surjective
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actualTensor_finite_simple_tensor_list
