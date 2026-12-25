import IUPrinted15121ActualTensorEvaluationOntoRealFiniteValuePowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct BigOperators Classical

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v w
noncomputable section

variable {R : Type v} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
variable {X : Type u} [TopologicalSpace X]

private theorem finite_roster (t : M ⊗[R] LocallyConstant X R) :
    ∃ (n : ℕ) (m : Fin n → M) (g : Fin n → LocallyConstant X R), (∑ i, m i ⊗ₜ[R] g i) = t := by
  obtain ⟨l,hl⟩ := actualTensor_finite_simple_tensor_list t
  let m (i : Fin l.length) := l[i.val].1
  let g (i : Fin l.length) := l[i.val].2
  refine ⟨l.length,m,g,?_⟩
  have hlist : List.ofFn (fun i => m i ⊗ₜ[R] g i) = l.map (fun x => x.1 ⊗ₜ[R] x.2) := by
    calc
      _ = (List.ofFn (fun i : Fin l.length => l[i.val])).map
          (fun x => x.1 ⊗ₜ[R] x.2) := List.map_ofFn.symm
      _ = _ := congrArg (List.map (fun x : M × LocallyConstant X R => x.1 ⊗ₜ[R] x.2))
        List.ofFn_getElem
  exact (((Fin.sum_ofFn (fun i => m i ⊗ₜ[R] g i)).symm).trans (congrArg List.sum hlist)).trans hl

/-- Injectivity on the real M⊗R R[X]: refine the coefficient
functions of a finite tensor roster by their joint clopen fibers.
An occupied cell has zero M-coefficient, and an empty cell has zero
indicator. No compactness or disintegration of an arbitrary partition
is being assumed. -/
theorem actualTensorEvaluation_eq_zero [Finite R]
    (t : M ⊗[R] LocallyConstant X R)
    (ht : actualTensorEvaluation t = 0) : t = 0 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨n,m,g,h⟩ := finite_roster t
  let G : LocallyConstant X (Fin n → R) := LocallyConstant.unflip g
  let cell (a : Fin n → R) : LocallyConstant X R := levelIndicator G a
  have read (i : Fin n) : g i = ∑ a : Fin n → R, a i • cell a := by
    apply LocallyConstant.ext
    intro x
    have hread := map_sum (LocallyConstant.evalₗ R x)
      (fun a : Fin n → R => a i • cell a) Finset.univ
    change ((∑ a : Fin n → R, a i • cell a) : LocallyConstant X R) x =
      ∑ a : Fin n → R, a i * cell a x at hread
    rw [hread,Finset.sum_eq_single (G x)]
    · change g i x = (G x) i * levelIndicator G (G x) x
      rw [levelIndicator_at,ite_eq_left rfl,mul_one] <;> rfl
    · intro a _ ha
      change a i * levelIndicator G a x = 0
      rw [levelIndicator_at,ite_eq_right (Ne.symm ha),mul_zero]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  let mass (a : Fin n → R) : M := ∑ i, a i • m i
  have split : (∑ i, m i ⊗ₜ[R] g i) = ∑ a : Fin n → R, mass a ⊗ₜ[R] cell a := by
    calc
      _ = ∑ i, m i ⊗ₜ[R] (∑ a : Fin n → R, a i • cell a) :=
        Finset.sum_congr rfl (fun i _ => congrArg (fun f => m i ⊗ₜ[R] f) (read i))
      _ = ∑ i, ∑ a : Fin n → R, (a i • m i) ⊗ₜ[R] cell a := by
        simp only [TensorProduct.tmul_sum,← TensorProduct.smul_tmul]
      _ = ∑ a : Fin n → R, ∑ i, (a i • m i) ⊗ₜ[R] cell a := Finset.sum_comm
      _ = _ := by simp only [mass,TensorProduct.sum_tmul]
  have vanishes (a : Fin n → R) : mass a ⊗ₜ[R] cell a = 0 := by
    by_cases ha : ∃ x, G x = a
    · obtain ⟨x,hx⟩ := ha
      have hzero : actualTensorEvaluation (∑ i, m i ⊗ₜ[R] g i) x = 0 :=
        congrArg (fun f : LocallyConstant X M => f x) ((congrArg (actualTensorEvaluation (R := R) (M := M) (X := X)) h).trans ht)
      have hread := map_sum ((LocallyConstant.evalₗ R x).comp actualTensorEvaluation)
        (fun i => m i ⊗ₜ[R] g i) Finset.univ
      change actualTensorEvaluation (∑ i, m i ⊗ₜ[R] g i) x =
        ∑ i, g i x • m i at hread
      have hm : mass a = 0 := by
        rw [← hx]
        exact hread.symm.trans hzero
      rw [hm,TensorProduct.zero_tmul]
    · have hz : cell a = 0 := by
        apply LocallyConstant.ext
        intro x
        exact (levelIndicator_at G a x).trans (ite_eq_right (fun e => ha ⟨x,e⟩))
      rw [hz,TensorProduct.tmul_zero]
  rw [← h,split]
  exact Finset.sum_eq_zero (fun a _ => vanishes a)

theorem actualTensorEvaluation_injective [Finite R] :
    Function.Injective (actualTensorEvaluation (R := R) (M := M) (X := X)) := by
  intro a b h
  apply sub_eq_zero.1
  apply actualTensorEvaluation_eq_zero
  rw [map_sub,h,sub_self]

/-- The original evaluation isomorphism, not an abstract
decomposition of a different coefficient module. -/
def actualTensorEvaluationEquiv [Finite R] [Finite M] :
    M ⊗[R] LocallyConstant X R ≃ₗ[R] LocallyConstant X M :=
  LinearEquiv.ofBijective actualTensorEvaluation
    ⟨actualTensorEvaluation_injective,actualTensorEvaluation_surjective⟩

theorem actualTensorEvaluation_natural (f : M →ₗ[R] M)
    (t : M ⊗[R] LocallyConstant X R) (x : X) :
    actualTensorEvaluation ((TensorProduct.map f LinearMap.id) t) x =
      f (actualTensorEvaluation t x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [TensorProduct.map_tmul,LinearMap.id_apply,
      actualTensorEvaluation_tmul,map_smul]
  | add a b ha hb => simp only [map_add,LocallyConstant.add_apply,ha,hb]

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actualTensorEvaluation_injective
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actualTensorEvaluationEquiv
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actualTensorEvaluation_natural
