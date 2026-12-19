module
public import Algebraic11
@[expose] public section
noncomputable section
open Differential
namespace EAC.ResultI.Count.HP.Path.Residue
variable {F L : Type} [Field F] [CharZero F] [Differential F] [Field L]
  [Algebra F L] [FiniteDimensional F L] [Differential L] [DifferentialAlgebra F L]

theorem trace_derive (F : Type) [Field F] [CharZero F] [Differential F]
    {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [Differential L]
    [DifferentialAlgebra F L] (z : L) :
    Algebra.trace F L (deriv z) = deriv (Algebra.trace F L z) := by
  let E := AlgebraicClosure F
  obtain ⟨d,hd⟩ := extend_alg F E
  apply (algebraMap F E).injective
  rw [trace_eq_sum_embeddings E,← deriv_algebraMap,trace_eq_sum_embeddings E,map_sum]
  exact Finset.sum_congr rfl fun σ _ => algHom_deriv' σ σ.injective z

theorem trace_log (F : Type) [Field F] [CharZero F] [Differential F]
    {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [Differential L]
    [DifferentialAlgebra F L] {y : L} (hy : y ≠ 0) :
    Algebra.trace F L (logDeriv y) = logDeriv (Algebra.norm F y) := by
  let E := AlgebraicClosure F
  obtain ⟨d,hd⟩ := extend_alg F E
  apply (algebraMap F E).injective
  rw [trace_eq_sum_embeddings E,← logDeriv_algebraMap,Algebra.norm_eq_prod_embeddings F E y]
  rw [logDeriv_prod _ _ _ (fun σ _ => (map_ne_zero σ).mpr hy)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [logDeriv,logDeriv,map_div₀,algHom_deriv' σ σ.injective]

end EAC.ResultI.Count.HP.Path.Residue
end
