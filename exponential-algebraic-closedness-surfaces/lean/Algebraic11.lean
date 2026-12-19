module
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
@[expose] public section
noncomputable section
open Set Differential IntermediateField
namespace EAC.ResultI.Count.HP.Path.Residue
variable {F K : Type} [Field F] [CharZero F] [Differential F] [Field K]
  [Algebra F K] [Algebra.IsAlgebraic F K]

def localD (F : Type) [Field F] [CharZero F] [Differential F] {K : Type} [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (x : K) : K :=
  let B := IntermediateField.adjoin F {x}
  let _ : FiniteDimensional F B := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  B.val (deriv (⟨x,mem_adjoin_simple_self F x⟩ : B))

theorem localD_on (B : IntermediateField F K) [FiniteDimensional F B] (x : B) :
    localD F (x : K) = B.val (deriv x) := by
  let U := IntermediateField.adjoin F {(x:K)}
  let _ : FiniteDimensional F U := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have le : U ≤ B := adjoin_simple_le_iff.mpr x.property
  let u : U := ⟨x,mem_adjoin_simple_self F _⟩
  have e := algHom_deriv' (IntermediateField.inclusion le) (IntermediateField.inclusion_injective le) u
  exact congrArg B.val e

theorem localD_pair (x y : K) :
    localD F (x + y) = localD F x + localD F y ∧
    localD F (x * y) = x * localD F y + y * localD F x := by
  let B := IntermediateField.adjoin F {x,y}
  let _ : FiniteDimensional F B := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let u : B := ⟨x,subset_adjoin F _ (by simp)⟩
  let v : B := ⟨y,subset_adjoin F _ (by simp)⟩
  have hb (w : B) := localD_on B w
  change localD F ((u+v:B) : K) = localD F (u:K) + localD F (v:K) ∧
    localD F ((u*v:B) : K) = (u:K) * localD F (v:K) + (v:K) * localD F (u:K)
  simp only [hb,map_add,Derivation.leibniz,smul_eq_mul,map_mul]
  exact ⟨trivial,rfl⟩

theorem extend_alg (F K : Type) [Field F] [CharZero F] [Differential F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] :
    ∃ _ : Differential K, DifferentialAlgebra F K := by
  let f : K →+ K :=
    { toFun := localD F
      map_add' := fun x y => (localD_pair (F := F) x y).1
      map_zero' := by
        have h := (localD_pair (F := F) (0 : K) 0).2
        simpa using h }
  let D : Differential K :=
    ⟨Derivation.mk' f.toIntLinearMap (fun x y => (localD_pair (F := F) x y).2)⟩
  refine ⟨D,⟨fun x => ?_⟩⟩
  let B := IntermediateField.adjoin F {(algebraMap F K x)}
  let _ : FiniteDimensional F B := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  exact (localD_on B (algebraMap F B x)).trans
    ((congrArg B.val (deriv_algebraMap (B := B) x)).trans (B.val.commutes _))

end EAC.ResultI.Count.HP.Path.Residue
end
