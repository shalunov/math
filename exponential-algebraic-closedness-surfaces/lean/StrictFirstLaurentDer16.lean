module
public import WeightedResidualBank16
public import StrictFirstCurveLog16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
namespace EAC.ResultI.Weighted15.Leaf16.First
open Count.HP.Path.Relative.Slab
variable {F K:Type} [Field F] [Field K] [Algebra F K] {b:ℕ}
def coeffLinear (δ:Derivation F K K):LaurentRing K b→ₗ[F]LaurentRing K b:=
  (coeffLinearEquiv F).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap δ.toLinearMap ∘ₗ (coeffLinearEquiv F).toLinearMap
theorem coeffLinear_val (δ:Derivation F K K)(p:LaurentRing K b)(i:Row b):
    (coeffLinear δ p).coeff i=δ (p.coeff i):=rfl
theorem coeffLinear_single (δ:Derivation F K K)(i:Row b)(c:K):coeffLinear δ (single i c)=single i (δ c):=by
  ext j
  classical
  simp only [coeffLinear_val,coeff_single,Finsupp.single_apply];split <;> simp
def coeffDer (δ:Derivation F K K):Derivation F (LaurentRing K b) (LaurentRing K b):=by
  apply Derivation.mk' (coeffLinear δ)
  intro x y
  induction x using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add a b u v=>simp only [add_mul,map_add,add_smul,smul_add,u,v];abel
  | single a c=>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add a b u v=>simp only [mul_add,map_add,add_smul,smul_add,u,v];abel
    | single b d=>
      simp only [smul_eq_mul,single_mul_single,coeffLinear_single,Derivation.leibniz,add_comm b a,←single_add]
def twisted (δ:Derivation F K K)(r:Row b→+K):Derivation F (LaurentRing K b) (LaurentRing K b):=
  coeffDer δ + (euler r).restrictScalars F
theorem twisted_coeff (δ:Derivation F K K)(r:Row b→+K)(p:LaurentRing K b)(i:Row b):
    (twisted δ r p).coeff i=δ (p.coeff i)+r i*p.coeff i:=by
  change δ (p.coeff i)+(euler r p).coeff i=_
  congr 1
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | single a c=>
    change (eulerLinear r (single a c)).coeff i=_
    rw [euler_single];classical
    simp only [coeff_single,Finsupp.single_apply];split <;> simp_all
  | add a c u v=>simp only [map_add,coeff_add,Finsupp.add_apply,u,v,mul_add]
end EAC.ResultI.Weighted15.Leaf16.First
end
