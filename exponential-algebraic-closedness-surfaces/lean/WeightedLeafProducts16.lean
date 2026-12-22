module
public import WeightedLeafAx16
public import RelativeJoin14
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {L K:Type} [Field L] [Field K] [Algebra L K] {b:ℕ}
/-- Evaluation of the entire Laurent group algebra on a new block is
faithful on any actual logarithmic leaf with algebraically independent
new exponential coordinates. Coefficients range over the old field. -/
def leg (y:Fin b→K)(ne:∀i,y i≠0):LaurentRing L b→ₐ[L]K:=AddMonoidAlgebra.lift _ _ _ (rowEvaluation y ne)
theorem leg_one (y:Fin b→K)(ne:∀i,y i≠0)(i):
    leg (L:=L) y ne (single (standardUnit i) 1)=y i:=by
  rw [leg,lift_single,one_smul];change (∏j,y j^(standardUnit i j))=_
  simp [standardUnit,Pi.single_apply]
theorem leg_inj (y:Fin b→K)(ne:∀i,y i≠0)(ind:AlgebraicIndependent L y):Function.Injective (leg (L:=L) y ne):=by
  let φ:=leg (L:=L) y ne
  have act:φ.comp polyAlgebra=aeval y:=by ext i;change φ (polyAlgebra (X i))=aeval y (X i);rw [polyAlgebra_X,aeval_X];exact leg_one y ne i
  apply (injective_iff_map_eq_zero φ).mpr
  intro z zero
  obtain ⟨p,q,unit,eq⟩:=laurent_fraction z
  have pe:aeval y p=0:=by
    change aeval y p=0
    rw [←act];change φ (polynomialIncl p)=0;rw [←eq,map_mul,zero,zero_mul]
  have p0:=ind.eq_zero_of_aeval_eq_zero p pe
  rw [p0,map_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right unit.ne_zero
theorem independent_products {C:Type} [Field C] [Algebra C L] [Algebra C K] [IsScalarTower C L K]
    {I J:Type} [Fintype I] [Fintype J] (y:Fin b→K)(ne:∀i,y i≠0)(ind:AlgebraicIndependent L y)
    (r:I→Row b)(d:Function.Injective r)(β:J→L)(basis:LinearIndependent C β):
    LinearIndependent C (fun ij:I×J=>algebraMap L K (β ij.2)*∏l,y l^(r ij.1 l)):=by
  classical
  let φ:=leg (L:=L) y ne
  let γ (i:I):=∏l,y l^(r i l)
  have term (i:I)(c:L):φ (single (r i) c)=algebraMap L K c * γ i:=by
    change AddMonoidAlgebra.lift L K _ _ (single _ _)=_
    rw [lift_single,Algebra.smul_def];rfl
  apply Fintype.linearIndependent_iff.mpr;intro v zero
  let u (i:I):L:=∑j,v (i,j) • β j
  let H:LaurentRing L b:=∑i,single (r i) (u i)
  have hz:φ H=0:=by
    change φ (∑i,_) = 0;rw [map_sum]
    simp_rw [term];simp only [u,map_sum,Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply C L K] at *
    rw [Fintype.sum_prod_type] at zero
    simpa only [Finset.sum_mul,mul_assoc,γ] using zero
  have eq:H=0:=(leg_inj y ne ind) (hz.trans (map_zero _).symm)
  have ui (i:I):u i=0:=by
    have v:=congrArg (fun d:LaurentRing L b=>d.coeff (r i)) eq
    simpa [H,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_single,Finsupp.single_apply,d.eq_iff] using v
  rintro ⟨i,j⟩;exact Fintype.linearIndependent_iff.mp basis _ (ui i) j
end EAC.ResultI.Weighted15.Leaf16
end
