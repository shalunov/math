module
public import ECCountOriginalTowerRead16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
variable {hq:Generic V q}{hc:ClosedG V}{A:Rows k n}{C:Rows m n}{F:LaurentRing (slowField q A) m}
theorem PhysicalGenerator.coeff_eq (P:PhysicalGenerator hq hc A C F)(i:Row m):
    ((P.eqn.coeff i).val:totalField q)=P.mul.val*(F.coeff i:totalField q):=by
  have eq:algebraMap (baseRing q A) (slowField q A) (P.eqn.coeff i)=algebraMap _ _ P.mul*F.coeff i:=by
    change (includeCoeffs q A m P.eqn).coeff i=_
    rw [P.numerator,coeff_single_mul_apply];simp
  exact congrArg Subtype.val eq
theorem PhysicalGenerator.support_eq (P:PhysicalGenerator hq hc A C F):P.eqn.coeff.support=F.coeff.support:=by
  ext i;simp only [Finsupp.mem_support_iff]
  have nz:P.mul.val≠0:=fun h=>P.mul_ne (Subtype.ext h)
  constructor
  · intro h e;apply h;apply Subtype.ext
    simpa [e] using P.coeff_eq i
  · intro h e
    exact mul_ne_zero nz (fun eq=>h (Subtype.ext eq)) (by simpa [e] using (P.coeff_eq i).symm)

def blockRead {Y:Set (Point n)}{s b:Set (Fin n)} (P:BlockEquation Y s b)(p:Point n):ℂ:=
    ∑i,P.c i (coords p)*chi (P.row i) p.2
theorem char_adapt (U:Rows n n)(C:Rows m n)(p:Point n)(tp:Torus p.2)(v:Row m):
    chi (v ᵥ* C) (pairMap U p).2=chi v (monMap (C*U) p.2):=by
  change chi (v ᵥ* C) (monMap U p.2)=_
  rw [mon_comp C U tp]
  exact congrFun (mon_comp (fun _:Fin 1=>v) C (mon_torus U tp)) 0
end EAC.ResultI.Weighted15.Block16
end
