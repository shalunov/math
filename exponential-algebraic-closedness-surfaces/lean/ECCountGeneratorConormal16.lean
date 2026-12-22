module
public import ECCountReducedConormal16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type*}[Field K]{k:ℕ}
def axisWeight (j:Fin k):Row k→+ K where
  toFun a:=(a j:K)
  map_zero':=by simp
  map_add' a b:=by simp
theorem read_weight (wt:Row k→+K)(a:Row k):wt a=∑j,wt (Pi.single j 1)*(a j:K):=by
  have h:∑j,a j • (Pi.single j (1:ℤ):Row k)=a:=by
    ext j;simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq',mul_ite,Pi.smul_apply,zsmul_eq_mul]
  conv_lhs=>rw [←h,map_sum]
  apply Finset.sum_congr rfl;intro j _;rw [map_zsmul,zsmul_eq_mul,mul_comm]
theorem euler_axes (wt:Row k→+K)(F:LaurentRing K k):
    euler wt F=∑j,wt (Pi.single j 1) • euler (axisWeight j) F:=by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp only [map_add,smul_add,Finset.sum_add_distrib,hf,hg]
  | single a c=>simp only [euler_single_smul,smul_smul,←Finset.sum_smul];rw [read_weight wt a];rfl
theorem coordinate_conormal [CharZero K](F:LaurentRing K k)(fn:F≠0)(non:¬IsUnit F):
    ∃j:Fin k,¬F∣euler (axisWeight j) F:=by
  obtain ⟨wt,div⟩:=vertical_conormal F fn non
  by_contra! all;apply div;rw [euler_axes];apply Finset.dvd_sum;intro j _
  rw [Algebra.smul_def];exact dvd_mul_of_dvd_right (all j) _
theorem PhysicalGenerator.vertical_live {E:Type}[Field E][Algebra ℂ E]{n m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]E}
    (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n){F:LaurentRing (slowField q A) m}
    (L:PhysicalGenerator hq hc A C F)(pr:Prime F)(kern:∀T,relativeEval hq hc A C T=0↔F∣T):
    ∃j:Fin m,relativeEval hq hc A C (euler (axisWeight j) (includeCoeffs q A m L.eqn))≠0:=by
  obtain ⟨j,notdiv⟩:=coordinate_conormal F pr.ne_zero pr.not_isUnit
  refine ⟨j,?_⟩
  have ce:single (0:Row m) (algebraMap _ (slowField q A) L.mul)=(algebraMap (slowField q A) (LaurentRing (slowField q A) m)) (algebraMap _ _ L.mul):=rfl
  let a:slowField q A:=algebraMap _ _ L.mul
  have nz:a≠0:=fun e=>L.mul_ne (Subtype.ext (congrArg (fun u:slowField q A=>u.val) e))
  rw [L.numerator,ce,←Algebra.smul_def,Derivation.map_smul,map_smul]
  change a • relativeEval hq hc A C (euler (axisWeight j) F)≠0
  rw [Algebra.smul_def];exact mul_ne_zero (fun e=>nz (Subtype.ext e)) (fun e=>notdiv ((kern _).mp e))
end EAC.ResultI.Weighted15.Block16
end
