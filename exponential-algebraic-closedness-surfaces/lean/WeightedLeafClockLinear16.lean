module
public import WeightedLeafClockNatural16
public import WeightedLeafProducts16
@[expose] public section
noncomputable section
open Set Polynomial Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
variable {K E:Type}[Field K][Field E][Algebra ℂ K][Algebra ℂ E] [Algebra K E][IsScalarTower ℂ K E]
def constIn (z:E):T E:=inc (C z)
theorem extend_linear {J:Type}[Fintype J](β:J→E)(ind:LinearIndependent K β):
    letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ K E)
    LinearIndependent (T K) (fun i=>constIn (β i)):=by
  classical
  let φ:=IsScalarTower.toAlgHom ℂ K E
  letI:=timeAlgebra φ
  apply Fintype.linearIndependent_iff.mpr;intro v zero
  obtain ⟨c,h⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) v
  choose p eq using h
  have rd(i):inc (p i)=inc c.val*v i:=by simpa only [Algebra.smul_def,inc] using eq i
  have nz:inc c.val≠0:=fun h=>(mem_nonZeroDivisors_iff_ne_zero.mp c.property) (inc_inj (K:=K) (h.trans (map_zero (algebraMap K[X] (T K))).symm))
  have eq0:=congrArg (fun a:T E=>mapTime φ (inc c.val)*a) zero
  change mapTime φ (inc c.val)*(∑i,mapTime φ (v i)*constIn (β i))=_ at eq0
  have eqk(i):mapTime φ (inc c.val)*mapTime φ (v i)=inc ((p i).map φ):=by rw [←map_mul,←rd,map_inc]
  simp only [Finset.mul_sum,←mul_assoc,eqk,mul_zero] at eq0
  let P:E[X]:=∑i,(p i).map φ*C (β i)
  have pz:P=0:=by
    apply inc_inj (K:=E);change algebraMap E[X] (T E) (∑i,_)=algebraMap E[X] (T E) 0
    simpa only [map_sum,map_mul,map_zero,inc,constIn] using eq0
  have coeff(i:J)(j:ℕ):(p i).coeff j=0:=by
    apply Fintype.linearIndependent_iff.mp ind (fun i=>(p i).coeff j) _ i
    have e:=congrArg (fun u:E[X]=>u.coeff j) pz
    simp only [P,finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at e
    simpa only [Algebra.smul_def,φ,IsScalarTower.coe_toAlgHom,AlgHom.coe_toRingHom] using e
  intro i
  have pi:p i=0:=Polynomial.ext (fun j=>by rw [coeff,coeff_zero])
  have vz:inc c.val*v i=0:=by rw [←rd,pi];exact map_zero _
  exact (mul_eq_zero.mp vz).resolve_left nz
end EAC.ResultI.Weighted15.Leaf16.Clock
end
