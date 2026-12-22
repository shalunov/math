module
public import StrictFirstPeakFloor16
public import StrictFirstClearedDivisor16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(z:Vec 3)(B:Rows k n)(P:LaurentRing (Jfield V) k)
def CoeffSafe (s:ℂ)(D:ℝ):Prop:=∀r∈P.coeff.support,let q:=Qread w (P.coeff r);
    ‖atom w c z q.num s‖≤exp D ∧exp (-D)≤‖atom w c z q.den s‖ ∧ ‖atom w c z q.den s‖≤exp D
theorem envelope (s:ℂ)(H D:ℝ)(safe:CoeffSafe w c z P s D)(peak:∀r∈P.coeff.support,(phase w c z B r s).re≤H+1):
    ‖normalize H (physicalValue w c z B P) s‖≤(P.coeff.support.card:ℝ)*exp (2*D+1):=by
  let C:=P.coeff.support.card
  have bd:‖physicalValue w c z B P s‖≤C*exp (2*D+(H+1)):=by
    apply (norm_sum_le ..).trans
    calc _≤∑_∈P.coeff.support,exp (2*D+(H+1)):=by
          apply Finset.sum_le_sum;intro i hi
          obtain ⟨lo,den,_⟩:=safe i hi
          rw [norm_mul,norm_div,Complex.norm_exp,exp_add]
          apply mul_le_mul _ (exp_le_exp.mpr (peak i hi)) (exp_pos _).le (exp_pos _).le
          apply (div_le_iff₀ ((exp_pos _).trans_le den)).mpr
          calc _≤exp D:=lo
               _=exp (2*D)*exp (-D):=by rw [←exp_add];congr 1;ring
               _≤_:=by gcongr
         _=_:=by simp [C]
  unfold normalize;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left bd (exp_pos _).le).trans
  rw [mul_left_comm,←exp_add,show -H+(2*D+(H+1))=2*D+1 by ring]
theorem pay_denominator (s:ℂ)(H D Z:ℝ)(safe:CoeffSafe w c z P s D)
    (small:‖clearedLine w c z B P s‖≤exp (H-Z)):
    ‖normalize H (physicalValue w c z B P) s‖≤exp (-Z+P.coeff.support.card*D):=by
  let S:=P.coeff.support
  let f:=physicalValue w c z B P
  let v(r):=atom w c z (Qread w (P.coeff r)).den s
  have bound:exp (-(S.card*D))≤‖∏i∈S,v i‖:=by
    rw [norm_prod,←neg_mul,neg_mul_comm,exp_nat_mul]
    rw [←Finset.prod_const (s:=S)];exact Finset.prod_le_prod₀ (fun _ _=>(exp_pos _).le) (fun i hi=>(safe i hi).2.1)
  have eq:=unit_clear w c z B P s (fun i hi=>norm_ne_zero_iff.mp ((exp_pos _).trans_le (safe i hi).2.1).ne')
  rw [eq,norm_mul] at small
  have low:exp (-(S.card*D))*‖f s‖≤exp (H-Z):=(mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans small
  have ff:‖f s‖≤exp (H-Z+S.card*D):=by
    apply (le_div_iff₀ (exp_pos (-(S.card*D)))).2 (by simpa only [mul_comm] using low) |>.trans
    rw [←exp_sub];apply le_of_eq;congr 1;ring
  unfold normalize;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left ff (exp_pos _).le).trans
  rw [←exp_add];apply le_of_eq;congr 1;ring
end EAC.ResultI.Weighted15.Leaf16.First
end
