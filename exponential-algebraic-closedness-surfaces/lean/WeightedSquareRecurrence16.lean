module
public import WeightedPuncturedRank16
public import Mathlib.LinearAlgebra.Matrix.Adjugate
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def squareBank (S:Finset ℂ):Polynomial ℂ:=∏u∈S,(X-C u)
theorem square_monic (S:Finset ℂ):(squareBank S).Monic:=monic_prod_X_sub_C _ _
theorem square_degree (S:Finset ℂ):(squareBank S).natDegree=S.card:=by
  rw [squareBank,natDegree_prod _ _ (fun u _=>(monic_X_sub_C u).ne_zero)];simp
theorem square_root (S:Finset ℂ)(z:ℂ):(squareBank S).eval z=0 ↔ z∈S:=by
  simp [squareBank,Polynomial.eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]
theorem square_recurrence {m:ℕ}(S:Finset ℂ)(sz:S.card=m)(d:ℂ→ℂ):
    let p:=fun j=>∑u∈S,d u*u^j
    (hankel p m).mulVec (fun j=>(squareBank S).coeff j.val) = fun i=>-p (i.val+m):=by
  dsimp only
  have top:(squareBank S).coeff m=1:=by simpa [←sz,←square_degree S] using (square_monic S).coeff_natDegree
  have coeff(u)(hu:u∈S): (∑j:Fin m,(squareBank S).coeff j.val*u^j.val)= -u^m:=by
    have rt:=(square_root S u).mpr hu
    rw [eval_eq_sum_range,square_degree,sz,Finset.sum_range_succ,top,one_mul,←Fin.sum_univ_eq_sum_range] at rt
    exact eq_neg_of_add_eq_zero_left rt
  funext i
  change (∑j:Fin m,(∑u∈S,d u*u^(i.val+j.val))*(squareBank S).coeff j.val) = - ∑u∈S,d u*u^(i.val+m)
  simp only [Finset.sum_mul,pow_add]
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro u hu
  calc
    _=d u*u^i.val*(∑j:Fin m,(squareBank S).coeff j.val*u^j.val):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    _=_:=by rw [coeff u hu];ring
def recovery (p:ℕ→ℂ)(m:ℕ)(i:Fin m):ℂ:=
  (hankel p m).cramer (fun j=> -p (j.val+m)) i / (hankel p m).det
theorem recovered {m:ℕ}(S:Finset ℂ)(sz:S.card=m)(d:ℂ→ℂ)(nz:∀u∈S,d u≠0)(i:Fin m):
    (squareBank S).coeff i.val=recovery (fun k=>∑u∈S,d u*u^k) m i:=by
  subst m
  let p:=fun k=>∑u∈S,d u*u^k
  let A:=hankel p S.card
  have de:A.det≠0:=(hankel_finset S d nz).1
  have eq:=square_recurrence S rfl d
  change _=A.cramer _ i / A.det
  rw [eq_div_iff de,mul_comm]
  rw [Matrix.cramer_eq_adjugate_mulVec,←eq,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl
end EAC.ResultI.Weighted15.Divisor16
end
