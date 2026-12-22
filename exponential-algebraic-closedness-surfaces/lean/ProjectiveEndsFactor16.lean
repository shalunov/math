module
public import ProjectiveEndsContinuation16
@[expose] public section
noncomputable section
open Polynomial Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open StrictCone
def fibreFactor (P:Polynomial BasePoly) (A:Set (Vec 2 × ℂ)) (u:Vec 2):ℂ[X]:=
  ∏t∈selected P A u,(X-C t)
theorem fibreFactor_eval (P:Polynomial BasePoly) (A) (u) (t:ℂ):
    (fibreFactor P A u).eval t=factorVal P A t u:=by simp [fibreFactor,factorVal,eval_prod]
theorem fibreFactor_bound (P:Polynomial BasePoly) (mon:P.Monic) (A:Set (Vec 2 × ℂ)) (u):
    (fibreFactor P A u).natDegree≤P.natDegree:=by
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
  exact (Finset.card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans
      ((specializeAt P u).card_roots'.trans (mon.natDegree_map _).le))
theorem factor_continuation (P:Polynomial BasePoly)(mon:P.Monic)(pd:P.natDegree≠0)
    (A B:Set (Vec 2 × ℂ))(oa:IsOpen A)(ob:IsOpen B)(dis:Disjoint A B)(R:ℝ)(D:BasePoly)
    (cover:∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈A∪B)
    (reg:∀u,MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(specializeAt P u).derivative.eval t≠0):
    ∃F:Polynomial BasePoly,∀u,exterior R u→specializeAt F u=C ((MvPolynomial.eval u D)^2)*fibreFactor P A u:=by
  let d:=P.natDegree
  have one (i:Fin (d+1)):=exterior_poly R D (factorVal P A (grid 0 d i)) (factor_grows P mon A _) (fun v hv nz=>factor_analytic P mon pd A B oa ob dis v (cover v hv nz) (reg v nz) _)
  choose Q hQ using one
  let S:=Finset.univ (α:=Fin (d+1))
  let lift:=fun i:Fin (d+1)=>(L 0 d i).map (MvPolynomial.C:ℂ→+*BasePoly)
  refine ⟨∑i,C (Q i)*lift i,?_⟩
  intro u hu
  let p:=fibreFactor P A u
  have deg:p.degree<S.card:=by
    apply (degree_le_of_natDegree_le (fibreFactor_bound P mon A u)).trans_lt
    rw [show S.card=d+1 by simp [S]];exact_mod_cast Nat.lt_succ_self d
  have id:=Lagrange.eq_interpolate (s:=S) (grid_inj 0 d).injOn deg
  have liftid (i):specializeAt (lift i) u=L 0 d i:=by
    dsimp only [specializeAt,lift];rw [Polynomial.map_map,show (MvPolynomial.eval u).comp (MvPolynomial.C:ℂ→+*BasePoly)=RingHom.id ℂ from RingHom.ext (by simp),Polynomial.map_id]
  change (∑i,C (Q i)*lift i).map (MvPolynomial.eval u)=_
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_C,←hQ _ _ hu]
  change (∑i,C ((MvPolynomial.eval u D)^2*factorVal P A (grid 0 d i) u)*specializeAt (lift i) u)=_
  simp_rw [liftid,←fibreFactor_eval,Polynomial.C_mul,mul_assoc,←Finset.mul_sum]
  apply congrArg (C ((MvPolynomial.eval u D)^2)*·)
  simpa [Lagrange.interpolate_apply,S,L,p] using id.symm
end EAC.ResultI.Pivot15.Ends
end
