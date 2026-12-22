module
public import StrictSheetEquation15
@[expose] public section
noncomputable section
open Set Algebra Cardinal Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Phase15
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{d:ℕ}
def algHeight (z:Fin d→R)(a:R)(P:Polynomial (BP d)):R:=
  Polynomial.eval a (P.map (MvPolynomial.aeval z).toRingHom)
theorem split_alg_height (z:Fin d→R)(a:R)(Q:MvPolynomial (Fin (d+1)) ℂ):
    algHeight z a (MvPolynomial.finSuccEquiv ℂ d Q)=MvPolynomial.aeval (Fin.cons a z) Q:=by
  induction Q using MvPolynomial.induction_on with
  | C c=>simp [algHeight,MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg=>simpa only [map_add,algHeight,Polynomial.map_add,Polynomial.eval_add] using congrArg₂ (·+·) hf hg
  | mul_X f i hf=>
    simp only [algHeight] at *
    cases i using Fin.cases with
    | zero=>simp [MvPolynomial.finSuccEquiv_X_zero];exact Or.inl hf
    | succ j=>simp [MvPolynomial.finSuccEquiv_X_succ];exact Or.inl hf
theorem original_simple_relation (small:trdeg ℂ R≤d)(z:Fin d→R)(fr:AlgebraicIndependent ℂ z)(a:R):
    ∃P:Polynomial (BP d),algHeight z a P=0 ∧algHeight z a P.derivative≠0:=by
  classical
  have dep:¬AlgebraicIndependent ℂ (Fin.cons a z):=by
    intro more;have no:=more.cardinalMk_le_trdeg.trans small
    rw [mk_fin] at no;exact (not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self d):((d:ℕ):Cardinal)<(d+1:ℕ))) no
  rw [algebraicIndependent_iff] at dep;push Not at dep
  obtain ⟨Q,root,nq⟩:=dep
  let good (k:ℕ):=∃P:Polynomial (BP d),P≠0∧algHeight z a P=0∧P.natDegree=k
  have ex:∃k,good k:=⟨_,_,(MvPolynomial.finSuccEquiv ℂ d).map_ne_zero_iff.mpr nq,(split_alg_height z a Q).trans root,rfl⟩
  obtain ⟨P,pn,rt,dg⟩:=Nat.find_spec ex
  refine ⟨P,rt,?_⟩
  have positive:P.natDegree≠0:=by
    intro z0;have pc:=eq_C_of_natDegree_eq_zero z0
    have h:MvPolynomial.aeval z (P.coeff 0)=0:=by
      have h:=rt;conv at h=>lhs;arg 3;rw [pc]
      simpa only [algHeight,Polynomial.map_C,Polynomial.eval_C,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using h
    exact pn (pc.trans (by simp [(algebraicIndependent_iff.mp fr _ h)]))
  intro die
  exact Nat.find_min ex (dg ▸ natDegree_derivative_lt positive) ⟨P.derivative,derivative_ne_zero.mpr positive,die,rfl⟩
end EAC.ResultI.Weighted15.Block16
end
