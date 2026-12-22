module
public import ECCountUnscaledEtale16
public import ECCountSeparatedParameters16
public import Mathlib.Algebra.MvPolynomial.PDeriv
@[expose] public section
noncomputable section
open Set Algebra Cardinal Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{d n:ℕ}{V:Set (Point n)}
theorem separated_derivative (Q:MvPolynomial (Fin (d+1)) ℂ):
    MvPolynomial.finSuccEquiv ℂ d (MvPolynomial.pderiv 0 Q)=(MvPolynomial.finSuccEquiv ℂ d Q).derivative:=by
  induction Q using MvPolynomial.induction_on with
  | C c=>simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg=>simp only [map_add,derivative_add,hf,hg]
  | mul_X f i hf=>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul]
    cases i using Fin.cases with
    | zero=>simp [MvPolynomial.finSuccEquiv_X_zero,hf,add_comm]
    | succ j=>simp [MvPolynomial.finSuccEquiv_X_succ,hf,add_comm]
theorem transverse_relation (dim:trdeg ℂ R≤d)(z:Fin d→R)(fr:AlgebraicIndependent ℂ z)(a:R):
    ∃Q:MvPolynomial (Fin (d+1)) ℂ,MvPolynomial.aeval (Fin.cons a z) Q=0∧
      MvPolynomial.aeval (Fin.cons a z) (MvPolynomial.pderiv 0 Q)≠0:=by
  obtain ⟨P,root,nd⟩:=original_simple_relation dim z fr a
  let Q:=(MvPolynomial.finSuccEquiv ℂ d).symm P
  have eq:MvPolynomial.finSuccEquiv ℂ d Q=P:=AlgEquiv.apply_symm_apply _ _
  refine ⟨Q,?_,?_⟩
  · rwa [←split_alg_height,eq]
  · rwa [←split_alg_height,separated_derivative,eq]
theorem actual_transverse_polys (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(a:CoordRing (addClosure V)):
    ∃Q:MvPolynomial (Fin 3) ℂ,
      MvPolynomial.aeval (Fin.cons a (planeLinear w (addClosure V))) Q=0 ∧
      MvPolynomial.aeval (Fin.cons a (planeLinear w (addClosure V))) (MvPolynomial.pderiv 0 Q)≠0:=by
  let pr:=Pivot15.additive_prime sf.1.2.1
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ pr
  exact transverse_relation (coordinate_degree _ pr (Pivot15.additive_upper sf.2.2.2)) _ (true_unscaled_parameters sf w base) a
end EAC.ResultI.Weighted15.Block16
end
