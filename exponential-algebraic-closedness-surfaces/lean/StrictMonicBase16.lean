module
public import StrictReducedCover16
public import Mathlib.RingTheory.NoetherNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

def coordMap (e:BP d→ₐ[ℂ]BP d) (x:Vec d):Vec d:=fun j=>MvPolynomial.eval x (e (MvPolynomial.X j))
theorem coord_eval (e:BP d→ₐ[ℂ]BP d) (x:Vec d) (P:BP d):
    MvPolynomial.eval (coordMap e x) P=MvPolynomial.eval x (e P):=by
  induction P using MvPolynomial.induction_on with
  | C a=>rw [MvPolynomial.eval_C];change _=MvPolynomial.eval x (e (algebraMap ℂ _ _));rw [e.commutes];exact (MvPolynomial.eval_C _).symm
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>simp only [map_mul,MvPolynomial.eval_X,hp];rfl
theorem coord_an (e:BP d→ₐ[ℂ]BP d) (x:Vec d):AnalyticAt ℂ (coordMap e) x:=
  analyticAt_pi_iff.mpr (fun i=>polynomial_analytic _ x)

theorem monic_model (P:BP (d+1)) (ne:P≠0):
    ∃A B:Vec (d+1)→Vec (d+1),(∀x,AnalyticAt ℂ A x) ∧ (∀x,AnalyticAt ℂ B x) ∧
      (∀x,A (B x)=x) ∧ ∃Q:Eqn d,Q.Monic ∧ ∃u:BP d,IsUnit u ∧
      ∀t,MvPolynomial.eval (A t) P=MvPolynomial.eval (Fin.tail t) u * height Q (Fin.tail t,t 0):=by
  let E:=NoetherNormalization.varChange P
  let R:Eqn d:=MvPolynomial.finSuccEquiv ℂ d (E P)
  have live:IsUnit R.leadingCoeff:=NoetherNormalization.varChange_leadingCoeff_isUnit P ne
  let Q:Eqn d:=live.unit⁻¹ • R
  have qm:Q.Monic:=monic_of_isUnit_leadingCoeff_inv_smul live
  have eq:R=C R.leadingCoeff*Q:=by
    change R=C R.leadingCoeff*((↑(live.unit⁻¹):BP d) • R)
    rw [smul_eq_C_mul,←mul_assoc,←C_mul]
    have hh:R.leadingCoeff*(↑live.unit⁻¹:BP d)=1:=by
      calc
        _ = ↑live.unit*(↑live.unit⁻¹:BP d) := congrArg (fun x:BP d=>x*(↑live.unit⁻¹:BP d)) live.unit_spec.symm
        _ = 1 := by simp
    rw [hh,C_1,one_mul]
  refine ⟨coordMap E.toAlgHom,coordMap E.symm.toAlgHom,coord_an _,coord_an _,?_,Q,qm,R.leadingCoeff,live,?_⟩
  · intro x;funext i;change MvPolynomial.eval (coordMap E.symm.toAlgHom x) (E (MvPolynomial.X i))=_
    rw [coord_eval];simp
  intro t;rw [coord_eval]
  have repr:=MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail t) (t 0) (E P)
  rw [Fin.cons_self_tail] at repr
  change MvPolynomial.eval t (E P)=_;rw [repr]
  change (spec R (Fin.tail t)).eval (t 0)=_
  nth_rw 1 [eq]
  simp [height,spec]

end EAC.ResultI.Toric16.Blow
end
