module
public import StrictClopenSheets15
public import StrictReturnedContact15
public import StrictPhysicalProductBase15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial Algebra Cardinal
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 Return14 Normal14
variable {d n:ℕ}

theorem split_height (Q:MvPolynomial (Fin (d+1)) ℂ) (x:Vec d) (t:ℂ):
    height (MvPolynomial.finSuccEquiv ℂ d Q) (x,t)=MvPolynomial.eval (Fin.cons t x) Q:=by
  induction Q using MvPolynomial.induction_on with
  | C c=>simp [height,spec,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq=>simp only [height,spec] at *;simpa only [map_add,Polynomial.map_add,Polynomial.eval_add] using congrArg₂ (·+·) hp hq
  | mul_X p i hp=>
    simp only [height,spec] at *
    cases i using Fin.cases with
    | zero=>simp [MvPolynomial.finSuccEquiv_X_zero,hp]
    | succ j=>simp [MvPolynomial.finSuccEquiv_X_succ,hp]

theorem polynomial_relation {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] (small:trdeg ℂ S≤d)
    (b:Fin (d+1)→Polynomial S) (h:Polynomial S):
    ∃P:Polynomial (BP (d+1)),P≠0 ∧∀τ:Polynomial S→ₐ[ℂ]ℂ,height P (fun j=>τ (b j),τ h)=0 := by
  have cap:trdeg ℂ (Polynomial S)≤(d+1:ℕ):=by
    rw [←trdeg_add_eq ℂ S,Polynomial.trdeg_of_isDomain,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left small 1
  let z:Fin (d+1+1)→Polynomial S:=Fin.cons h b
  have dep:¬AlgebraicIndependent ℂ z:=by
    intro ind
    have e:=ind.cardinalMk_le_trdeg.trans cap
    rw [mk_fin] at e
    exact (not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self (d+1)):((d+1:ℕ):Cardinal)<(d+1+1:ℕ))) e
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨Q,zero,nz⟩:=dep
  refine ⟨MvPolynomial.finSuccEquiv ℂ (d+1) Q,(MvPolynomial.finSuccEquiv ℂ _).map_ne_zero_iff.mpr nz,fun τ=>?_⟩
  rw [split_height]
  have hzero:τ (MvPolynomial.aeval z Q)=0:=by rw [zero,map_zero]
  rw [←AlgHom.comp_apply, MvPolynomial.comp_aeval] at hzero
  rw [MvPolynomial.aeval_eq_eval] at hzero
  convert hzero using 2
  congr 1;funext i;cases i using Fin.cases <;> rfl
end EAC.ResultI.Phase15
end
