module
public import WeightedProjectedDegree15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15
open Return14

/-- Quantitative elimination of a proper graph cut, for every (not
necessarily dominant or finite) projection with exactly d coordinates.
The conclusion is a polynomial multiple on the *whole* original set. -/
theorem cut_multiple {n d:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (p:Fin d→MvPolynomial (Fin n) ℂ) (f:MvPolynomial (Fin n) ℂ) (nf:∃x∈S,eval x f≠0):
    ∃(G:MvPolynomial (Fin d) ℂ) (H:MvPolynomial (Fin n) ℂ),G≠0 ∧
      ∀x∈S,eval (fun i=>eval x (p i)) G=eval x f*eval x H:=by
  classical
  let R:=CoordRing S
  letI : (coordIdeal S).IsPrime:=coordPrime S pr
  let z:Fin d→R:=fun i=>Ideal.Quotient.mk _ (p i)
  let u:R:=Ideal.Quotient.mk _ f
  have nu:u≠0:=by
    intro h;obtain ⟨x,hx,nz⟩:=nf
    exact nz ((show f∈coordIdeal S from Ideal.Quotient.eq_zero_iff_mem.mp h) x hx)
  let E:=MvPolynomial.finSuccEquiv ℂ d
  let φ:Polynomial (MvPolynomial (Fin d) ℂ)→ₐ[ℂ]R:=(aeval (Fin.cons u z)).comp E.symm.toAlgHom
  have hX:φ Polynomial.X=u:=by
    change aeval _ (E.symm Polynomial.X)=_
    rw [←MvPolynomial.finSuccEquiv_X_zero (R:=ℂ) (n:=d),AlgEquiv.symm_apply_apply,aeval_X,Fin.cons_zero]
  have hC (t:MvPolynomial (Fin d) ℂ):φ (Polynomial.C t)=aeval z t:=by
    induction t using MvPolynomial.induction_on with
    | C c=>
      change aeval _ (E.symm (Polynomial.C (MvPolynomial.C c)))=_
      have h:E (MvPolynomial.C c)=Polynomial.C (MvPolynomial.C c):=by simp [E,finSuccEquiv_apply]
      rw [←h,AlgEquiv.symm_apply_apply,aeval_C,aeval_C]
    | add a b ha hb=>simp only [map_add,ha,hb]
    | mul_X t j ht=>
      have sx:φ (Polynomial.C (MvPolynomial.X j))=z j:=by
        change aeval _ (E.symm (Polynomial.C (MvPolynomial.X j)))=_
        rw [←MvPolynomial.finSuccEquiv_X_succ (R:=ℂ) (n:=d),AlgEquiv.symm_apply_apply,aeval_X,Fin.cons_succ]
      simp only [map_mul,ht,sx,aeval_X]
  have rel:∃P:MvPolynomial (Fin (d+1)) ℂ,P≠0 ∧ aeval (Fin.cons u z) P=0:=by
    by_contra! bad
    have ai:AlgebraicIndependent ℂ (Fin.cons u z):=algebraicIndependent_iff.mpr fun P h=>by by_contra ne;exact bad P ne h
    have too:=ai.cardinalMk_le_trdeg.trans (coordinate_degree S pr up)
    rw [Cardinal.mk_fin] at too
    have :d+1≤d:=by exact_mod_cast too
    omega
  obtain ⟨P,pn,zero⟩:=rel
  let b:=E P
  have bn:b≠0:=(map_ne_zero_iff _ E.injective).mpr pn
  obtain ⟨Q,fact,nd⟩:=Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd b bn 0
  simp only [map_zero,sub_zero] at fact nd
  have b0:φ b=0:=by simpa only [φ,b,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] using zero
  rw [fact,map_mul,map_pow,hX] at b0
  have q0:= (mul_eq_zero.mp b0).resolve_left (pow_ne_zero _ nu)
  have eqn:=congrArg φ (Polynomial.X_mul_divX_add Q)
  rw [map_add,map_mul,hX,hC,q0] at eqn
  have xfer:aeval z (Q.coeff 0)=u*(-φ Q.divX):=by linear_combination eqn
  obtain ⟨H,hH⟩:=Ideal.Quotient.mk_surjective (-φ Q.divX)
  refine ⟨Q.coeff 0,H,fun h=>nd (Polynomial.X_dvd_iff.mpr h),?_⟩
  intro x hx
  rw [←hH] at xfer
  have h:=congrArg (atPoint S x hx) xfer
  rw [MvPolynomial.comp_aeval_apply,map_mul] at h
  exact h
end EAC.ResultI.Weighted15
end
