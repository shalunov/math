module
public import WeightedLeafClockNatural16
public import SlabSpread14
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]
theorem time_generic {p:K[X]} (hn:p≠0):∀ᶠ t in 𝓝[≠] (0:ℂ),p.eval (algebraMap ℂ K t)≠0:=by
  have fin:{t:ℂ|p.eval (algebraMap ℂ K t)=0}.Finite:=(finite_setOfPred_isRoot hn).preimage (algebraMap ℂ K).injective.injOn
  exact (show ∀ᶠ t in cofinite,p.eval (algebraMap ℂ K t)≠0 from fin.compl_mem_cofinite).filter_mono (nhdsNE_le_cofinite 0)
theorem time_places (C:Finset (T K)):
    ∃h:K[X],h≠0 ∧∃ι:Localization.Away h→+*T K,Function.Injective ι ∧
      (∀p:K[X],ι (algebraMap K[X] _ p)=inc p) ∧
      (∀z∈C,∃u,ι u=z ∧ (z≠0→IsUnit u)) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ),∃π:Localization.Away h→+*K,∀p:K[X],π (algebraMap K[X] _ p)=p.eval (algebraMap ℂ K t):=by
  obtain ⟨h,nz,ι,inj,rd,vals⟩:=spread_coefficients (R:=K[X]) C
  refine ⟨h,nz,ι,inj,rd,vals,?_⟩
  filter_upwards [time_generic nz] with t good
  let f:=Polynomial.evalRingHom (algebraMap ℂ K t)
  have ok:IsUnit (f h):=isUnit_iff_ne_zero.mpr good
  exact ⟨IsLocalization.Away.lift (S:=Localization.Away h) h ok,fun p=>IsLocalization.Away.lift_eq h ok p⟩
theorem eval_differentiates (δ:Derivation ℂ K K)(t:ℂ)(p:K[X]):
    δ (p.eval (algebraMap ℂ K t))=(pder δ p).eval (algebraMap ℂ K t):=by
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>rw [eval_add,map_add,hu,hv,map_add,eval_add]
  | monomial n c=>
    have e:pder δ (monomial n c)=monomial n (δ c):=by
      ext j;rw [pder_coeff,coeff_monomial,coeff_monomial];split <;> simp_all
    rw [e,eval_monomial,eval_monomial,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_algebraMap]
    simp [smul_eq_mul,mul_comm]
end EAC.ResultI.Weighted15.Leaf16.Clock
end
