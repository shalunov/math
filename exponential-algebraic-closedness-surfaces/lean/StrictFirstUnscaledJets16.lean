module
public import StrictFirstSameFieldMinor16
public import StrictFirstActualValues16
public import WeightedInverseCut16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Wronskian16 Spread Count.HP.Path.Relative.Slab
variable {K R E F I:Type}[Field F][Field K][Field E][Algebra F K][Algebra ℂ E][CommRing R][IsDomain R]
variable (σ:I→R→+*E){g:R→+*K}(P:∀a:K,Display g a)(inj:Function.Injective g)
variable (δ:Derivation F K K)(D:I→Derivation ℂ E E)(correct:∀x,CorrectAt σ P δ D (fun _=>1) x)
include inj correct
theorem plain_term (u γ:K)(Y:I→E)(dy:∀ᶠi in goodFilter σ,D i (Y i)=Y i*D i (spec σ P i u))(m:ℕ):
    ∀ᶠi in goodFilter σ,(D i)^[m] (spec σ P i γ*Y i)=spec σ P i (jet δ (δ u) γ m)*Y i:=by
  induction m with
  | zero=>exact .of_forall fun _=>rfl
  | succ m ih=>
    let a:=jet δ (δ u) γ m
    filter_upwards [ih,correct a,correct u,dy,spec_add σ P inj (δ a) ((δ u)*a),spec_mul σ P inj (δ u) a] with i h ca cu yd add mul
    rw [Function.iterate_succ_apply',h,Derivation.leibniz]
    change _=spec σ P i (δ a+δ u*a)*Y i
    simp only [one_mul] at ca cu
    rw [yd,cu,ca,add,mul];simp only [smul_eq_mul];ring
theorem plain_rows {k N:ℕ}(a:Row k→+K)(Q:LaurentRing K k)(J:Fin N≃↥Q.coeff.support)
    (Y:I→Multiplicative (Row k)→*E)(log:∀r,∀ᶠi in goodFilter σ,D i (Y i (.ofAdd r))=Y i (.ofAdd r)*D i (spec σ P i (a r))):
    ∀ᶠi in goodFilter σ,∀u:Fin N,(D i)^[u.val] (sLaurent σ P Y Q i)=
      ∑r:Fin N,spec σ P i (jetMatrix δ a Q J r u)*Y i (.ofAdd (J r).val):=by
  have all:=Filter.eventually_all.mpr fun r:Fin N=>Filter.eventually_all.mpr fun u:Fin N=>
    plain_term σ P inj δ D correct (a (J r).val) (Q.coeff (J r).val) (fun i=>Y i (.ofAdd (J r).val)) (log (J r).val) u.val
  filter_upwards [all] with i hi;intro u
  let v(r:Row k):=spec σ P i (Q.coeff r)*Y i (.ofAdd r)
  have sum:(∑r:Fin N,v (J r).val)=sLaurent σ P Y Q i:=(J.sum_comp (fun r=>v r.val)).trans (Finset.sum_coe_sort _ v)
  rw [←sum,iterated_finite_sum];apply Finset.sum_congr rfl;intro r _;exact hi r u
end EAC.ResultI.Weighted15.Leaf16.First
end

