module
public import WeightedActualResidualIdentity16
public import WeightedPhysicalChargeScale16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
def valF (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y)(s:ℂ):ℂ:=
  ∑a∈P.coeff.support,p.scalar (displayTime B (P.coeff a)) s*Complex.exp (p.η s (weightArg z a))
theorem val_eq (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y)
    {N:ℕ}(J:Fin N≃↥P.coeff.support):value B P J z p=valF B z P p:=by
  funext s;let v(a:Row b):=p.scalar (displayTime B (P.coeff a)) s*Complex.exp (p.η s (weightArg z a));exact (J.sum_comp (fun i=>v i.val)).trans (Finset.sum_coe_sort P.coeff.support v)
theorem realized_val (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y):
    (realized B z P p).val=Mero.raw (valF B z P p):=by
  classical
  let J:Fin (Fintype.card ↥P.coeff.support)≃↥P.coeff.support:=(Fintype.equivFin _).symm
  let v(a:Row b):=(displayTime B (P.coeff a)).read p.readM*arcExp p.η p.hol (weightArg z a)
  have e:rowGerm B P J z p=realized B z P p:=(J.sum_comp (fun i=>v i.val)).trans (Finset.sum_coe_sort P.coeff.support v)
  rw [←e,row_germ,val_eq]
theorem raw_jets {a:Mero.M}{f:ℂ→ℂ}(h:a.val=Mero.raw f)(j:ℕ):
    (Mero.D^[j] a).val=Mero.raw (iteratedDeriv j f):=by
  induction j with
  | zero=>simpa using h
  | succ j ih=>rw [Function.iterate_succ_apply',iteratedDeriv_succ];exact congrArg Mero.draw ih
theorem raw_wronskian {N:ℕ}(m:Fin N→Mero.M)(f:Fin N→ℂ→ℂ)(h:∀i,(m i).val=Mero.raw (f i)):
    (Matrix.det (ordinaryWronskian Mero.D m)).val=Mero.raw (actual f):=by
  let g:(ℂ→ℂ)→+*Mero.Raw:=germHom (𝓝[≠] (0:ℂ))
  let M:Matrix (Fin N) (Fin N) (ℂ→ℂ):=fun i j=>iteratedDeriv j.val (f i)
  have eq:M.det=actual f:=by funext s;exact (Pi.evalRingHom _ s).map_det M
  change Mero.ringAt.subtype (Matrix.det _)=g (actual f)
  rw [←eq,RingHom.map_det,RingHom.map_det];congr 1;ext i j
  exact raw_jets (h i) j.val
theorem analytic_wronskian_near (B:DifferentialLeaf R)(z:Fin b→R)(T₀:LaurentRing (T B.L) b)(m:Row b)
    (V:T B.L){N:ℕ}(C:Fin N→LaurentRing (T B.L) b)(p:OldArc x y)
    (idn:realized B z T₀ p=(arcExp p.η p.hol (weightArg z m)*(displayTime B V).read p.readM^(∑j:Fin N,j.val))*
      det (ordinaryWronskian Mero.D fun j=>realized B z (C j) p)):
    let u:=fun s=>Complex.exp (p.η s (weightArg z m))*p.scalar (displayTime B V) s^(∑j:Fin N,j.val)
    valF B z T₀ p=ᶠ[𝓝[≠] (0:ℂ)] (fun s=>u s*actual (fun j=>valF B z (C j) p) s):=by
  intro u
  apply Mero.eq_germ.mp;rw [←realized_val,idn]
  change (arcExp p.η p.hol _).val*((displayTime B V).read p.readM).val^_*(det (ordinaryWronskian Mero.D fun j=>realized B z (C j) p)).val=_
  rw [p.scalar_read,raw_wronskian _ _ (fun i=>realized_val B z (C i) p)]
  rfl
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
