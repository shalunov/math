module
public import WeightedIdentityBeforePlaces16
public import WeightedLaurentPlaces16
public import WeightedMovingJetRows16
public import WeightedRationalSpeed16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock Wronskian16 Count.HP.Path.Relative.Slab
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]{I:Type}{b:ℕ}
variable (σ:I→S→+*E){g:S→+*K}(P:∀a:K,Display g a)(inj:Function.Injective g)
variable (Y:I→Multiplicative (Row b)→*E)
variable {F:Type}[Field F][Algebra F K][Algebra ℂ E](δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E)
    (correct:∀z,CorrectAt σ P δ D speed z)(arg:Row b→K)
    (log:∀r,∀ᶠi in goodFilter σ,D i (Y i (.ofAdd r))=Y i (.ofAdd r)*D i (spec σ P i (arg r)))
include inj correct log
theorem scaled_column (W:K)(A:LaurentRing K b)(s:ℕ):
    ∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→
    sLaurent σ P Y (columnJet δ (δ ∘ arg) A s) i=
    (spec σ P i (δ W) • D i :Derivation ℂ E E)^[s] (sLaurent σ P Y A i):=by
  have els:=Filter.eventually_all.mpr fun r:↥A.coeff.support=>moving_jets σ P inj δ D speed correct W
    (A.coeff r.val) (arg r.val) (fun i=>Y i (.ofAdd r.val)) (log r.val) s
  filter_upwards [els,sLaurent_sum_single σ P inj Y A.coeff.support (fun r=>jet δ (δ (arg r)) (A.coeff r) s)] with i e col free
  rw [show sLaurent σ P Y (columnJet δ (δ ∘ arg) A s) i=_ from col]
  change _=(spec σ P i (δ W) • D i :Derivation ℂ E E)^[s] (∑r∈A.coeff.support,spec σ P i (A.coeff r)*Y i (.ofAdd r))
  rw [iterated_finite_sum];apply Finset.sum_congr rfl;intro r hr;rw [e ⟨r,hr⟩ free,mul_comm]

/-- The same small-width residual on actual fixed-clock leaves. Only finite
rational denominators are removed; an injective evaluated function field is not used. -/
theorem placed_wronskian {N:ℕ}(W:K)(T:LaurentRing K b)(off:Row b)(C:Fin N→LaurentRing K b)
    (idn:T=single off 1*Matrix.det (fun i (j:Fin N)=>columnJet δ (δ ∘ arg) (C i) j.val)):
    ∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→
    sLaurent σ P Y T i = (Y i (.ofAdd off) * spec σ P i (δ W)^(∑j:Fin N,j.val))*
      Matrix.det (ordinaryWronskian (D i) fun j=>sLaurent σ P Y (C j) i):=by
  let A:Matrix (Fin N) (Fin N) (LaurentRing K b):=fun a j=>columnJet δ (δ ∘ arg) (C a) j.val
  have zero:=sLaurent_det σ P inj Y A
  have prod:∀ᶠi in goodFilter σ,sLaurent σ P Y T i=Y i (.ofAdd off)*sLaurent σ P Y A.det i:=by
    apply Germ.coe_eq.mp
    change germHom (goodFilter σ) (sLaurent σ P Y T)=_
    rw [←sLaurent_read σ P inj]
    change T=single off 1*A.det at idn
    rw [idn,map_mul,sLaurent_read σ P inj Y A.det]
    have tag:sLaurentHom σ P inj Y (single off 1)=germHom (goodFilter σ) (fun i=>Y i (.ofAdd off)):=by
      unfold sLaurentHom;rw [liftNCRingHom_single,map_one,one_mul];rfl
    rw [tag];rfl
  have cols:=Filter.eventually_all.mpr fun a:Fin N=>Filter.eventually_all.mpr fun j:Fin N=>
    scaled_column σ P inj Y δ D speed correct arg log W (C a) j.val
  filter_upwards [zero,prod,cols] with i dt pr cols free
  have eq:(fun a j=>sLaurent σ P Y (A a j) i)=ordinaryWronskian (spec σ P i (δ W) • D i) (fun j=>sLaurent σ P Y (C j) i):=by
    funext a j;exact cols a j free
  rw [pr,dt,eq,wronskian_speed];ring
end EAC.ResultI.Weighted15.Leaf16.Spread
end
