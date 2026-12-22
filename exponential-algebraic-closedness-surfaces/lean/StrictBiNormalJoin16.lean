module
public import StrictBiChartField16
public import StrictBiLocalPrime16
public import StrictBiMapFacts16
@[expose] public section
noncomputable section
open Set Algebra IsLocalRing
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 StrictInitial Pivot15 Pivot15.Pencil

structure UnderPencil (A:Type) [CommRing A] [Algebra ℂ A] (s q:A) where
  (D : Type)
  [ring : CommRing D]
  [domain : IsDomain D]
  [alg : Algebra ℂ D]
  [dvr : IsDiscreteValuationRing D]
  f:A→ₐ[ℂ]D
  fi:Function.Injective f
  dim:trdeg ℂ D≤2
  l:ℕ
  lt:2<l
  h:D
  sn:f s≠0
  s0:residue D (f s)=0
  rel:f q^l=f s*h
  tr:Transcendental ℂ (residue D h)
attribute [instance] UnderPencil.ring UnderPencil.domain UnderPencil.alg UnderPencil.dvr

variable {A F:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Field F] [Algebra ℂ F]
set_option synthInstance.maxHeartbeats 5000
set_option maxHeartbeats 350000
theorem pencil_spec {G:Type} [CommRing G] [IsDomain G] [Algebra ℂ G]
    (c:A→ₐ[ℂ]G)(ci:Function.Injective c)(s q:A)(z:G)(l:ℕ)(lh:2<l)
    (Q:Ideal (integralClosure G (FractionRing G))) [Q.IsPrime]
    (dv:IsDiscreteValuationRing (Localization.AtPrime Q))(hd:AtDivisor (c s) (c q) z l Q):
    Nonempty (UnderPencil A s q):=by
  let D:=Localization.AtPrime Q
  letI:IsDiscreteValuationRing D:=dv
  let k:=IsScalarTower.toAlgHom ℂ G D
  have ki:Function.Injective k:=normalized_local_inj G Q
  obtain ⟨_,dim,ns,sz,rel,tr⟩:=hd
  exact ⟨{D:=D,f:=k.comp c,fi:=ki.comp ci,dim:=dim,l:=l,lt:=lh,h:=k z,sn:=ns,s0:=sz,rel:=rel,tr:=tr}⟩
theorem extract_pencil {O:Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [IsLocalRing O] [IsIntegrallyClosed O]
    (f:A→ₐ[ℂ]O)(fi:Function.Injective f)(s q:A)(l:ℕ)(lh:2<l)(h:FractionRing O)
    (Q:Ideal (integralClosure (graphRing f h) (FractionRing (graphRing f h)))) [Q.IsPrime]
    (dv:IsDiscreteValuationRing (Localization.AtPrime Q))
    (hd:AtDivisor (graphGen f h (Polynomial.C s)) (graphGen f h (Polynomial.C q)) (graphGen f h Polynomial.X) l Q):
    Nonempty (UnderPencil A s q):=by
  let G:Type:=graphRing f h; let N':Type:=integralClosure G (FractionRing G)
  let c:A→ₐ[ℂ]G:=(insertRatio f h).rangeRestrict.comp (IsScalarTower.toAlgHom ℂ A (Polynomial A))
  have cv (x:A):(c x:FractionRing O)=algebraMap O _ (f x):=by
    change Polynomial.aeval h ((Polynomial.C x).map f.toRingHom)=_;rw [Polynomial.map_C,Polynomial.aeval_C];rfl
  have ci:Function.Injective c:=fun x y e=>fi ((IsFractionRing.injective O _) ((cv x).symm.trans ((congrArg Subtype.val e).trans (cv y))))
  exact pencil_spec c ci s q (graphGen f h Polynomial.X) l lh Q dv hd

theorem local_pencil {O:Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [IsLocalRing O] [IsIntegrallyClosed O] [IsNoetherianRing O]
    (f:A→ₐ[ℂ]O)(fi:Function.Injective f)(s q:A)(sn:s≠0)(s0:residue O (f s)=0)(q0:residue O (f q)=0)
    (I:Ideal O)[I.IsPrime](sp:f s∈I)(qp:f q∉I)(dO:trdeg ℂ (FractionRing O)≤2):Nonempty (UnderPencil A s q):=by
  obtain ⟨l,lh,Q,pQ,dv,hd⟩:=crossing_at_point f fi s q sn s0 q0 I sp qp dO
  letI:Q.IsPrime:=pQ
  exact extract_pencil f fi s q l lh _ Q dv hd

theorem mixed_pencil (g:A→ₐ[ℂ]F)(gi:Function.Injective g)(deg:trdeg ℂ F≤2)
    (s q:A)(sn:s≠0)(P m:Ideal A)[P.IsPrime][m.IsPrime]
    (sub:P≤m)(sp:s∈P)(qp:q∉P)(qm:q∈m):Nonempty (UnderPencil A s q):=by
  let N:=integralClosure A (FractionRing A)
  let j:=algebraMap A N
  have ji:Function.Injective j:=fun x y e=>(IsFractionRing.injective A (FractionRing A)) (congrArg Subtype.val e)
  obtain ⟨T,_,pr,cm⟩:=Ideal.exists_ideal_over_prime_of_isIntegral P (⊥:Ideal N)
    (by rw [Ideal.under,←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp ji];exact bot_le)
  letI:T.IsPrime:=pr
  obtain ⟨U,tu,pu,cu⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime m T (cm ▸ sub)
  letI:U.IsPrime:=pu
  let O:=Localization.AtPrime U
  obtain ⟨_,nr,cl⟩:=finite_affine_normalization ℂ A
  letI:IsNoetherianRing N:=nr
  letI:IsIntegrallyClosed N:=cl
  letI:IsIntegrallyClosed O:=isIntegrallyClosed_of_isLocalization O U.primeCompl U.primeCompl_le_nonZeroDivisors
  let f:=IsScalarTower.toAlgHom ℂ A O
  have fval (x:A):f x=algebraMap N O (j x):=IsScalarTower.algebraMap_apply A N O x
  have fi:Function.Injective f:=fun x y e=>ji ((IsLocalization.injective O U.primeCompl_le_nonZeroDivisors) ((fval x).symm.trans (e.trans (fval y))))
  have at0 (x:A)(hx:x∈m):residue O (f x)=0:=by
    rw [residue_eq_zero_iff,fval,IsLocalization.AtPrime.to_map_mem_maximal_iff O U]
    change x∈U.under A;rwa [cu]
  let I:=T.map (algebraMap N O)
  have dis:Disjoint (U.primeCompl:Set N) (T:Set N):=Set.disjoint_left.mpr (fun x hx ht=>hx (tu ht))
  letI:I.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint U.primeCompl O T pr dis
  have iv:I.under N=T:=IsLocalization.under_map_of_isPrime_disjoint U.primeCompl O pr dis
  have ins (x:A):f x∈I↔x∈P:=by rw [fval];change j x∈I.under N↔_;rw [iv];change x∈T.under A↔_;rw [cm]
  letI : IsDomain O := IsLocalization.isDomain_of_le_nonZeroDivisors O U.primeCompl_le_nonZeroDivisors
  have dO:trdeg ℂ (FractionRing O)≤2:=(fraction_trdeg O).trans_le ((normal_local_deg g gi U).trans deg)
  exact local_pencil f fi s q sn (at0 _ (sub sp)) (at0 _ qm) I ((ins _).mpr sp) (mt (ins _).mp qp) dO
end EAC.ResultI.Weighted15.BiProjective16
end
