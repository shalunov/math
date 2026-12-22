module
public import WeightedGaussSource16
public import ProjectiveGaussEtale15
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Cardinal MvPolynomial IsLocalRing
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15 Pivot15
variable {n:ℕ} {O:Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [IsDiscreteValuationRing O]
variable {E L:Type} [Field E] [Algebra ℂ E] [Field L] [Algebra ℂ L]
theorem physical_valuation_contact {V:Set (Point n)}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠Set.univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    [Nonempty (Fin P.m)] [Nonempty (Fin B.m)] {m k:ℕ} (e:Fin m↪Fin n)(g:Fin k↪Fin n)
    (aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (sp:fullSupport (supportRows e P.row))(sq:fullSupport (supportRows g B.row))
    (f:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]E)(fi:Function.Injective f):
    let w:=fun i=>if i∈slow then a else b
    let v:=f∘physicalCoordinates (addClosure V) U w
    let A:=ScaledChart ℂ v
    let c:=fun i=>chartGen (K:=ℂ) v (some i)
    let t:=chartGen (K:=ℂ) v none
    ∀ (φ:A→ₐ[ℂ]O),Function.Injective φ→Irreducible (φ t)→
      (∀m (z:Fin m→FractionRing A),AlgebraicIndependent ℂ z→m≤3)→
      let z:=fun i=>IsLocalRing.residue O (φ (c i))
      ∀(coeff:Fin n→L)(j:Polynomial L→ₐ[ℂ]IsLocalRing.ResidueField O),Function.Injective j→
      (∀i,z i=j (Polynomial.C (coeff i)*Polynomial.X^(w i)))→
      (∃i,Transcendental ℂ (z (e i)))→(∃i,Transcendental ℂ (z (g i)))→
      ((2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (z∘e)∪range (z∘g))))→
      ∃h:WeightedContact V,h.onBase:=by
  intro w v A c t φ fiφ ir upper z coeff j ji pure xs ys rank
  letI:CharZero (IsLocalRing.ResidueField O):= charZero_of_injective_algebraMap (algebraMap ℂ (IsLocalRing.ResidueField O)).injective
  let p:=supportRows e P.row;let h:=supportRows g B.row
  obtain ⟨s,u,ind⟩:=independent_exposed_rows p h (z∘e) (z∘g) sp sq xs ys rank
  let ρ: A→ₐ[ℂ]IsLocalRing.ResidueField O:=(IsScalarTower.toAlgHom ℂ O _).comp φ
  let x:Fin 2→A:=![aeval c (supportPoly e (edgeDiff p s)),aeval c (supportPoly g (edgeDiff h u))]
  have xv:(fun i=>IsLocalRing.residue O (φ (x i)))=![bank p (z∘e) s,bank h (z∘g) u]:=by
    change ρ∘x=_;funext i;fin_cases i
    · exact (comp_aeval_apply c ρ _).trans (eval_supportPoly e (edgeDiff p s) (ρ∘c))
    · exact (comp_aeval_apply c ρ _).trans (eval_supportPoly g (edgeDiff h u) (ρ∘c))
  obtain ⟨θ,red,mn,_,dv,ord,_⟩:=Gauss.normalized_etale φ fiφ t ir x (xv ▸ ind) upper
  let N:=NormRing ℂ A;let ι:=normInclude (K:=ℂ) (R:=A);let Q:=RingHom.ker θ.toRingHom
  letI:Q.IsPrime:=RingHom.ker_isPrime _;letI:IsDiscreteValuationRing (Localization.AtPrime Q):=dv
  letI:Algebra.FiniteType ℂ N:=normalized_finiteType
  have integ:ι.toRingHom.IsIntegral:=fun y=>Algebra.IsIntegral.isIntegral (R:=A) (A:=integralClosure A (FractionRing A)) y
  have bound (m) (y:Fin m→N) (hi:AlgebraicIndependent ℂ y):m≤3:=
    upper _ _ (hi.map' (f:=(normalizationOver ℂ A).val) Subtype.val_injective)
  have ze:θ∘(ι∘c)=z:=funext (fun i=>red (c i))
  refine normalized_gauss_contact U H right left slow proper inh a b ap gap P B e g aSlow bFast sa sb sp sq θ (ι t) (ι∘c) Q rfl ord mn bound coeff j ji ?_ ?_ ?_ ?_ f fi ι integ ?_
  · intro i;exact (red _).trans (pure i)
  · change ∃i,Transcendental ℂ ((θ∘(ι∘c)) (e i));rwa [ze]
  · change ∃i,Transcendental ℂ ((θ∘(ι∘c)) (g i));rwa [ze]
  · rwa [ze]
  · intro i;cases i <;>rfl
end EAC.ResultI.Weighted15.Fan
end
