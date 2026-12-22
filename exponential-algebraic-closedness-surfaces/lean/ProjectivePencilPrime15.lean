module
public import ProjectiveDicritical15
public import ProjectivePeakNormalization15
@[expose] public section
noncomputable section
open Set Polynomial IsLocalRing Algebra
namespace EAC.ResultI.Pivot15.Pencil
open Weighted15
variable {A O:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsIntegrallyClosed O] [Algebra ℂ O]
set_option maxHeartbeats 1000000

def insertRatio (f:A→ₐ[ℂ]O) (z:FractionRing O):A[X]→ₐ[ℂ]FractionRing O:=
  ((aeval z:O[X]→ₐ[O]FractionRing O).restrictScalars ℂ).comp (mapAlgHom f)
def graphRing (f:A→ₐ[ℂ]O) (z:FractionRing O):Subalgebra ℂ (FractionRing O):=(insertRatio f z).range
abbrev graphGen (f:A→ₐ[ℂ]O) (z:FractionRing O) (p:A[X]):graphRing f z:=(insertRatio f z).rangeRestrict p
abbrev localRes:O→ₐ[ℂ]ResidueField O:=IsScalarTower.toAlgHom ℂ O (ResidueField O)

/-- The actual affine pencil chart, over an affine domain A inside its
normal local ring O. Even if both generators vanish at the closed point,
the special graph contains the entire affine line over the residue. -/
theorem fibre_map (f:A→ₐ[ℂ]O) (z:FractionRing O) (bad:z∉range (algebraMap O _))
    (bad':z⁻¹∉range (algebraMap O _)):
    ∃θ:graphRing f z→ₐ[ℂ](ResidueField O)[X],
      θ (graphGen f z X)=X ∧ ∀a:A,θ (graphGen f z (C a))=C (residue O (f a)):=by
  letI : Infinite (ResidueField O):=Infinite.of_injective (algebraMap ℂ _) (algebraMap ℂ _).injective
  let F:=insertRatio f z
  let H:=mapAlgHom (localRes.comp f)
  have k:RingHom.ker F.rangeRestrict.toRingHom≤RingHom.ker H.toRingHom:=by
    intro p hp
    have zero:aeval z (p.map f.toRingHom)=0:=congrArg Subtype.val (show F.rangeRestrict p=0 from hp)
    have rel:=primitive_relation z bad bad' (p.map f.toRingHom) zero
    change p.map (localRes.comp f).toRingHom=0
    rw [map_map] at rel;exact rel
  let θ:=AlgHom.liftOfSurjective F.rangeRestrict F.rangeRestrict_surjective H k
  have e (p:A[X]):θ (graphGen f z p)=H p:=AlgHom.liftOfSurjective_apply _ _ _ _ _
  exact ⟨θ,(e X).trans (map_X _),fun a=>(e (C a)).trans (map_C ..)⟩

abbrev specialGen {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    (Q:Ideal (integralClosure S (FractionRing S))) [Q.IsPrime] (a:S):Q.ResidueField:=
  (IsScalarTower.toAlgHom ℂ S Q.ResidueField) a

private theorem norm_res_ker {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    (Q:Ideal (integralClosure S (FractionRing S))) [Q.IsPrime] :
    RingHom.ker (IsScalarTower.toAlgHom ℂ S Q.ResidueField).toRingHom=Q.comap (algebraMap S _) :=by
  let N:=integralClosure S (FractionRing S)
  apply Ideal.ext;intro a
  change algebraMap S Q.ResidueField a=0 ↔ _
  rw [IsScalarTower.algebraMap_apply S N Q.ResidueField,Ideal.algebraMap_residueField_eq_zero];rfl

/-- Normalize this actual graph and take the generic exceptional
component. Its local ring is a DVR; on its residue the pencil
coordinate is transcendental. -/
theorem exceptional_prime [Algebra.FiniteType ℂ A] (f:A→ₐ[ℂ]O) (fi:Function.Injective f)
    (z:FractionRing O) (bad:z∉range (algebraMap O _)) (bad':z⁻¹∉range (algebraMap O _))
    (s:A) (s0:s≠0) (special:residue O (f s)=0) (dim:trdeg ℂ (FractionRing O)≤2):
    let S:=graphRing f z
    let N:=integralClosure S (FractionRing S)
    let time:=graphGen f z (C s)
    ∃Q:Ideal N,∃hp:Q.IsPrime,Q.height=1 ∧ IsDiscreteValuationRing (Localization.AtPrime Q) ∧
      algebraMap S N time∈Q ∧ Transcendental ℂ (specialGen Q (graphGen f z X)):=by
  let S:=graphRing f z;let N:=integralClosure S (FractionRing S)
  let t:=graphGen f z (C s);let h:=graphGen f z X
  obtain ⟨G,xG,ac⟩:=fibre_map f z bad bad'
  let L:=FractionRing (ResidueField O)[X]
  let θ:S→ₐ[ℂ]L:=(IsScalarTower.toAlgHom ℂ (ResidueField O)[X] L).comp G
  have th:Transcendental ℂ (θ h):=by
    have tr:Transcendental (ResidueField O) (X:(ResidueField O)[X]):=transcendental_X _
    have trc:Transcendental ℂ (X:(ResidueField O)[X]):=tr.of_tower_top ℂ
    change Transcendental ℂ (algebraMap (ResidueField O)[X] L (G h))
    rw [xG]
    exact fun alg=>trc ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℂ _ L) (IsFractionRing.injective _ _)).mp alg)
  have tn:t≠0:=by
    intro zz
    have v:algebraMap O (FractionRing O) (f s)=0:=by
      have vv:=congrArg Subtype.val zz
      change aeval z ((C s).map f.toRingHom)=0 at vv
      rw [map_C,aeval_C] at vv;exact vv
    exact s0 (fi (((IsFractionRing.injective _ _) (v.trans (map_zero _).symm)).trans (map_zero _).symm))
  have tG:θ t=0:=by change algebraMap _ L (G t)=0;rw [ac,special,C_0,map_zero]
  haveI:Algebra.FiniteType ℂ S:=Algebra.FiniteType.of_surjective (insertRatio f z).rangeRestrict (insertRatio f z).rangeRestrict_surjective
  let v:Fin 1→S:=fun _=>h
  have indep:AlgebraicIndependent ℂ (θ∘v):=by
    exact algebraicIndependent_unique_type_iff.mpr th
  have bd (m:ℕ) (u:Fin m→S) (hi:AlgebraicIndependent ℂ u):m≤1+1:=by
    have H:=((hi.map' (f:=S.val) Subtype.val_injective).cardinalMk_le_trdeg).trans dim
    simpa using H
  obtain ⟨mn,_⟩:=actual_center θ t tn tG v indep bd
  obtain ⟨Q,pr,eq,mu,ht,dv⟩:=normalized_peak t tn (RingHom.ker θ.toRingHom) mn
  letI:Q.IsPrime:=pr
  let ι:S→ₐ[ℂ]Q.ResidueField:=IsScalarTower.toAlgHom ℂ S _
  have ker:RingHom.ker ι.toRingHom=RingHom.ker θ.toRingHom:=by
    exact (norm_res_ker Q).trans eq
  have trn:Transcendental ℂ (ι h):=by
    intro alg;apply th
    obtain ⟨p,pn,pe⟩:=alg
    refine ⟨p,pn,?_⟩
    change aeval (θ h) p=0
    rw [aeval_algHom_apply θ h p]
    change aeval h p∈RingHom.ker θ.toRingHom
    rw [←ker];change ι (aeval h p)=0
    rw [←aeval_algHom_apply ι h p];exact pe
  exact ⟨Q,pr,ht,dv,mu.1.2 (Ideal.mem_span_singleton_self _),trn⟩
end EAC.ResultI.Pivot15.Pencil
end
