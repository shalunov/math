module
public import ProjectivePencilPrime15
public import ProjectivePencilCrossing15
public import ProjectivePeakCoordinates15
@[expose] public section
noncomputable section
open Set Polynomial IsLocalRing Algebra
namespace EAC.ResultI.Pivot15.Pencil
open Weighted15
variable {A O:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsIntegrallyClosed O] [Algebra ℂ O]
set_option maxHeartbeats 900000
theorem normal_local_deg {B F:Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Field F] [Algebra ℂ F]
    (φ:B→ₐ[ℂ]F) (fi:Function.Injective φ) (Q:Ideal (integralClosure B (FractionRing B))) [Q.IsPrime]:
    trdeg ℂ (Localization.AtPrime Q)≤trdeg ℂ F:=by
  let N:=integralClosure B (FractionRing B)
  let G:FractionRing B→ₐ[ℂ]F:=IsFractionRing.liftAlgHom fi
  let Nf:N→ₐ[ℂ]F:=G.comp (normalizationOver ℂ B).val
  have ni:Function.Injective Nf:=G.injective.comp Subtype.val_injective
  let T:=Localization.AtPrime Q
  have nz (b:Q.primeCompl):IsUnit (Nf b):=isUnit_iff_ne_zero.mpr (fun e=>
    b.property ((ni (e.trans (map_zero _).symm)).symm ▸ Q.zero_mem))
  let f:T→ₐ[ℂ]F:=IsLocalization.liftAlgHom nz
  have si:Function.Injective f:=by
    apply (IsLocalization.lift_injective_iff _).mpr;intro x y
    exact (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors).eq_iff.trans ni.eq_iff.symm
  exact trdeg_le_of_injective f si

def AtDivisor {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] (t y z:S) (l:ℕ) (Q:Ideal (integralClosure S (FractionRing S))) [Q.IsPrime]:Prop:=
  let T:=Localization.AtPrime Q
  let v:=algebraMap S T
  Q.height=1 ∧ trdeg ℂ T≤2 ∧ v t≠0 ∧ residue T (v t)=0 ∧ (v y)^l=v t*v z ∧ Transcendental ℂ (residue T (v z))
private theorem divspec {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] {F:Type} [Field F] [Algebra ℂ F]
    (j:S→ₐ[ℂ]F) (ji:Function.Injective j) (dim:trdeg ℂ F≤2) (Q:Ideal (integralClosure S (FractionRing S))) [Q.IsPrime]
    (ht:Q.height=1) (t y z:S) (l:ℕ) (tn:t≠0) (mem:algebraMap S _ t∈Q) (rel:y^l=t*z) (tr:Transcendental ℂ (specialGen Q z)):
    AtDivisor t y z l Q:=by
  let N:=integralClosure S (FractionRing S);let T:=Localization.AtPrime Q;let v:=algebraMap S T
  have ii:Function.Injective (algebraMap S N):=fun x y e=>(IsFractionRing.injective S (FractionRing S)) (congrArg Subtype.val e)
  have ti:v t≠0:=by
    change algebraMap S T t≠0;rw [IsScalarTower.algebraMap_apply S N T];intro e
    exact tn (ii (((FaithfulSMul.algebraMap_injective N T) (e.trans (map_zero _).symm)).trans (map_zero _).symm))
  have tz:residue T (v t)=0:=by
    change algebraMap S Q.ResidueField t=0
    rw [IsScalarTower.algebraMap_apply S N Q.ResidueField];exact Ideal.algebraMap_residueField_eq_zero.mpr mem
  exact ⟨ht,(normal_local_deg j ji Q).trans dim,ti,tz,(map_pow v y l).symm.trans ((congrArg v rel).trans (map_mul v t z)),tr⟩
theorem crossing_at_point [Algebra.FiniteType ℂ A] [IsNoetherianRing O]
    (f:A→ₐ[ℂ]O) (fi:Function.Injective f) (s q:A) (sn:s≠0) (s0:residue O (f s)=0)
    (q0:residue O (f q)=0) (P:Ideal O) [P.IsPrime] (sp:f s∈P) (qp:f q∉P) (dim:trdeg ℂ (FractionRing O)≤2):
    ∃l:ℕ,2<l ∧
    let h:FractionRing O:=(algebraMap O _ (f q))^l/algebraMap O _ (f s)
    let S:=graphRing f h
    let N:=integralClosure S (FractionRing S)
    ∃Q:Ideal N,∃pr:Q.IsPrime,∃dv:IsDiscreteValuationRing (Localization.AtPrime Q),
      AtDivisor (graphGen f h (C s)) (graphGen f h (C q)) (graphGen f h X) l Q:=by
  have fs:f s≠0:=fun z=>sn (fi (z.trans (map_zero _).symm))
  obtain ⟨l,lh,b1,b2⟩:=crossing_ratio (f s) (f q) fs (by simpa only [←residue_ne_zero_iff_isUnit,not_not] using q0) P sp qp
  let F:=FractionRing O;let i:=algebraMap O F
  let h:F:=i (f q)^l/i (f s)
  let S:=graphRing f h;let N:=integralClosure S (FractionRing S)
  obtain ⟨Q,pr,ht,dv,mem,tr⟩:=exceptional_prime f fi h b1 b2 s sn s0 dim
  letI:Q.IsPrime:=pr;let T:=Localization.AtPrime Q
  letI:IsDiscreteValuationRing T:=dv
  let v:=algebraMap S T
  let t:=graphGen f h (C s);let y:=graphGen f h (C q);let z:=graphGen f h X
  have cval (a:A):((graphGen f h (C a)):F)=i (f a):=by change aeval h ((C a).map f.toRingHom)=_;rw [map_C,aeval_C];rfl
  have xval:(z:F)=h:=by change aeval h (X.map f.toRingHom)=_;rw [map_X,aeval_X]
  have is0:i (f s)≠0:=fun e=>fs ((IsFractionRing.injective O F) (e.trans (map_zero _).symm))
  have rel:y^l=t*z:=by apply Subtype.ext;change (y:F)^l=(t:F)*(z:F);rw [cval,cval,xval];dsimp [h];field_simp
  have tn:t≠0:=fun e=>is0 ((cval s).symm.trans (congrArg Subtype.val e))
  exact ⟨l,lh,Q,pr,dv,divspec S.val Subtype.val_injective dim Q ht t y z l tn mem rel tr⟩
end EAC.ResultI.Pivot15.Pencil
end
