module
public import ProjectivePeakResidue15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial Weighted15
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
/-- The actual divisorial valuation from the finite normalization, its
nonconstant projective residue, and its physical (signed) pole comparison.
The same Q is used for every coordinate and every integer row. -/
theorem original_peak_orders (hv:Irred V) (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    let X:Set (Vec (n+1)):=totalChart V a
    let A:=CoordRing X
    letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
    let N:=integralClosure A (FractionRing A)
    ∃Q:Ideal N,∃pr:Q.IsPrime,∃dvr:IsDiscreteValuationRing (Localization.AtPrime Q),
      let T:=Localization.AtPrime Q
      let m:=algebraMap A T
      let s:=m (variableAt X 0)
      let u:=fun j:Fin n=>m (variableAt X j.succ)
      let residue:=IsLocalRing.residue T
      let x:=fun j=>algebraMap T (FractionRing T) (u j)/algebraMap T (FractionRing T) s
      Q.height=1 ∧ Q.comap (algebraMap A N)=RingHom.ker (restrictCoord (peak_geometry h a some).1).toRingHom ∧
      u a=1 ∧ (∃b,residue (u b)≠0 ∧ Transcendental ℂ (residue (u b)/residue (u a))) ∧
      ∃l:ℕ,0<l ∧ IsDiscreteValuationRing.addVal T s=l ∧ HasPole T (x a) l ∧
      (∀j,x j=0 ∨ ∃k≤(l:ℤ),HasPole T (x j) k) ∧
      ∀row:Fin n→ℤ,(∀z∈D,∑j,(row j:ℂ)*z j=0)→
        (∑j,(row j:FractionRing T)*x j)=0 ∨ ∃k<(l:ℤ),HasPole T (∑j,(row j:FractionRing T)*x j) k:=by
  classical
  let X:Set (Vec (n+1)):=totalChart V a
  let A:=CoordRing X
  letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
  let N:=integralClosure A (FractionRing A)
  obtain ⟨_,Q,pr,eq,mu,ht,dv⟩:=actual_peak hv h a some
  letI:Q.IsPrime:=pr
  let T:=Localization.AtPrime Q
  letI:IsDiscreteValuationRing T:=dv
  let m:=algebraMap A T
  let u:=fun j:Fin n=>m (variableAt X j.succ)
  let s:=m (variableAt X 0)
  obtain ⟨θ,te,ker⟩:=peak_residue Q
  have res (b:A):θ b=IsLocalRing.residue T (m b):=(te b).trans rfl
  obtain ⟨ι,inj,ev⟩:=tail_embedding (Y:=StrictInitial.chart D a) (peak_geometry h a some).1 θ (ker.trans eq)
  have eu (j):ι (variableAt (StrictInitial.chart D a) j)=IsLocalRing.residue T (u j):=(ev j).trans (res _)
  have unit:u a=1:=by change m (variableAt X a.succ)=1;rw [show variableAt X a.succ=1 from total_unit h a some,map_one]
  obtain ⟨_,b,bn,bb⟩:=pulled_direction h a some ι inj
  change ι (variableAt _ b)≠0 at bn
  change Transcendental ℂ (ι (variableAt _ b)/ι (variableAt _ a)) at bb
  rw [eu] at bn;rw [eu,eu] at bb
  have inQ:algebraMap A N (variableAt X 0)∈Q:=mu.1.2 (Ideal.mem_span_singleton_self _)
  have zero:IsLocalRing.residue T s=0:=by rw [←res,te];exact Ideal.algebraMap_residueField_eq_zero.mpr inQ
  have sn:s≠0:=by
    have hi:Function.Injective (algebraMap A N):=fun x y e=>(IsFractionRing.injective A (FractionRing A)) (congrArg Subtype.val e)
    change algebraMap A T (variableAt X 0)≠0
    rw [IsScalarTower.algebraMap_apply A N T]
    exact fun z=>(physical_prime hv h a some).2 (hi ((FaithfulSMul.algebraMap_injective N T) (z.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  have fin:IsDiscreteValuationRing.addVal T s≠⊤:=by simpa only [ne_eq,IsDiscreteValuationRing.addVal_eq_top_iff] using sn
  obtain ⟨l,lv⟩:=ENat.ne_top_iff_exists.mp fin
  have pos:=positive_order ((IsLocalRing.residue_eq_zero_iff s).mp zero)
  rw [←lv] at pos
  have lp:0<l:=by exact_mod_cast pos
  obtain ⟨main,all,slow⟩:=physical_poles (K:=FractionRing T) u a unit s l lv.symm lp
  refine ⟨Q,pr,dv,ht,eq,unit,⟨b,bn,bb⟩,l,lp,lv.symm,main,all,?_⟩
  intro row kill;apply slow
  simpa only [←eu] using residue_kills (StrictInitial.chart D a) ι row (fun z hz=>kill z hz.1)
end EAC.ResultI.Pivot15
end
