module
public import ProjectiveSlowCoefficients15
public import ProjectiveBankEquality15
@[expose] public section
noncomputable section
open Set IsLocalRing IsDiscreteValuationRing Polynomial Algebra
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable {D:Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra ℂ D] {n m:ℕ}
set_option maxHeartbeats 1800000
theorem nonconstant_dilation {l:ℕ} (hl:0<l) (v:ResidueField D) (nv:v≠0):
    Transcendental ℂ (coeffMap D v*(fibreVar D)^l):=by
  let L:=ResidueField D;let F:=(cut D).ResidueField
  letI : Algebra L F:=(coeffMap D).toAlgebra
  letI : IsScalarTower ℂ L F:=IsScalarTower.of_algebraMap_eq fun c=>(tower_base (D:=D) c).symm
  let f:L[X]→ₐ[L]F:=⟨fibrePoly D,fun _=>rfl⟩
  have xt:Transcendental L (fibreVar D):=by
    rw [←fibre_var];exact fun alg=>(Polynomial.transcendental_X L) ((isAlgebraic_algHom_iff f (fibre_inj D)).mp alg)
  apply Transcendental.of_tower_top ℂ (L:=L)
  intro h;apply xt.pow hl
  have co:IsAlgebraic L (algebraMap L F v⁻¹):=isAlgebraic_algebraMap _
  have eq:algebraMap L F v⁻¹*(coeffMap D v*(fibreVar D)^l)=(fibreVar D)^l:=by
    change coeffMap D v⁻¹*(coeffMap D v*(fibreVar D)^l)=_
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ nv,map_one,one_mul]
  exact eq ▸ co.mul h

abbrev weights (n m k l:ℕ):Fin (n+m)→ℕ:=Fin.append (fun _:Fin n=>l) (fun _:Fin m=>k)
/-- An actual rank-two, order-one point of the normalized two-rate chart.
The definitions of the chart and all its generators are fixed here. -/
def ScaledPlace (u:Fin n→D) (row:Fin m→D) (a b:Fin n) (s:D) (l:ℕ):Prop:=
  ∃π:D,Irreducible π ∧ ∃k:ℕ,0<k ∧ k<l ∧ ∃c:Fin n→D,∃d:Fin m→D,
  (∀i,algebraMap D (FractionRing D) (c i)=(algebraMap D (FractionRing D) π)^l*
        (algebraMap D (FractionRing D) (u i)/algebraMap D (FractionRing D) s)) ∧
  (∀j,algebraMap D (FractionRing D) (d j)=(algebraMap D (FractionRing D) π)^k*
        (algebraMap D (FractionRing D) (row j)/algebraMap D (FractionRing D) s)) ∧
  let w:=weights n m k l;let e:=Fin.append c d
  let A:=chart π w e
  let t:=gen π w e 0;let z:=![gen π w e (a.castAdd m).succ,gen π w e (b.castAdd m).succ]
  let ι:=normInclude (K:=ℂ) (R:=A)
  ∃θ:NormRing ℂ A→ₐ[ℂ](cut D).ResidueField,
    (∀j,θ (ι (gen π w e j.succ))=coeffMap D (residue D (e j))*(fibreVar D)^(w j)) ∧
    (∃j:Fin m,Transcendental ℂ (θ (ι (gen π w e (j.natAdd n).succ)))) ∧
    (let Q:=RingHom.ker θ.toRingHom
     letI:Q.IsPrime:=RingHom.ker_isPrime _
     Q∈(Ideal.span {ι t}).minimalPrimes ∧ Q.height=1 ∧ IsDiscreteValuationRing (Localization.AtPrime Q) ∧
       Irreducible (algebraMap _ (Localization.AtPrime Q) (ι t)) ∧ PhysicalEtaleOpen Q (ι∘z) (ι t))

theorem place_or_regular (u:Fin n→D) (row:Fin m→D) (a b:Fin n) (s:D) (l:ℕ)
    (deg:trdeg ℂ D≤2) (lp:0<l) (sl:addVal D s=l) (one:u a=1)
    (moving:Transcendental ℂ (residue D (u b)/residue D (u a))) (van:∀j,residue D (row j)=0):
    (∀i,s∣row i) ∨ ScaledPlace u row a b s l:=by
  classical
  by_cases polar:∀j,s∣row j
  · exact Or.inl polar
  obtain ⟨π,irr⟩:=exists_irreducible D
  obtain ⟨k,kp,kl,c,d,ce,de,cn,mov,j,dn⟩:=coefficients π irr s l sl u a b one moving row van polar
  let w:=weights n m k l;let e:=Fin.append c d
  have en:residue D (e (a.castAdd m))≠0:=by simpa [e] using cn
  have mv:Transcendental ℂ (residue D (e (b.castAdd m))/residue D (e (a.castAdd m))):=by simpa [e] using mov
  obtain ⟨θ,eval,geo⟩:=scaled_etale π irr w e deg (a.castAdd m) (b.castAdd m) l lp (by simp [w,weights]) (by simp [w,weights]) en mv
  refine Or.inr ⟨π,irr,k,kp,kl,c,d,ce,de,θ,eval,⟨j,?_⟩,geo⟩
  rw [eval];simpa [w,e,weights] using nonconstant_dilation kp (residue D (d j)) dn
end EAC.ResultI.Pivot15.Gauss
end
