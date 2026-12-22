module
public import ProjectiveGaussEtale15
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
@[expose] public section
noncomputable section
open Set Polynomial Algebra Cardinal IsLocalRing
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable {D:Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra ℂ D] {n:ℕ}
def scaled (π:D) (w:Fin n→ℕ) (c:Fin n→D) : Fin (n+1)→D[X]:=
  Fin.cons (C π*X) (fun j=>C (c j)*X^(w j))
abbrev chart (π:D) (w:Fin n→ℕ) (c:Fin n→D):=Algebra.adjoin ℂ (range (scaled π w c))
def gen (π:D) (w:Fin n→ℕ) (c:Fin n→D) (j:Fin (n+1)):chart π w c:=
  ⟨_,Algebra.subset_adjoin (mem_range_self j)⟩
theorem rank_bound {B:Type} [CommRing B] [IsDomain B] [Algebra ℂ B] (f:B→ₐ[ℂ]D[X]) (fi:Function.Injective f)
    (deg:trdeg ℂ D≤2) (m:ℕ) (v:Fin m→FractionRing B) (ind:AlgebraicIndependent ℂ v):m≤3:=by
  have fb:trdeg ℂ (FractionRing B)=trdeg ℂ B:=by
    rw [←trdeg_add_eq ℂ B,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=FractionRing B) (nonZeroDivisors B)),add_zero]
  have pb:trdeg ℂ D[X]=trdeg ℂ D+1:=by rw [←trdeg_add_eq ℂ D,Polynomial.trdeg_of_isDomain]
  have h: (#(Fin m))≤(3:Cardinal):=calc
    _ ≤ trdeg ℂ (FractionRing B):=ind.cardinalMk_le_trdeg
    _ = trdeg ℂ B:=fb
    _ ≤ trdeg ℂ D[X]:=trdeg_le_of_injective f fi
    _ = trdeg ℂ D+1:=pb
    _ ≤ 2+1:=add_le_add_left deg _
    _ = 3:=by norm_num
  simpa using h
theorem scaled_etale (π:D) (irr:Irreducible π) (w:Fin n→ℕ) (c:Fin n→D)
    (deg:trdeg ℂ D≤2) (a b:Fin n) (l:ℕ) (lp:0<l) (wa:w a=l) (wb:w b=l)
    (ca:residue D (c a)≠0) (moving:Transcendental ℂ (residue D (c b)/residue D (c a))):
    let A:=chart π w c
    let t:=gen π w c 0
    let z:=![gen π w c a.succ,gen π w c b.succ]
    let ι:=normInclude (K:=ℂ) (R:=A)
    ∃θ:NormRing ℂ A→ₐ[ℂ](cut D).ResidueField,
      (∀j,θ (ι (gen π w c j.succ))=coeffMap D (residue D (c j))*(fibreVar D)^(w j)) ∧
      (let Q:=RingHom.ker θ.toRingHom
       letI:Q.IsPrime:=RingHom.ker_isPrime _
       Q∈(Ideal.span {ι t}).minimalPrimes ∧ Q.height=1 ∧ IsDiscreteValuationRing (Localization.AtPrime Q) ∧
       Irreducible (algebraMap _ (Localization.AtPrime Q) (ι t)) ∧ PhysicalEtaleOpen Q (ι∘z) (ι t)):=by
  let A:=chart π w c;let N:=NormRing ℂ A;let ι:=normInclude (K:=ℂ) (R:=A)
  let O:=DivRing D
  obtain ⟨dv,_,ir⟩:=gauss_DVR D π irr
  letI:IsDiscreteValuationRing O:=dv
  letI:Algebra.FiniteType ℂ A:=Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let f:A→ₐ[ℂ]O:=(IsScalarTower.toAlgHom ℂ D[X] O).comp (chart π w c).val
  have fi:Function.Injective f:=(FaithfulSMul.algebraMap_injective D[X] O).comp Subtype.val_injective
  let t:A:=gen π w c 0
  let z:Fin 2→A:=![gen π w c a.succ,gen π w c b.succ]
  have e (j):residue O (f (gen π w c j.succ))=coeffMap D (residue D (c j))*fibreVar D^(w j):=by
    change algebraMap D[X] (cut D).ResidueField (C (c j)*X^(w j))=_
    rw [map_mul,map_pow,coeffMap_res];rfl
  have ind:AlgebraicIndependent ℂ (fun j=>residue O (f (z j))):=by
    convert dilation_rank lp (residue D (c a)) (residue D (c b)) ca moving using 1
    funext j;fin_cases j
    · exact (e a).trans (wa ▸ rfl)
    · exact (e b).trans (wb ▸ rfl)
  obtain ⟨θ,ae,details⟩:=normalized_etale f fi t ir z ind (rank_bound (chart π w c).val Subtype.val_injective deg)
  exact ⟨θ,fun j=>(ae _).trans (e j),details⟩
end EAC.ResultI.Pivot15.Gauss
end
