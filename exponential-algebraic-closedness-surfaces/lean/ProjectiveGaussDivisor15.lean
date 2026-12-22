module
public import ProjectivePeakNormalization15
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
@[expose] public section
noncomputable section
open Set Polynomial IsLocalRing IsDiscreteValuationRing
open scoped nonZeroDivisors
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable (D:Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
abbrev cut:Ideal D[X]:=(maximalIdeal D).map C
abbrev DivRing:=Localization.AtPrime (cut D)
theorem gauss_DVR (π:D) (irr:Irreducible π):
    let O:=DivRing D
    let f:=algebraMap D[X] O
    IsDiscreteValuationRing O ∧ IsUnit (f X) ∧ Irreducible (f (C π*X)) := by
  let P:=cut D
  let O:=DivRing D
  let f:=algebraMap D[X] O
  have pe:P=Ideal.span {C π}:=by change (maximalIdeal D).map C=_;rw [irr.maximalIdeal_eq,Ideal.map_span];simp
  have pn:C π≠0:=C_ne_zero.mpr irr.ne_zero
  have min:P∈(Ideal.span {C π}).minimalPrimes:=by rw [←pe];exact ⟨⟨inferInstance,le_rfl⟩,fun I h _=>h.2⟩
  have ht:P.height=1:=le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ min)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr pn)).trans (Ideal.height_mono min.1.2))
  haveI dvr:IsDiscreteValuationRing O:=normalized_local_isDVR P ht
  have xu:IsUnit (f X):=by
    apply IsLocalization.map_units O (⟨X,?_⟩:P.primeCompl)
    intro z;have b:1∈maximalIdeal D:=by simpa only [coeff_X_one] using (Ideal.mem_map_C_iff.mp z 1)
    exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).mpr b)
  have ir:Irreducible (f (C π)):=by
    apply (irreducible_iff_uniformizer _).mpr
    rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P O,pe,Ideal.map_span];simp [f]
  refine ⟨dvr,xu,?_⟩;rw [map_mul];exact (irreducible_mul_isUnit xu).mpr ir

def fibrePoly : (ResidueField D)[X]→+*(cut D).ResidueField :=
  (algebraMap (D[X] ⧸ cut D) (cut D).ResidueField).comp
    (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal D)).toRingHom
theorem fibre_inj:Function.Injective (fibrePoly D):=
  (cut D).injective_algebraMap_quotient_residueField.comp
    (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal D)).injective
theorem fibre_eq (p:D[X]):fibrePoly D (p.map (residue D))=algebraMap D[X] (cut D).ResidueField p:=by
  change algebraMap (D[X] ⧸ cut D) (cut D).ResidueField ((Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal D)) (p.map _))=_
  rw [show residue D=Ideal.Quotient.mk (maximalIdeal D) from rfl,Ideal.polynomialQuotientEquivQuotientPolynomial_map_mk]
  rfl
end EAC.ResultI.Pivot15.Gauss
end
