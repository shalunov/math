module
public import ProjectiveGaussDivisor15
public import WeightedBoundaryDirection15
@[expose] public section
noncomputable section
open Set Polynomial IsLocalRing
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable {D:Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra ℂ D]
def coeffMap (D:Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] :
    ResidueField D→+*(cut D).ResidueField:=(fibrePoly D).comp C
theorem coeffMap_res (x:D):coeffMap D (residue D x)=algebraMap D[X] (cut D).ResidueField (C x):=by
  simpa [coeffMap] using fibre_eq D (C x)
theorem tower_base (c:ℂ):coeffMap D (algebraMap ℂ (ResidueField D) c)=algebraMap ℂ (cut D).ResidueField c:=by
  change coeffMap D (residue D (algebraMap ℂ D c))=_
  rw [coeffMap_res];rfl
def fibreVar (D:Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] : (cut D).ResidueField:=
  algebraMap D[X] _ X
theorem fibre_var:fibrePoly D X=fibreVar D:=by simpa [fibreVar] using fibre_eq D X
/-- The additional Gauss direction is independent of the actual residue
field. No coefficient-field embedding in the original DVR is necessary. -/
theorem dilation_rank {l:ℕ} (hl:0<l) (v w:ResidueField D) (nv:v≠0) (tr:Transcendental ℂ (w/v)):
    AlgebraicIndependent ℂ (![coeffMap D v * (fibreVar D)^l, coeffMap D w * (fibreVar D)^l]:
      Fin 2→(cut D).ResidueField) :=by
  let L:=ResidueField D;let F:=(cut D).ResidueField
  letI : Algebra L F:=(coeffMap D).toAlgebra
  letI : IsScalarTower ℂ L F:=IsScalarTower.of_algebraMap_eq fun c=>(tower_base (D:=D) c).symm
  let f:L[X]→ₐ[L]F:=⟨fibrePoly D,fun _=>rfl⟩
  have xt:Transcendental L (fibreVar D):=by
    rw [←fibre_var];exact fun alg=>(Polynomial.transcendental_X L) ((isAlgebraic_algHom_iff f (fibre_inj D)).mp alg)
  let x:=coeffMap D v*(fibreVar D)^l
  have tn:Transcendental L x:=by
    intro alg;apply xt.pow hl
    have coeff:IsAlgebraic L (algebraMap L F v⁻¹):=isAlgebraic_algebraMap _
    have eq:algebraMap L F v⁻¹*x=(fibreVar D)^l:=by
      change coeffMap D v⁻¹*(coeffMap D v*(fibreVar D)^l)=_
      rw [←mul_assoc,←map_mul,inv_mul_cancel₀ nv,map_one,one_mul]
    exact eq ▸ coeff.mul alg
  have h:=independent_dilates (K:=ℂ) x tn (w/v) tr
  have eq:x*algebraMap L F (w/v)=coeffMap D w*(fibreVar D)^l:=by
    change (coeffMap D v * (fibreVar D)^l)*coeffMap D (w/v)=_
    rw [mul_right_comm,←map_mul,show v*(w/v)=w by field_simp]
  rwa [eq] at h
end EAC.ResultI.Pivot15.Gauss
end
