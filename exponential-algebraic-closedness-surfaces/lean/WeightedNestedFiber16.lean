module
public import WeightedNestedCut16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
abbrev baseRing (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n):=Algebra.adjoin ℂ (range (slowTuple q A))
abbrev includeCoeffs (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(m:ℕ):=
    mapRingHom (RowZ m) (algebraMap (baseRing q A) (slowField q A))
abbrev fiberIdeal (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n):=
    RingHom.ker ((relativeEval hq hc A C).toRingHom.comp (includeCoeffs q A m))
def DefinedAway (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)(F:LaurentRing (slowField q A) m):Prop:=
    ∃f:LaurentOver (baseRing q A) m,∃c d:baseRing q A,c≠0 ∧d≠0 ∧
    includeCoeffs q A m f=single 0 (algebraMap _ (slowField q A) c)*F ∧
    ∀(E:Type) [Field E](ω:baseRing q A→+*E),ω d≠0 →
      (fiberIdeal hq hc A C).map (mapRingHom (RowZ m) ω)=Ideal.span {mapRingHom _ ω f} ∧
      (mapRingHom _ ω f).coeff.support=F.coeff.support
theorem fiber_on_principal (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)(F:LaurentRing (slowField q A) m)
    (gen:∀u,relativeEval hq hc A C u=0 ↔ F∣u):DefinedAway hq hc A C F:=by
  let B:=baseRing q A
  letI:Algebra.FiniteType ℂ B:=Algebra.FiniteType.adjoin_of_finite (finite_range _)
  letI:IsNoetherianRing B:=Algebra.FiniteType.isNoetherianRing ℂ B
  letI:Algebra.FiniteType B (LaurentOver B m):=AddMonoidAlgebra.finiteType_of_fg B (RowZ m)
  letI:IsNoetherianRing (LaurentOver B m):=Algebra.FiniteType.isNoetherianRing B _
  exact spread_kernel (A:=B) (relativeEval hq hc A C).toRingHom F gen
end EAC.ResultI.Weighted15.Block16
end
