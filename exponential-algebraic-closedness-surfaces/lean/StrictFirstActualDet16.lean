module
public import StrictFirstFiniteDet16
public import StrictFirstActualValues16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k N:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
abbrev valOn (Q:LaurentRing (Jfield V) k)(j:Family w c):ℂ→ℂ:=j.2.value (g:=(physicalMap (CoordRing (addClosure V))).toRingHom) (Qread w) B Q
theorem det_as_functions (Q:LaurentRing (Jfield V) k)(off:Row k)(C:Fin N→LaurentRing (Jfield V) k)(j:Family w c)
    (eq:readL w c B Q j=tagMap w c B j (.ofAdd off)*det (ordinaryWronskian Mero.D fun i=>readL w c B (C i) j)):
    valOn w c B Q j=ᶠ[𝓝[≠] (0:ℂ)] (fun t=>Complex.exp (j.2.η t (regRow _ (rowBlock B off)))*actual (fun i=>valOn w c B (C i) j) t):=by
  have re(T:LaurentRing (Jfield V) k):(readL w c B T j).val=Mero.raw (valOn w c B T j):=j.2.raw_value (Qread w) B T
  apply Mero.eq_germ.mp;rw [←re,eq];change (tagMap w c B j (.ofAdd off)).val*(det (ordinaryWronskian Mero.D fun i=>readL w c B (C i) j)).val=_
  rw [OldArc.raw_wronskian _ _ (fun i=>re (C i))];rfl
end EAC.ResultI.Weighted15.Leaf16.First
end
