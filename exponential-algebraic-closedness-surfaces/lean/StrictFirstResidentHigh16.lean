module
public import StrictFirstOriginalHigh16
public import StrictFirstPhysicalReadout16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}
theorem high_from_minor (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(c:ℂ)(B:Rows k n)[(coordIdeal (addClosure V)).IsPrime]
    {F:Type}[Field F][Algebra F (Jfield V)] (δ:Derivation F (Jfield V) (Jfield V))
    (ok:∀p,CorrectAt (sigmaMap w c) (Qread w) δ (fun _=>Mero.D) (fun _=>1) p)(Q:LaurentRing (Jfield V) k){N:ℕ}(pos:0<N)(J:Fin N≃↥Q.coeff.support)(ne:(jetMatrix δ (originalArg (addClosure V) B) Q J).det≠0):LargeJet w c B Q:=by
  let a:=originalArg (addClosure V) B
  refine ⟨N,pos,J,?_⟩
  let σ:Family w c→Ring w→+*Mero.M:=sigmaMap w c
  let P:(x:Jfield V)→Display (S:=Ring w) (physicalMap (CoordRing (addClosure V))).toRingHom x:=Qread w
  let eng:=@plain_rows (Jfield V) (Ring w) Mero.M F (Family w c) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance σ (physicalMap (CoordRing (addClosure V))).toRingHom P (physicalMap_inj (CoordRing (addClosure V))) δ (fun _=>Mero.D)
  have eng₂:=@eng ok k N a Q J (tagMap w c B)
  have eq:=eng₂ (fun r=>by exact log_read w c B r)
  exact @deep_jet n k V w inferInstance c (Jfield V) inferInstance (physicalMap (CoordRing (addClosure V))).toRingHom P B Q (physicalMap_inj (CoordRing (addClosure V))) N pos J (jetMatrix δ a Q J) ne eq
end EAC.ResultI.Weighted15.Leaf16.First
end




