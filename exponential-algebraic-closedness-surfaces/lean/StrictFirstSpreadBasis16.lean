module
public import StrictFirstSpreadChain16
public import StrictOriginalFirstCurve16
@[expose] public section
noncomputable section
open Set Filter Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Spread
variable {R K F E I:Type}[CommRing R][IsDomain R][Field F][Field K][Field E][Algebra F K][Algebra ℂ E][Algebra ℂ K][CharZero K]
theorem spread_on_basis (σ:I→R→+*E){g:R→+*K}(P:∀a:K,Display g a)(inj:Function.Injective g)
    (δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E){ι:Type}(v:ι→K)
    (basis:IsTranscendenceBasis ℂ v)(scal:∀c:ℂ,CorrectAt σ P δ D speed (algebraMap ℂ K c))
    (correct:∀i,CorrectAt σ P δ D speed (v i))(a:K):CorrectAt σ P δ D speed a:=by
  obtain ⟨S,ok⟩:=correctField σ P inj δ D speed
  let U:IntermediateField ℂ K:={carrier:=S,mul_mem':=S.mul_mem,add_mem':=S.add_mem,inv_mem':=fun _ h=>S.inv_mem h,algebraMap_mem':=fun c=>(ok _).mpr (scal c)}
  let T:=IntermediateField.adjoin ℂ (range v)
  have le:T≤U:=IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩;exact (ok _).mpr (correct i))
  have alg:=basis.isAlgebraic_field
  apply spread_algebraic σ P inj δ D speed T.toSubfield (fun v h=>(ok v).mp (le h))
  exact alg.isAlgebraic a
open Phase15 Return14 Normal14 StrictCone Freeze15
variable {n:ℕ}{V:Set (Point n)}
theorem physical_basis (sf:Surface V)(w:WeightedContact V)(base:w.onBase):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    IsTranscendenceBasis ℂ (physicalMap A ∘ paramPoly w S):=by
  let S:=addClosure V
  let pr:=Pivot15.additive_prime sf.1.2.1
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let A:=CoordRing S
  have ai:AlgebraicIndependent ℂ (physicalMap A ∘ paramPoly w S):=(physical_parameters_free sf w base).map' (f:=physicalMap A) (physicalMap_inj A)
  have degree:trdeg ℂ A≤2:=by simpa using coordinate_degree S pr (Pivot15.additive_upper sf.2.2.2)
  apply ai.isTranscendenceBasis_of_trdeg_le_of_finite
  rw [time_degree];exact (add_le_add_left degree 1).trans (by norm_num)
end EAC.ResultI.Weighted15.Leaf16.First
end


