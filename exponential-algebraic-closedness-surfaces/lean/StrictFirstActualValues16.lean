module
public import StrictFirstExponentialRead16
public import StrictFirstGeometricDerivative16
public import WeightedResidualGerms16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}{w:WeightedContact V}{c:ℂ}{z:Vec 3}
namespace PlaneArc
variable [(coordIdeal (addClosure V)).IsPrime] (j:PlaneArc w c z)
def value {J:Type}[Field J]{g:Ring w→+*J}(Q:∀a:J,Display (S:=Ring w) g a)(B:Rows k n)(P:LaurentRing J k)(t:ℂ):ℂ:=
  ∑r∈P.coeff.support,(Q (P.coeff r)).read (j.η t).toRingHom * Complex.exp (j.η t ((regRow _) (rowBlock B r)))
theorem hol_value {J:Type}[Field J]{g:Ring w→+*J}(Q:∀a:J,Display (S:=Ring w) g a)(B:Rows k n)(P:LaurentRing J k)
    (reg:∀r∈P.coeff.support,j.η 0 (Q (P.coeff r)).den≠0):AnalyticAt ℂ (j.value Q B P) 0:=by
  exact Finset.analyticAt_fun_sum _ (fun r hr=>((j.hol _).div (j.hol _) (reg r hr)).mul (j.hol _).cexp)
theorem at_coeff {J:Type}[Field J]{g:Ring w→+*J}{a:J}(Q:Display (S:=Ring w) g a)(ne:j.η 0 Q.den≠0):
    HasAt (Q.read (arcHom j.η j.hol).toRingHom) (Q.read (j.η 0).toRingHom):=by
  exact ⟨fun t=>j.η t Q.num/j.η t Q.den,(j.hol _).div (j.hol _) ne,rfl,rfl⟩
theorem raw_value {J:Type}[Field J]{g:Ring w→+*J}(Q:∀a:J,Display (S:=Ring w) g a)(B:Rows k n)(P:LaurentRing J k):
    (sLaurent (S:=Ring w) (g:=g) (fun j:Family w c=>(germMap w c j).toRingHom) Q (fun j=>arcChar j.2 B) P ⟨z,j⟩).val=Mero.raw (j.value (g:=g) Q B P):=by
  let u(r:Row k)(t:ℂ):ℂ:=(Q (P.coeff r)).read (j.η t).toRingHom*Complex.exp (j.η t ((regRow _) (rowBlock B r)))
  let v(r:Row k):Mero.M:=(Q (P.coeff r)).read (arcHom j.η j.hol).toRingHom*arcChar j B (.ofAdd r)
  have term(r:Row k):(v r).val=Mero.raw (u r):=rfl
  change Mero.ringAt.subtype (∑r∈P.coeff.support,v r)=germHom (𝓝[≠] (0:ℂ)) (fun t=>∑r∈P.coeff.support,u r t)
  rw [show (fun t=>∑r∈P.coeff.support,u r t)=∑r∈P.coeff.support,u r from by funext t;rw [Finset.sum_apply],map_sum,map_sum]
  exact Finset.sum_congr rfl fun r _=>term r
end PlaneArc
end EAC.ResultI.Weighted15.Leaf16.First
end



