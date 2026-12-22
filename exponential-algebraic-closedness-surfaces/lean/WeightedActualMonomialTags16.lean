module
public import WeightedSpatialJetReadout16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock Wronskian16 StrictCone
variable {R E:Type}[CommRing R][IsDomain R][Algebra ℂ R][Field E][Algebra ℂ E]{k:ℕ}
def weightArg {b:ℕ}(z:Fin b→R)(a:Row b):R:=∑i,a i • z i
theorem monomial_log {b:ℕ}(B:DifferentialLeaf R)(z:Fin b→R)(a:Row b):
    let Y:=∏i,(arcExp B.η B.hol (z i))^(a i)
    (B.scale • Mero.D:Derivation ℂ Mero.M Mero.M) Y=
       ((B.δ (embedOld B (weightArg z a)):B.L):Mero.M)*Y:=by
  intro Y
  let y(i):=arcExp B.η B.hol (z i)
  let ne(i):y i≠0:=arcExp_ne _ _ _
  let g(i):=B.δ (embedOld B (z i))
  let d:=B.scale • Mero.D
  have lg(i):d (y i)=algebraMap B.L Mero.M (g i)*y i:=by
    change B.scale*Mero.D (arcExp _ _ _)=_*_
    rw [arcExp_diff]
    have rd:=B.compatible (embedOld B (z i))
    rw [show ((embedOld B (z i):B.L):Mero.M)=arcHom B.η B.hol (z i) from B.read _] at rd
    change _=(B.δ (embedOld B (z i)):Mero.M)*y i
    rw [←rd];ring
  have e:=leg_log d y ne g lg a
  have ev:leg (L:=B.L) y ne (AddMonoidAlgebra.single a 1)=Y:=by rw [leg,AddMonoidAlgebra.lift_single,one_smul];rfl
  have eq:B.δ (embedOld B (weightArg z a))=∑i,(a i:B.L)*g i:=by
    rw [weightArg,map_sum,map_sum];apply Finset.sum_congr rfl;intro i _
    rw [map_zsmul,map_zsmul,zsmul_eq_mul]
  rw [ev] at e;rw [eq];exact e

theorem clock_monomial_log {b:ℕ}(B:DifferentialLeaf R)(z:Fin b→R)(a:Row b)
    {F G:Type}[Field F][Field G][Algebra F (T B.L)][Algebra G (T Mero.M)]
    (δ:Derivation F (T B.L) (T B.L))(D:Derivation G (T Mero.M) (T Mero.M))
    (rd:∀p:B.L[X],δ (inc p)=inc (pder B.δ p))(rf:∀p:Mero.M[X],D (inc p)=inc (pder (B.scale • Mero.D) p)):
    let Y:=emb Mero.M (∏i,(arcExp B.η B.hol (z i))^(a i))
    D Y=mapTime (IsScalarTower.toAlgHom ℂ B.L Mero.M) (δ (emb B.L (embedOld B (weightArg z a))))*Y:=by
  intro Y
  let Z:=∏i,(arcExp B.η B.hol (z i))^(a i)
  change D (inc (C Z))=mapTime _ (δ (inc (C _)))*inc (C Z)
  rw [rd,rf,pder_C,pder_C,monomial_log B z a,map_inc,Polynomial.map_C]
  change (algebraMap Mero.M[X] (T Mero.M)) (C (_*Z))=_
  rw [map_mul,map_mul];rfl
end EAC.ResultI.Weighted15.Leaf16.Spread
end
