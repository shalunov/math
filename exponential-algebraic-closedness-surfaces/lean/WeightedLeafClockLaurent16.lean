module
public import WeightedLeafClockLinear16
public import WeightedLeafClockDeriv16
@[expose] public section
noncomputable section
open Set Polynomial Algebra AddMonoidAlgebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K E:Type}[Field K][Field E][Algebra ℂ K][Algebra ℂ E][Algebra K E][IsScalarTower ℂ K E] {b:ℕ}
def emb (E:Type)[Field E]:E→+*T E:=(algebraMap E[X] (T E)).comp C
theorem chars_ind {J:Type}[Fintype J](y:Fin b→E)(nz:∀i,y i≠0)(ind:AlgebraicIndependent K y)
    (r:J→Row b)(ri:Function.Injective r):LinearIndependent K (fun j=>∏i,y i^(r j i)):=by
  let β(_:Unit):K:=1
  have lin:LinearIndependent K β:=linearIndependent_unique_iff.mpr one_ne_zero
  have w:=independent_products (C:=K) y nz ind r ri β lin
  let e(j:J):J×Unit:=(j,())
  have inj:Function.Injective e:=fun a j eq=>congrArg Prod.fst eq
  simpa only [Function.comp_def,e,β,map_one,one_mul] using w.comp e inj
theorem clock_leg_injective (y:Fin b→E)(nz:∀i,y i≠0)(ind:AlgebraicIndependent K y):
    letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ K E)
    let Y:=fun i=>emb E (y i)
    ∃φ:LaurentRing (T K) b→ₐ[T K]T E,Function.Injective φ ∧∀r:Row b,φ (single r 1)=emb E (∏i,y i^(r i)):=by
  classical
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ K E)
  let Y(i):=emb E (y i)
  have ne(i):Y i≠0:=by change emb E _≠0;exact (_root_.map_ne_zero _).mpr (nz i)
  let φ:=leg (L:=T K) Y ne
  have singleV(r:Row b)(a:T K):φ (single r a)=a • emb E (∏i,y i^(r i)):=by
    change AddMonoidAlgebra.lift _ _ _ _ (single r a)=_
    rw [lift_single]
    change a • (∏i,(emb E (y i))^(r i))=a • emb E (∏i,y i^(r i))
    rw [map_prod];simp only [map_zpow₀]
  refine ⟨φ,?_,fun r=>by rw [singleV,one_smul]⟩
  apply (injective_iff_map_eq_zero φ).mpr;intro P kill
  let s:=P.coeff.support
  have old:=chars_ind y nz ind (fun i:s=>(i.val:Row b)) Subtype.val_injective
  have independence:=extend_linear _ old
  have eq:=congrArg φ (sum_coeff_single P)
  change φ (∑i∈s,single i (P.coeff i))=φ P at eq
  rw [map_sum,kill] at eq;simp_rw [singleV] at eq
  have zero(i:s):P.coeff i.val=0:=Fintype.linearIndependent_iff.mp independence (fun i:s=>P.coeff i.val) (by rw [←Finset.sum_coe_sort s (fun i=>P.coeff i • emb E (∏j,y j^(i j)))] at eq;exact eq) i
  ext i
  by_cases hi:i∈s
  · exact zero ⟨i,hi⟩
  · change P.coeff i=0;simpa only [s,Finsupp.mem_support_iff,not_not] using hi
end EAC.ResultI.Weighted15.Leaf16.Clock
end
