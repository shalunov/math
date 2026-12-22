module
public import ECCountClockFactors16
public import WeightedLeafClockLaurent16
@[expose] public section
noncomputable section
open Polynomial Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock
variable {K E:Type}[Field K][Field E][Algebra ℂ K][Algebra ℂ E][Algebra K E][IsScalarTower ℂ K E]{k:ℕ}
def clockLeg (y:Fin k→E)(ny:∀i,y i≠0):LaurentRing (T K) k→+*T E:=
  let :=timeAlgebra (IsScalarTower.toAlgHom ℂ K E)
  (Leaf16.leg (L:=T K) (fun i=>emb E (y i)) (fun i=>(_root_.map_ne_zero _).mpr (ny i))).toRingHom
theorem clockLeg_const (y:Fin k→E)(ny:∀i,y i≠0)(p:LaurentRing K k):
    clockLeg y ny (clockMap p)=emb E (Leaf16.leg y ny p):=by
  classical
  let :=timeAlgebra (IsScalarTower.toAlgHom ℂ K E)
  conv_lhs=>rw [←sum_coeff_single p]
  conv_rhs=>rw [←sum_coeff_single p]
  change clockLeg y ny (clockMap (∑a∈p.coeff.support,single a (p.coeff a)))=emb E (Leaf16.leg y ny (∑a∈p.coeff.support,single a (p.coeff a)))
  simp only [map_sum];apply Finset.sum_congr rfl;intro a _
  rw [show clockMap (single a (p.coeff a))=single a (emb K (p.coeff a)) from mapRingHom_single ..]
  change AddMonoidAlgebra.lift _ _ _ _ (single a _)=emb E (AddMonoidAlgebra.lift _ _ _ _ (single a _))
  rw [lift_single,lift_single,Algebra.smul_def,Algebra.smul_def,map_mul]
  congr 1
  · change mapTime (IsScalarTower.toAlgHom ℂ K E) (inc (C (p.coeff a)))=inc _
    rw [map_inc,Polynomial.map_C];rfl
  · change (∏i,(emb E (y i))^(a i))=emb E (∏i,y i^(a i))
    rw [map_prod];simp only [map_zpow₀]
def clockLaurent (p:Polynomial (LaurentRing K k)):LaurentRing (T K) k:=
  p.eval₂ clockMap (algebraMap (T K) _ (inc X))
theorem clockLeg_poly (y:Fin k→E)(ny:∀i,y i≠0)(p:Polynomial (LaurentRing K k)):
    clockLeg y ny (clockLaurent p)=inc (p.map (Leaf16.leg y ny).toRingHom):=by
  let :=timeAlgebra (IsScalarTower.toAlgHom ℂ K E)
  have ev:clockLeg (K:=K) y ny (algebraMap (T K) (LaurentRing (T K) k) (inc X))=inc (X:E[X]):=by
    change (Leaf16.leg (L:=T K) _ _) (algebraMap _ _ _)=_
    rw [AlgHom.commutes];change mapTime _ (inc X)=inc X;rw [map_inc,Polynomial.map_X]
  induction p using Polynomial.induction_on' with
  | add p q ep eq=>
    change clockLeg y ny (eval₂ _ _ (p+q))=algebraMap E[X] (T E) _
    rw [eval₂_add,map_add,←(show clockLaurent p=p.eval₂ _ _ from rfl),←(show clockLaurent q=q.eval₂ _ _ from rfl),ep,eq,Polynomial.map_add,map_add];rfl
  | monomial i a=>
    change clockLeg y ny (eval₂ _ _ (monomial i a))=algebraMap E[X] (T E) _
    rw [eval₂_monomial,map_mul,map_pow,ev,clockLeg_const,Polynomial.map_monomial,←C_mul_X_pow_eq_monomial,map_mul,map_pow];rfl
end EAC.ResultI.Weighted15.Block16
end
