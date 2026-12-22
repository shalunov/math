module
public import StrictPhysicalOldMarks16
public import StrictSinglePriorGuard16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
def residueDen (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b):R[X]:=
  ∏a∈P.coeff.support,(displayTime B (P.coeff a)).den
def residueCoeff (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b)(a:Row b):R[X]:=
  (displayTime B (P.coeff a)).num*(∏i∈P.coeff.support.erase a,(displayTime B (P.coeff i)).den)
theorem residueDen_ne (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b):residueDen B P≠0:=
  Finset.prod_ne_zero_iff.mpr (fun a _=>(displayTime B (P.coeff a)).den_ne)
theorem residueCoeff_val (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b){a:Row b}(ha:a∈P.coeff.support):
    embedTime B (residueCoeff B P a)=P.coeff a*embedTime B (residueDen B P):=by
  unfold residueCoeff residueDen;rw [←Finset.mul_prod_erase _ _ ha,map_mul,map_mul,(displayTime B _).eq,mul_assoc]
theorem residueCoeff_ne (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b){a:Row b}(ha:a∈P.coeff.support):residueCoeff B P a≠0:=by
  intro bad;have eq:=residueCoeff_val B P ha
  rw [bad,map_zero,eq_comm,mul_eq_zero] at eq
  exact eq.elim (Finsupp.mem_support_iff.mp ha) (fun hz=>residueDen_ne B P (embedTime_inj B (hz.trans (map_zero _).symm)))
theorem read_cleared (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y)(s:ℂ)
    (live:∀a∈P.coeff.support,p.poly (displayTime B (P.coeff a)).den s≠0):
    p.poly (residueDen B P) s * valF B z P p s =
      ∑a∈P.coeff.support,p.poly (residueCoeff B P a) s*Complex.exp (p.η s (weightArg z a)):=by
  let φ:=Polynomial.eval₂RingHom (p.η s).toRingHom p.clock
  unfold valF;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a ha
  have nz:φ (displayTime B (P.coeff a)).den≠0:=live a ha
  change φ (residueDen B P)*((φ _/φ _)*_)=φ (residueCoeff B P a)*_
  unfold residueDen residueCoeff;rw [←Finset.mul_prod_erase _ _ ha,map_mul,map_mul];field_simp
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
