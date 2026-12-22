module
public import WeightedSpatialJetReadout16
public import WeightedPhysicalCoefficientBounds16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
open Matrix
variable {I:Type}[Algebra ℂ E](σ:I→S→+*E){g:S→+*K}(P:∀a:K,Display g a)(inj:Function.Injective g)
include inj
theorem spec_sum {J:Type}(F:Finset J)(a:J→K):∀ᶠi in goodFilter σ,spec σ P i (∑j∈F,a j)=∑j∈F,spec σ P i (a j):=by
  classical
  induction F using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using spec_zero σ P inj
  | @insert j s hn ih=>
    filter_upwards [ih,spec_add σ P inj (a j) (∑k∈s,a k)] with i hi ha;simp only [Finset.sum_insert hn,hi,ha]
def readMat {N:ℕ}(i:I)(A:Matrix (Fin N) (Fin N) K):Matrix (Fin N) (Fin N) E:=fun j k=>spec σ P i (A j k)
theorem finite_inverse {N:ℕ}(A:Matrix (Fin N) (Fin N) K)(nz:A.det≠0):
    ∀ᶠi in goodFilter σ,(readMat σ P i A).det≠0 ∧ (readMat σ P i A)⁻¹=readMat σ P i A⁻¹:=by
  classical
  let B:=A⁻¹
  have eq:A*B=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz)
  have loc(x y:Fin N):∀ᶠi in goodFilter σ,(readMat σ P i A*readMat σ P i B) x y=(1:Matrix _ _ E) x y:=by
    have gen:∑k,A x k*B k y=(1:Matrix _ _ K) x y:=congrFun (congrFun eq x) y
    filter_upwards [spec_sum σ P inj Finset.univ (fun k=>A x k*B k y),Filter.eventually_all.mpr (fun j=>spec_mul σ P inj (A x j) (B j y)),spec_one σ P inj,spec_zero σ P inj] with i su mu o z
    rw [Matrix.mul_apply];change ∑j,spec σ P i (A x j)*spec σ P i (B j y)=_
    simp_rw [←mu];rw [←su,gen]
    by_cases h:x=y <;> simp [h,Matrix.one_apply,o,z]
  have all:=Filter.eventually_all.mpr fun x=>Filter.eventually_all.mpr (loc x)
  filter_upwards [all,det_read σ P inj A,spec_ne σ P inj nz] with i hi det non
  have tmp:readMat σ P i A*readMat σ P i B=1:=Matrix.ext hi
  exact ⟨det ▸ non,Matrix.inv_eq_right_inv tmp⟩

end EAC.ResultI.Weighted15.Leaf16.Spread
end
