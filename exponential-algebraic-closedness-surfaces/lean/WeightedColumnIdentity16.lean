module
public import WeightedExpandedBank16
public import WeightedWronskianRealization16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative.Slab
variable {F E:Type} [Field F] [Field E] [Algebra F K] [Algebra K E]
theorem from_support (H:LaurentRing K b)(S:Finset (Fin b→ℤ))(h:H.coeff.support⊆S):
    H=∑a:S,single a.val (H.coeff a.val):=by
  classical
  ext v
  simp only [coeff_sum,Finsupp.finsetSum_apply,coeff_single,Finsupp.single_apply]
  by_cases hv:v∈S
  · rw [Finset.sum_eq_single (⟨v,hv⟩:S)]
    · simp
    · intro j _ hj;simp [show j.val≠v from fun e=>hj (Subtype.ext e)]
    · simp
  · have ze:H.coeff v=0:=by by_contra hn;exact hv (h (Finsupp.mem_support_iff.mpr hn))
    rw [ze];symm;apply sum_eq_zero;intro j _;simp [show j.val≠v from fun e=>hv (e ▸ j.property)]
def bankCoeffs {M:ℕ}{G R:LaurentRing K b}(k:PairBank G R M)
    (p:Fin k.h × ↥(natBox b M)):K:=(k.H p.1).coeff p.2.val
theorem actual_columns {M d:ℕ}{G R:LaurentRing K b}(k:PairBank G R M)
    (e:Expansion F (bankCoeffs k) d)(φ:LaurentRing K b→ₐ[K]E)
    (i:Fin k.h)(j:Fin e.l):
    algebraMap K E (e.β j)*φ (k.H i)=
      ∑p:↥(natBox b M)×Fin e.k,
        algebraMap K E (algebraMap F K (e.C j (i,p.1) p.2))*
        (algebraMap K E (e.γ p.2)*φ (single p.1.val 1)):=by
  classical
  have term (a:Fin b→ℤ)(z:K):φ (single a z)=algebraMap K E z*φ (single a 1):=by
    rw [←Algebra.smul_def,←map_smul,AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  conv_lhs=>rw [from_support (k.H i) _ (k.supp i),map_sum]
  rw [Finset.mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl;intro a _
  rw [term,←mul_assoc,←map_mul]
  change (algebraMap K E) (e.β j*bankCoeffs k (i,a))*_=_
  rw [e.eqn,map_sum,Finset.sum_mul]
  apply sum_congr rfl;intro p _;rw [map_mul,mul_assoc]
end EAC.ResultI.Weighted15.Wronskian16
end
