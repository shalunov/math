module
public import StrictSliceDenominator16
public import TropicalRelativeSigns15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
open Freeze15
variable {n h:ℕ} {K:Type} [Field K] [Algebra ℂ K]
def expRow (H:Rows h n) (m:Fin h→₀ℕ):Row n:=∑i,m i • H i
theorem expRow_eq (H:Rows h n) (m:Fin h→₀ℕ):expRow H m=rowCompose (exponent m) H:=by
  funext j;simp [expRow,Finset.sum_apply,Pi.smul_apply,rowCompose,exponent,nsmul_eq_mul]
theorem char_exp (t:CharacterValue K n) (H:Rows h n) (m:Fin h→₀ℕ):
    t.val (expRow H m)=∏i,(t.val (H i))^(m i):=by
  have e:Multiplicative.ofAdd (expRow H m)=∏i, (Multiplicative.ofAdd (H i))^(m i):=by
    apply Multiplicative.toAdd.injective;simp [expRow]
  change t (Multiplicative.ofAdd (expRow H m))=_
  rw [e,map_prod];exact Finset.prod_congr rfl fun i _=>t.map_pow _ _
theorem expand_bank (t:CharacterValue K n) (H:Rows h n) (P:MvPolynomial (Fin h) ℂ):
    bank t H P=∑m:↥P.support,algebraMap ℂ K (P.coeff m.val)*t.val (expRow H m.val):=by
  rw [Finset.sum_coe_sort P.support (fun j=>algebraMap ℂ K (P.coeff j)*t.val (expRow H j))]
  change P.eval₂ (algebraMap ℂ K) (fun i=>t.val (H i))=_
  rw [eval₂_eq'];simp only [char_exp]

theorem char_sub (t:CharacterValue K n) (a b:Row n):
    t.val (a-b)*t.val b=t.val a:=by
  change t (Multiplicative.ofAdd (a-b))*t (Multiplicative.ofAdd b)=_
  rw [←map_mul];exact congrArg (fun r:Row n=>t.val r) (sub_add_cancel a b)

theorem tropical_peak {J:Type} [Fintype J] (t:CharacterValue K n) (w:WeightCone n)
    (tw:w∈TropAt ℂ t) (a:J→Row n) (c:J→ℂ) (rel:∑j,algebraMap ℂ K (c j)*t.val (a j)=0)
    (b:J) (nb:c b≠0) (all:∀j,j≠b→wt (a j) w<wt (a b) w):False:=by
  classical
  let f (j:J):=algebraMap ℂ K (c j)*t.val (a j-a b)
  have nz:t.val (a b)≠0:=((Group.isUnit (Multiplicative.ofAdd (a b))).map t).ne_zero
  have zero:∑j,f j=0:=by
    apply (mul_eq_zero.mp (show (∑j,f j)*t.val (a b)=0 by
      rw [Finset.sum_mul];simpa only [f,mul_assoc,char_sub] using rel)).resolve_right nz
  have ob (j:J) (jb:j≠b):f j∈band t w:=by
    change algebraMap ℂ K _*_∈_
    rw [←Algebra.smul_def]
    apply Submodule.smul_mem
    apply Submodule.subset_span;refine ⟨⟨a j-a b,?_⟩,rfl⟩
    rw [wt_sub];exact sub_neg.mpr (all j jb)
  have neg:∑j∈Finset.univ.erase b,f j∈band t w:=(band t w).sum_mem (fun j hj=>ob j (Finset.ne_of_mem_erase hj))
  have e:∑j∈Finset.univ.erase b,f j+f b=0:=(Finset.sum_erase_add _ f (Finset.mem_univ b)).trans zero
  have cb:f b=algebraMap ℂ K (c b):=by simp only [f,sub_self,show t.val 0=1 from t.map_one,mul_one]
  have inc:algebraMap ℂ K (c b)∈band t w:=by
    have z:f b= -(∑j∈Finset.univ.erase b,f j):=by linear_combination e
    rw [←cb,z];exact (band t w).neg_mem neg
  have incl:((c b)⁻¹:ℂ) • algebraMap ℂ K (c b)∈band t w:=(band t w).smul_mem _ inc
  apply (tropAt_iff_negative t w).mp tw
  change (1:K)∈band t w
  simpa only [Algebra.smul_def,←map_mul,inv_mul_cancel₀ nb,map_one] using incl

end EAC.ResultI.StrictCone.FlatSlice16
end
