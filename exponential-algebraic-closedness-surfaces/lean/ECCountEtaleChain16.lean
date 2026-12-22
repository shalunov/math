module
public import ECCountTrueEtaleBasis16
public import ECCountLogConormal16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Forms
variable {I E:Type} [Fintype I] [Field E] [Algebra ℂ E]
def polyJet (z:I→E)(v:I→E)(P:MvPolynomial I ℂ):E:=∑i,aeval z (pderiv i P)*v i
theorem polyJet_C (z:I→E)(v:I→E)(c:ℂ):polyJet z v (C c)=0:=by simp [polyJet]
theorem polyJet_add (z:I→E)(v:I→E)(P Q:MvPolynomial I ℂ):
    polyJet z v (P+Q)=polyJet z v P+polyJet z v Q:=by simp [polyJet,add_mul,Finset.sum_add_distrib]
theorem polyJet_mul (z:I→E)(v:I→E)(P Q:MvPolynomial I ℂ):
    polyJet z v (P*Q)=aeval z P*polyJet z v Q+aeval z Q*polyJet z v P:=by
  simp only [polyJet,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
  simp only [pderiv_mul,map_add,map_mul];ring
theorem polyJet_X (z:I→E)(v:I→E)(j:I):polyJet z v (X j)=v j:=by classical simp [polyJet,pderiv_X,Pi.single_apply,ite_mul]
theorem universal_jet (δ:Test E)(z:I→E)(P:MvPolynomial I ℂ):
    δ (aeval z P)=polyJet z (fun i=>δ (z i)) P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp [polyJet_C]
  | add f g hf hg=>rw [map_add,map_add,polyJet_add,hf,hg]
  | mul_X f j hf=>rw [map_mul,Derivation.leibniz,polyJet_mul,polyJet_X,aeval_X,hf,smul_eq_mul,smul_eq_mul]
theorem analytic_jet (g:I→ℂ→ℂ)(v:I→ℂ){y:ℂ}(hg:∀i,HasDerivAt (g i) (v i) y)(P:MvPolynomial I ℂ):
    HasDerivAt (fun s=>eval (fun i=>g i s) P) (polyJet (fun i=>g i y) v P) y:=by
  induction P using MvPolynomial.induction_on with
  | C c=>simpa only [eval_C,polyJet_C] using (hasDerivAt_const y c)
  | add f q hf hq=>simpa only [map_add,polyJet_add] using hf.fun_add hq
  | mul_X f j hf=>
    rw [polyJet_mul,polyJet_X,aeval_X,aeval_eq_eval]
    simpa only [map_mul,eval_X,add_comm,mul_comm] using hf.fun_mul (hg j)
end EAC.ResultI.Weighted15.Block16
end
