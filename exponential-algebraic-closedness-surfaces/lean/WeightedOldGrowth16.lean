module
public import WeightedOriginalReadSize16
public import WeightedActualResidualIdentity16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {I:Type} (l:Filter I)(A:I→ℝ)
def Moderate (f:I→ℂ):Prop:=∃C≥0,∀ᶠi in l,‖f i‖≤exp (C*A i)
variable (big:∀ᶠi in l,1≤A i)
include big
theorem const (v:ℂ):Moderate l A (fun _=>v):=by
  refine ⟨‖v‖,norm_nonneg _,big.mono (fun i hi=>?_ )⟩
  apply (show ‖v‖≤exp ‖v‖ by linarith [Real.add_one_le_exp ‖v‖]).trans;apply exp_le_exp.mpr;nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg v)]
theorem plus {f g:I→ℂ}(u:Moderate l A f)(v:Moderate l A g):Moderate l A (fun i=>f i+g i):=by
  obtain ⟨c,cp,hc⟩:=u;obtain ⟨d,dp,hd⟩:=v
  refine ⟨c+d+1,by positivity,?_⟩
  filter_upwards [hc,hd,big] with i a b hi;apply (norm_add_le ..).trans
  apply (add_le_add a b).trans
  have ci:exp (c*A i)≤exp ((c+d)*A i):=exp_le_exp.mpr (by nlinarith)
  have di:exp (d*A i)≤exp ((c+d)*A i):=exp_le_exp.mpr (by nlinarith)
  rw [add_mul,one_mul,exp_add]
  nlinarith [Real.add_one_le_exp (A i),mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (A i)] : 2≤exp (A i)) (exp_pos ((c+d)*A i)).le]
theorem times {f g:I→ℂ}(u:Moderate l A f)(v:Moderate l A g):Moderate l A (fun i=>f i*g i):=by
  obtain ⟨c,cp,hc⟩:=u;obtain ⟨d,dp,hd⟩:=v
  refine ⟨c+d,add_nonneg cp dp,?_⟩
  filter_upwards [hc,hd] with i a b;rw [norm_mul,add_mul,exp_add];exact mul_le_mul a b (norm_nonneg _) (exp_pos _).le
theorem poly {J:Type}(z:I→J→ℂ)(bd:∀j,Moderate l A (fun i=>z i j))(P:MvPolynomial J ℂ):
    Moderate l A (fun i=>MvPolynomial.eval (z i) P):=by
  induction P using MvPolynomial.induction_on with
  | C v=>simpa only [MvPolynomial.eval_C] using const l A big v
  | add p q hp hq=>simpa only [map_add] using plus l A big hp hq
  | mul_X p j hp=>simpa only [map_mul,MvPolynomial.eval_X] using times l A big hp (bd j)
variable {n b:ℕ}{V:Set (Point n)}
def physicalFilter (v:Vec 2):Filter (ℂ×Vec 2):=𝓝[{p:ℂ×Vec 2|p.1≠0}] ((0:ℂ),v)
def scale (a:ℕ)(v:ℂ×Vec 2):ℝ:=(‖v.1‖^a)⁻¹
theorem clock_basics (v:Vec 2)(a:ℕ):∀ᶠp in physicalFilter v,p.1≠0 ∧‖p.1‖≤1 ∧1≤scale a p:=by
  have sh:∀ᶠp:ℂ×Vec 2 in 𝓝 ((0:ℂ),v),‖p.1‖<1:=(continuous_fst.continuousAt.norm).eventually_lt continuousAt_const (by simp)
  filter_upwards [sh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p h ne
  change p.1≠0 at ne
  refine ⟨ne,h.le,?_⟩;apply (one_le_inv₀ (pow_pos (norm_pos_iff.mpr ne) a)).mpr;exact pow_le_one₀ (norm_nonneg _) h.le
end EACJensen16.OldGrowth
end
