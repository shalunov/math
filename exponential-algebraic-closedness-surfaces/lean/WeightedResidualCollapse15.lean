module
public import WeightedResidualRows15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e n:ℕ}
theorem cycleCoeff_family {T U:Type*} [Fintype T] [Fintype U] (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (p q:T→Fin e→MvPolynomial (Fin n) ℂ) (f:T→Vec n→ℂ) (fc:∀t,Continuous (f t)) (ft:∀t,HasCompactSupport (f t))
    (b c:U→Fin e→MvPolynomial (Fin n) ℂ) (h:U→Vec n→ℂ) (hc:∀a,Continuous (h a)) (ht:∀a,HasCompactSupport (h a))
    (same:∀(g:Vec e→Vec n) (u:Vec e),AnalyticAt ℂ g u→
      (∑t,coeffForm (f t) (p t) (q t) g u)=(∑a,coeffForm (h a) (b a) (c a) g u)):
    (∑t,cycleCoeff S π (p t) (q t) (f t))=(∑a,cycleCoeff S π (b a) (c a) (h a)):=by
  unfold cycleCoeff
  rw [←integral_finsetSum _ (fun t _=>coeffForm_integrable S pr up π (p t) (q t) (f t) (fc t) (ft t)),
      ←integral_finsetSum _ (fun a _=>coeffForm_integrable S pr up π (b a) (c a) (h a) (hc a) (ht a))]
  apply integral_congr_ae;apply ae_of_all;intro u;by_cases frame:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos frame];rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=U))]
    exact Finset.sum_congr rfl fun j _=>same _ _ ((Classical.choice frame).good.self_of_nhds.1 j)
  · simp [frameTrace,frame]

namespace Fan
variable {I:Type*} [Fintype I] [Nonempty I] {r:ℕ}
theorem jet_collapse (A:I→Vec n→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε) (p q:Fin r→MvPolynomial (Fin n) ℂ) (i j:Fin n)
    (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    (∑k,∑l,leviCoeff k l (wall A ε) (g u)*polyDet (doubleBank i k p) g u*conj (polyDet (doubleBank j l q) g u))=
      ∑a,∑b,((pairWeight (imaginary A) ε (g u) a b:ℂ)/4)*polyDet (residualBank (A a-A b) i p) g u*conj (polyDet (residualBank (A a-A b) j q) g u):=by
  let P:=fun k=>polyDet (doubleBank i k p) g u
  let Q:=fun l=>polyDet (doubleBank j l q) g u
  let W:=fun a b=>(pairWeight (imaginary A) ε (g u) a b:ℂ)/4
  let E:=fun a b k=>edge A a b (StrictCone.axis k)
  have d (k l):leviCoeff k l (wall A ε) (g u)=∑a,∑b,W a b*(E a b k*conj (E a b l)):=by
    apply (mul_right_inj' (by norm_num: (4:ℂ)≠0)).mp
    rw [wall_coeff A ep];simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _;dsimp [W,E];ring
  simp_rw [d];simp only [Finset.sum_mul]
  rw [swap_blocks]
  apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
  rw [mul_assoc,←residual_pairs (A a-A b) i j p q g u ag];simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _;simp only [W,E,edge,_root_.sub_apply];ring

theorem pairWeight_smooth (A:I→Vec n→L[ℂ]ℂ) (ε:ℝ) (a b:I):Smooth (fun x=>(pairWeight (imaginary A) ε x a b:ℂ)):=by
  let R:=imaginary A
  have t (i:I):ContDiff ℝ ∞ (fun x=>terms R ε x i):=((R i).contDiff.div_const ε).exp
  have p:ContDiff ℝ ∞ (partition R ε):=ContDiff.sum (fun i _=>t i)
  have w (j:I):ContDiff ℝ ∞ (fun x=>weights R ε x j):=(t j).div p fun x=>(partition_pos R ε x).ne'
  exact Complex.ofRealCLM.contDiff.comp (((w a).mul (w b)).div_const _)
end Fan
end EAC.ResultI.Weighted15
end
