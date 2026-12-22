module
public import WeightedDisplacedSlice15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n r:ℕ} {I:Type*} [Fintype I] [Nonempty I]

theorem swap_heads (a b:Normal14.BP n) (p:Fin r→Normal14.BP n) (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    polyDet (Fin.cons a (Fin.cons b p)) g u= -polyDet (Fin.cons b (Fin.cons a p)) g u:=by
  let σ:Equiv.Perm (Fin ((r+1)+1)):=Equiv.swap 0 1
  have eq:(Fin.cons b (Fin.cons a p):Fin ((r+1)+1)→Normal14.BP n)∘σ=Fin.cons a (Fin.cons b p):=Matrix.cons_cons_comp_swap_zero_one .. 
  rw [←eq,polyDet_perm _ σ _ _ ag]
  simp [σ,Equiv.Perm.sign_swap Fin.zero_ne_one]

theorem head_jet (A:I→Vec n→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε) (p q:Fin r→Normal14.BP n)
    (g:Vec (r+1)→Vec n) (u:Vec (r+1)) (ag:AnalyticAt ℂ g u):
    (∑i,∑j,leviCoeff i j (wall A ε) (g u)*polyDet (Fin.cons (X i) p) g u*conj (polyDet (Fin.cons (X j) q) g u))=
    ∑a,∑b,((pairWeight (imaginary A) ε (g u) a b:ℂ)/4)*
      polyDet (Fin.cons (linearPoly (A a-A b)) p) g u*conj (polyDet (Fin.cons (linearPoly (A a-A b)) q) g u):=by
  let W:=fun a b=>(pairWeight (imaginary A) ε (g u) a b:ℂ)/4
  have d (i j):leviCoeff i j (wall A ε) (g u)=∑a,∑b,W a b*(edge A a b (axis i)*conj (edge A a b (axis j))):=by
    apply (mul_right_inj' (by norm_num: (4:ℂ)≠0)).mp
    rw [wall_coeff A ep];simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _;dsimp [W];ring
  simp_rw [d];simp only [Finset.sum_mul];rw [swap_blocks]
  apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
  rw [polyDet_linear_head _ p g u ag,polyDet_linear_head _ q g u ag,map_sum]
  simp only [Finset.mul_sum,Finset.sum_mul,edge,_root_.sub_apply,map_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (f:=fun i j=>W a b*((A a (axis i)-A b (axis i))*conj (A a (axis j)-A b (axis j)))*polyDet (Fin.cons (X i) p) g u*conj (polyDet (Fin.cons (X j) q) g u))]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;dsimp [W];ring

theorem residual_head_jet (A:I→Vec n→L[ℂ]ℂ) (L:Vec n→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε) (p q:Fin r→Normal14.BP n)
    (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    (∑i,∑j,leviCoeff i j (wall A ε) (g u)*polyDet (residualBank L i p) g u*conj (polyDet (residualBank L j q) g u))=
    ∑a,∑b,((pairWeight (imaginary A) ε (g u) a b:ℂ)/4)*
      polyDet (Fin.cons (linearPoly (A a-A b)) (Fin.cons (linearPoly L) p)) g u*
      conj (polyDet (Fin.cons (linearPoly (A a-A b)) (Fin.cons (linearPoly L) q)) g u):=by
  rw [←head_jet A ep (Fin.cons (linearPoly L) p) (Fin.cons (linearPoly L) q) g u ag]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  unfold residualBank
  rw [swap_heads (linearPoly L) (X i) p g u ag,swap_heads (linearPoly L) (X j) q g u ag,map_neg];ring
end EAC.ResultI.Weighted15.Fan
end
