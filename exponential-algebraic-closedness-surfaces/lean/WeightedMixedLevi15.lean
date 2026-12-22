module
public import WeightedFanLevi15
@[expose] public section
noncomputable section
open Filter Set Topology
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {I J V:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

def mixedLevi (H K:V→ℝ) (x u v:V):ℂ:=
  levi4 H x u u*levi4 K x v v-levi4 H x u v*levi4 K x v u-
    levi4 H x v u*levi4 K x u v+levi4 H x v v*levi4 K x u u

def edgeMinor (A:I→V→L[ℂ]ℂ) (B:J→V→L[ℂ]ℂ) (i j:I) (k l:J) (u v:V):ℂ:=
  edge A i j u*edge B k l v-edge A i j v*edge B k l u

theorem mixed_positive_sum (A:I→V→L[ℂ]ℂ) (B:J→V→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (x u v:V):
    mixedLevi (potential (imaginary A) ε) (potential (imaginary B) δ) x u v=
      ((∑i,∑j,∑k,∑l,pairWeight (imaginary A) ε x i j*pairWeight (imaginary B) δ x k l*‖edgeMinor A B i j k l u v‖^2:ℝ):ℂ):=by
  simp only [mixedLevi,levi_pairs _ ep,levi_pairs _ dp,Complex.ofReal_sum]
  -- Expand the two determinants of coefficients with the same summation order.
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  rw [Complex.sq_norm,Complex.ofReal_mul,Complex.ofReal_mul,←Complex.mul_conj]
  simp only [edgeMinor,map_sub,map_mul];ring

theorem mixed_nonneg (A:I→V→L[ℂ]ℂ) (B:J→V→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (x u v:V):
    0≤(mixedLevi (potential (imaginary A) ε) (potential (imaginary B) δ) x u v).re:=by
  rw [mixed_positive_sum A B ep dp]
  apply Finset.sum_nonneg;intro i _;apply Finset.sum_nonneg;intro j _;apply Finset.sum_nonneg;intro k _;apply Finset.sum_nonneg;intro l _
  exact mul_nonneg (mul_nonneg (pairWeight_nonneg _ ep ..) (pairWeight_nonneg _ dp ..)) (sq_nonneg _)

/-- Detection survives additional ties: lower bound of a single chosen pair per
block, independent of every other pair's rank or sign. -/
theorem mixed_one_pair (A:I→V→L[ℂ]ℂ) (B:J→V→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (x u v:V)
    (i j:I) (k l:J) (c a:ℝ)
    (h₁:∀p,imaginary A p x≤ imaginary A i x+c*ε) (h₂:∀p,imaginary A p x≤ imaginary A j x+c*ε)
    (h₃:∀p,imaginary B p x≤ imaginary B k x+a*δ) (h₄:∀p,imaginary B p x≤ imaginary B l x+a*δ):
    ((Real.exp (-c)/(Fintype.card I:ℝ))^2/(2*ε))*((Real.exp (-a)/(Fintype.card J:ℝ))^2/(2*δ))*
      ‖edgeMinor A B i j k l u v‖^2≤(mixedLevi (potential (imaginary A) ε) (potential (imaginary B) δ) x u v).re:=by
  rw [mixed_positive_sum A B ep dp]
  let t:=fun i j k l=>pairWeight (imaginary A) ε x i j*pairWeight (imaginary B) δ x k l*‖edgeMinor A B i j k l u v‖^2
  have tn i j k l:0≤t i j k l:=mul_nonneg (mul_nonneg (pairWeight_nonneg _ ep ..) (pairWeight_nonneg _ dp ..)) (sq_nonneg _)
  have one:t i j k l≤∑ii,∑jj,∑kk,∑ll,t ii jj kk ll:=by
    calc _≤∑ll,t i j k ll:=Finset.single_le_sum (fun b _=>tn i j k b) (Finset.mem_univ _)
         _≤∑kk,∑ll,t i j kk ll:=Finset.single_le_sum (fun b _=>Finset.sum_nonneg (fun y _=>tn i j b y)) (Finset.mem_univ _)
         _≤∑jj,∑kk,∑ll,t i jj kk ll:=Finset.single_le_sum (fun b _=>Finset.sum_nonneg (fun y _=>Finset.sum_nonneg (fun z _=>tn i b y z))) (Finset.mem_univ _)
         _≤_:=Finset.single_le_sum (fun b _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun l _=>tn b j k l)))) (Finset.mem_univ _)
  refine le_trans ?_ one
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (near_pair _ ep x i j c h₁ h₂) (near_pair _ dp x k l a h₃ h₄) (by positivity) (pairWeight_nonneg _ ep ..)
end EAC.ResultI.Weighted15.Fan
end
