module
public import WeightedBinaryWidth15
public import WeightedRealTime15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def normalEnergy (B:J→Vec n→L[ℂ]ℂ) (δ:ℝ) (L:Vec n→L[ℂ]ℂ) (x u v:Vec n):ℝ:=
  ∑k,∑l,pairWeight (imaginary B) δ x k l*‖L u*edge B k l v-L v*edge B k l u‖^2

theorem normalEnergy_nonneg (B:J→Vec n→L[ℂ]ℂ) {δ:ℝ} (dp:0<δ) (L:Vec n→L[ℂ]ℂ) (x u v:Vec n):
    0≤normalEnergy B δ L x u v:=
  Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun l _=>mul_nonneg (pairWeight_nonneg _ dp ..) (sq_nonneg _)

theorem binary_energy (B:J→Vec n→L[ℂ]ℂ) {q δ:ℝ} (qp:0<q) (dp:0<δ)
    (L:Vec n→L[ℂ]ℂ) (x u v:Vec n):
    (mixedLevi (potential (imaginary (binary L)) q) (potential (imaginary B) δ) x u v).re=
      (2*pairWeight (imaginary (binary L)) q x 0 1)*normalEnergy B δ L x u v:=by
  rw [mixed_positive_sum _ _ qp dp,Complex.ofReal_re]
  simp only [Fin.sum_univ_two]
  have sym:pairWeight (imaginary (binary L)) q x 1 0=pairWeight (imaginary (binary L)) q x 0 1:=by unfold pairWeight;rw [mul_comm]
  simp only [sym,normalEnergy,Finset.mul_sum]
  have eq (k l:J):‖edgeMinor (binary L) B 1 0 k l u v‖=‖L u*edge B k l v-L v*edge B k l u‖:=by
    rw [show edgeMinor (binary L) B 1 0 k l u v= -(L u*edge B k l v-L v*edge B k l u) by simp [binary,edgeMinor,edge];ring,norm_neg]
  simp only [eq]
  have e (k l:J):edgeMinor (binary L) B 0 1 k l u v=L u*edge B k l v-L v*edge B k l u:=by simp [edgeMinor,edge,binary]
  have z (k l:J) (i:Fin 2):edgeMinor (binary L) B i i k l u v=0:=by simp [edgeMinor,edge]
  simp only [z,e,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro k _
  rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro l _;ring

/-- Lower bound by one chosen moving edge without ANY near-maximality or
strict-sign condition on the fixed fan: all fixed minors are retained. -/
theorem new_energy (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (B:J→Vec n→L[ℂ]ℂ)
    {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (t:ℂ) (x u v:Vec n) (i j:I) (c:ℝ)
    (hi:∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) i (timePair t x)+c*ε)
    (hj:∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) j (timePair t x)+c*ε):
    (Real.exp (-c)/(Fintype.card I:ℝ))^2/(2*ε)*normalEnergy B δ (A i-A j) x u v≤
    (mixedLevi (potential (imaginary (displace A a)) ε) (potential (imaginary (displace B 0)) δ)
      (timePair t x) (timePair 0 u) (timePair 0 v)).re:=by
  let y:=timePair t x
  let U:=timePair 0 u
  let V:=timePair 0 v
  let P:=displace A a
  let Q:=displace B 0
  let E:=fun i j=>∑k,∑l,pairWeight (imaginary P) ε y i j*pairWeight (imaginary Q) δ y k l*‖edgeMinor P Q i j k l U V‖^2
  have non i j:0≤E i j:=Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun l _=>mul_nonneg (mul_nonneg (pairWeight_nonneg _ ep ..) (pairWeight_nonneg _ dp ..)) (sq_nonneg _)
  have term:E i j≤∑i',∑j',E i' j':=(Finset.single_le_sum (fun j' _=>non i j') (Finset.mem_univ j)).trans (Finset.single_le_sum (fun i' _=>Finset.sum_nonneg (fun j' _=>non i' j')) (Finset.mem_univ i))
  have im (k:J):imaginary Q k y=imaginary B k x:=by
    change (displace B 0 k (timePair t x)).im=(B k x).im;rw [displace_apply];simp
  have wt (k l:J):pairWeight (imaginary Q) δ y k l=pairWeight (imaginary B) δ x k l:=by simp [pairWeight,weights,terms,partition,im]
  have minor (k l:J):edgeMinor P Q i j k l U V=
       (A i-A j) u*edge B k l v-(A i-A j) v*edge B k l u:=by simp [P,Q,U,V,edgeMinor,edge,displace_apply]
  rw [mixed_positive_sum _ _ ep dp,Complex.ofReal_re]
  refine le_trans ?_ term
  simp only [normalEnergy,Finset.mul_sum,E,wt,minor]
  apply Finset.sum_le_sum;intro k _
  apply Finset.sum_le_sum;intro l _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (near_pair _ ep y i j c hi hj) (pairWeight_nonneg _ dp ..)) (sq_nonneg _)

end EAC.ResultI.Weighted15.Fan
end
