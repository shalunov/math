module
public import WeightedMixedGraphMass15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def binary (L:Vec n→L[ℂ]ℂ):Fin 2→Vec n→L[ℂ]ℂ:=![L,0]

def scoreFactor (I:Type*) [Fintype I] (q:ℝ):ℝ:=1/(q*(Real.exp (-1)/(Fintype.card I:ℝ))^2)

theorem scoreFactor_pos (I:Type*) [Fintype I] [Nonempty I] {q:ℝ} (qp:0<q):0<scoreFactor I q:=by
  unfold scoreFactor;positivity

theorem compare_pair_width (A:I→Vec n→L[ℝ]ℝ) (x:Vec n) {q h:ℝ} (qp:0<q) (hp:0<h)
    (near:∀i j,A i x≤A j x+h) (i j:I):
    pairWeight A q x i j≤(scoreFactor I q*h)*pairWeight A h x i j:=by
  have lower:=near_pair A hp x i j 1 (by simpa using fun k=>near k i) (by simpa using fun k=>near k j)
  have upper:pairWeight A q x i j≤1/(2*q):=by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_right (weights_pos ..).le (weights_le_one A q x j)).trans (weights_le_one A q x i)
  refine upper.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower (mul_nonneg (scoreFactor_pos I qp).le hp.le)))
  unfold scoreFactor
  field_simp [ne_of_gt qp,ne_of_gt hp,Real.exp_ne_zero,ne_of_gt (by exact_mod_cast Fintype.card_pos (α:=I) : (0:ℝ)<Fintype.card I)]

theorem chartMixed_compare {q h δ:ℝ} (qp:0<q) (hp:0<h) (dp:0<δ)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (g:Vec 2→Vec n) (v:Vec 2)
    (near:∀i j,imaginary A i (g v)≤ imaginary A j (g v)+h):
    chartMixed A B q δ g v≤ENNReal.ofReal (scoreFactor I q*h)*chartMixed A B h δ g v:=by
  unfold chartMixed;rw [←ENNReal.ofReal_mul (mul_nonneg (scoreFactor_pos I qp).le hp.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [mixed_positive_sum A B qp dp,mixed_positive_sum A B hp dp]
  simp only [Complex.ofReal_re,Finset.mul_sum]
  iterate 4 (apply Finset.sum_le_sum;intro k hk)
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (pairWeight_nonneg _ dp ..)
  exact compare_pair_width _ _ qp hp near _ _

theorem binary_near (L:Vec n→L[ℂ]ℂ) (x:Vec n) {h:ℝ} (hp:0≤h) (near:|(L x).im|≤h):
    ∀i j,imaginary (binary L) i x≤ imaginary (binary L) j x+h:=by
  have n:=abs_le.mp near
  intro i j;fin_cases i <;> fin_cases j <;> simp [imaginary,binary] <;> linarith

end EAC.ResultI.Weighted15.Fan
end
