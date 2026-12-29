import RR.Series
open MeasureTheory
open scoped Classical
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Enum RR.Transport
namespace RR.Cube
noncomputable section

def weight (v i : ℕ) := v * (2 * 2^(2*i))
def query (u v k j : ℕ) := code (ii k) (dd k*v)
  (dd k*u + vv k*weight v (ii k)) (uu k*weight v (ii k)) j

def termTest (u v : ℕ) (X : Record) (k : ℕ) :=
  (side k = 0 ∧ (uu k < vv k ∨ query u v k 1 ∈ X)) ∨
  (side k ≠ 0 ∧ vv k < uu k ∧ query u v k 0 ∈ X)

theorem query_num (u v j : ℕ) : Num (fun k => query u v k j) := by
  intro O
  have d : ActualTotalRecursiveIn O dd := projL .right
  have a : ActualTotalRecursiveIn O uu := projL (projR .right)
  have b : ActualTotalRecursiveIn O vv := projL (projR (projR .right))
  have w : ActualTotalRecursiveIn O (fun k => weight v (ii k)) :=
    product (.const v) (product (.const 2) (twoPow (product (.const 2) .left)))
  exact .pair .left (.pair (product d (.const v)) (.pair
    ((product d (.const u)).sum (product b w)) (.pair (product a w) (.const j))))

theorem term_test (u v : ℕ) : Test (termTest u v) := by
  have a : Num uu := fun _ => projL (projR .right)
  have b : Num vv := fun _ => projL (projR (projR .right))
  have c : Dec (fun k => side k = 0) := fun _ =>
    Check.eq (projR (projR (projR .right))) (.const 0)
  exact ((test_check c).and ((test_check (fun O => Check.lt (a O) (b O))).or
      (test_mem (query_num u v 1)))).or
    ((test_check (fun O => (c O).not)).and
      ((test_check (fun O => Check.lt (b O) (a O))).and (test_mem (query_num u v 0))))

theorem scaled_gap (u v : ℕ) (hv : 0 < v) (k : ℕ) (z : Point) (L : List (Measure Point)) :
    (weight v (ii k) : ℝ) *
       ((dd k:ℝ) * term z L (u/(v:ℝ)) (ii k) + vv k - uu k) =
    max ((weight v (ii k) : ℝ) * (vv k - (uu k : ℝ)))
      ((↑(dd k*u + vv k*weight v (ii k)) : ℝ) -
        ((↑(dd k*v) : ℝ)*high z (ii k) L + ↑(uu k*weight v (ii k)))) := by
  have g : (v : ℝ) > 0 := by exact_mod_cast hv
  have d : 0 ≤ (dd k : ℝ) := by positivity
  unfold term
  let I := high z (ii k) L
  rcases le_total (u/(v:ℝ)) I with h|h
  · have a := mul_le_mul_of_nonneg_left ((div_le_iff₀ g).mp h) d
    rw [max_eq_left (sub_nonpos.mpr h)]
    push_cast
    unfold I at a
    rw [max_eq_left (by linarith)]
    ring
  have a := mul_le_mul_of_nonneg_left ((le_div_iff₀ g).mp h) d
  rw [max_eq_right (sub_nonneg.mpr h)]
  push_cast
  unfold I at a
  rw [max_eq_right (by linarith)]
  unfold weight
  push_cast
  field_simp
  ring

theorem term_result (u v : ℕ) (hv : 0 < v) (z : Point) (L : List (Measure Point)) (k : ℕ) :
    termTest u v (realCuts (fun j => high z j L)) k ↔
      k ∈ realCuts (term z L (u/(v:ℝ))) := by
  have hw : (0:ℝ) < weight v (ii k) := by unfold weight; positivity
  have a := scaled_gap u v hv k z L
  simp only [termTest,query,real_low,real_high]
  unfold realCuts
  simp only [Set.mem_ofPred_eq]
  by_cases d : side k = 0
  · simp only [d,ite_true,ne_eq,not_true_eq_false,false_and,true_and,or_false]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hw, mul_zero,a,lt_max_iff]
    simp only [mul_pos_iff_of_pos_left hw,sub_pos,Nat.cast_lt]
  simp only [d,ite_false,ne_eq,not_false_eq_true,false_and,true_and,false_or]
  conv_rhs => rw [neg_pos,← mul_lt_mul_iff_right₀ hw,mul_zero,a,max_lt_iff]
  have g (x : ℝ) : (weight v (ii k) : ℝ)*x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hw : (weight v (ii k) : ℝ)*x < (weight v (ii k) : ℝ)*0 ↔ x < 0)
  simp only [g,sub_neg,Nat.cast_lt]

theorem term_exact (u v : ℕ) (hv : 0 < v) (z : Point) (L : List (Measure Point)) :
    Reduces (realCuts (term z L (u/(v:ℝ)))) (realCuts (fun j => high z j L)) := by
  exact ⟨_,term_test u v,Set.ext (term_result u v hv z L)⟩

theorem radius_cuts (u v : ℕ) (hv : 0 < v) (hu : u ≤ v) (z : Point)
    (L : List (Measure Point)) :
    Reduces (realCuts (fun _ => radius z L (u/(v:ℝ)))) (realCuts (fun j => high z j L)) :=
  (sum_exact z L ((div_le_one (by exact_mod_cast hv : (0:ℝ) < v)).mpr
    (by exact_mod_cast hu))).trans (term_exact u v hv z L)

end
end RR.Cube
