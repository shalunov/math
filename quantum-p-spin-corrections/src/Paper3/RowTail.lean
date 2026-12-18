module

public import Paper3.Witnesses
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {k m : ℕ} {D C : ℝ}

def row (k : ℕ) (D : ℝ) := 1+k*Real.exp (-D)
theorem row_pos (k : ℕ) (D : ℝ) : 0 < row k D := by unfold row; positivity

theorem far (hn : 0 < n) (x y : Spin n) (hu : 2*d x y ≤ n)
    (hl : D*n ≤ 2*(p:ℝ)*d x y) : |overlap x y ^ p| ≤ Real.exp (-D) := by
  have h := High.agreement hn x y
  have h₁ : 2*((d x y:ℝ)/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hx : 0 ≤ overlap x y := by linarith
  rw [abs_pow,abs_of_nonneg hx]
  have h₂ : overlap x y ≤ Real.exp (overlap x y-1) := by
    linarith [Real.add_one_le_exp (overlap x y-1)]
  apply (pow_le_pow_left₀ hx h₂ p).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have he : overlap x y-1 = -2*((d x y:ℝ)/n) := by linarith
  rw [he]
  field_simp
  linarith

theorem rows (hn : 0 < n) {f : Fin (k+1) → Spin n} (hf : f ∈ candidates n k m)
    (hu : 2*(2*(k+1)*m) ≤ n) (hl : D*n ≤ 2*(p:ℝ)*(m-1:ℕ)) (i : Fin (k+1)) :
    ∑ j, |overlap (f i) (f j)^p| ≤ row k D := by
  rw [← add_sum_erase _ _ (mem_univ i),overlap_self hn,one_pow,abs_one,row]
  apply add_le_add_right
  have h (j) (hj : j ∈ univ.erase i) : |overlap (f i) (f j)^p| ≤ Real.exp (-D) := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hf).2.2 i j (Ne.symm (mem_erase.mp hj).1)
    exact far hn _ _ (by omega) (hl.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁)
      (by positivity)))
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    Nat.add_sub_cancel]

def allHigh (f : Fin (k+1) → Spin n) (p : ℕ) (t : ℝ) :=
  {g : Couplings n p | ∀ i, high g t (f i)}

theorem all_meas (f : Fin (k+1) → Spin n) (p : ℕ) (t : ℝ) :
    MeasurableSet (allHigh f p t) := by
  unfold allHigh high
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const ((continuous_apply (f i)).comp continuous_U).measurable

theorem row_tail (f : Fin (k+1) → Spin n) (ht : 0 ≤ t) (hc : 0 < C)
    (hr : ∀ i, ∑ j, |overlap (f i) (f j)^p| ≤ C) :
    (disorder n p).real (allHigh f p t) ≤ Real.exp (-(n*(k+1:ℝ)*t^2/C)) := by
  let s := 2*t/C
  have hs : 0 ≤ s := by unfold s; positivity
  have hm := visitsLaplace f (fun _ => s) p
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Real.exp_pos _).ne')
  let b := (k+1:ℝ)*(s*(n*t))
  apply le_of_mul_le_mul_left _ (Real.exp_pos b)
  refine le_trans (le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) hi (Real.exp b)).trans (le_of_eq hm))) ?_
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine measureReal_mono ?_
    intro g hg
    apply Real.exp_le_exp.mpr
    have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hg i) hs
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hh
  rw [← Real.exp_add,Real.exp_le_exp]
  have hu (i) : (∑ j, s*s*overlap (f i) (f j)^p) ≤ s*s*C := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum (fun j _ => le_abs_self _)).trans (hr i))
      (mul_self_nonneg _)
  have hh := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)/4)).trans_eq
  unfold b s
  field_simp
  ring
end Paper3.Cut
