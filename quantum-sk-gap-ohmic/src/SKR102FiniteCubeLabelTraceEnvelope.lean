module

public import SKR102TwoSlabFactorialTraceExchange

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal
namespace SK.PhysicalRenewal.Mehl

private theorem r102_ennreal_tsum_finset {ι I : Type*} (S : Finset ι) (F : ι→I→ℝ≥0∞) :
    (∑' i,∑ j∈S,F j i)=∑ j∈S,∑' i,F j i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S h ih =>
    simp only [Finset.sum_insert h,ENNReal.tsum_add,ih]

/-- Only the finite *number* of actual site label words enters the
absolute majorant. This is not a combinatorial identity for splitting
the original path measure. Words not satisfying closure may be set
to zero by the caller without changing the bound. -/
theorem r102_finite_cube_trace_label_envelope {I : Type*} (N r s : ℕ) (Γ : ℝ)
    (V : ((Fin r→Fin N)×(Fin s→Fin N))→I→ℝ) {M : ℝ} (hM : 0≤M)
    (h : ∀ w,(∑' i,ENNReal.ofReal |V w i|)≤ENNReal.ofReal M) :
    (∑' i, ENNReal.ofReal |Γ^(r+s)*(∑ w,V w i)|)≤
      ENNReal.ofReal (M*((N:ℝ)*|Γ|)^(r+s)) := by
  classical
  let W := (Fin r→Fin N)×(Fin s→Fin N)
  have B : (∑' i,ENNReal.ofReal |∑ w,V w i|)≤
      ENNReal.ofReal ((Fintype.card W:ℝ)*M) := by
    calc
      _ ≤ ∑' i,∑ w,ENNReal.ofReal |V w i| := by
        apply ENNReal.tsum_le_tsum
        intro i
        have b := ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs (fun w=>V w i) Finset.univ)
        rwa [ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)] at b
      _ = ∑ w,∑' i,ENNReal.ofReal |V w i| := r102_ennreal_tsum_finset Finset.univ _
      _ ≤ ∑ _ : W,ENNReal.ofReal M := Finset.sum_le_sum fun w _=>h w
      _ = _ := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hM)]
        simp [nsmul_eq_mul]
  simp_rw [abs_mul,abs_pow,ENNReal.ofReal_mul (pow_nonneg (abs_nonneg Γ) _)]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl B).trans_eq ?_
  rw [←ENNReal.ofReal_mul (pow_nonneg (abs_nonneg Γ) _)]
  congr 1
  simp only [W,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_add]
  ring

#print axioms r102_finite_cube_trace_label_envelope
end SK.PhysicalRenewal.Mehl
