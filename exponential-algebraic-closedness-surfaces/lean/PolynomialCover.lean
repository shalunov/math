module
public import PeriodScale
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {n p w N : ℕ}

def center (i : Fin p → Fin N) : Space p := fun j => ((i j).val + (1/2 : ℝ))/N

theorem center_mem (h : 0 < N) (i : Fin p → Fin N) : cube (center i) := by
  have hp : 0 < (N:ℝ) := by positivity
  intro j
  unfold center
  refine ⟨by positivity,(div_lt_one hp).mpr ?_⟩
  have hh : ((i j).val : ℝ)+1 ≤ N := by exact_mod_cast (i j).isLt
  linarith

theorem center_cover (h : 0 < N) {y : Space p} (hy : cube y) :
    ∃ i : Fin p → Fin N, near (N:ℝ)⁻¹ (center i) y := by
  have hp : 0 < (N:ℝ) := by positivity
  have h0 (j) : 0 ≤ y j*N := mul_nonneg (hy j).1.le hp.le
  let i : Fin p → Fin N := fun j => ⟨⌊y j * N⌋₊,(Nat.floor_lt (h0 j)).mpr
    (mul_lt_of_lt_one_left hp (hy j).2)⟩
  refine ⟨i,fun j => ?_⟩
  have hh : ((i j).val:ℝ) ≤ y j*N := Nat.floor_le (h0 _)
  have hh' : y j*N < ((i j).val:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [center,← one_div,sub_div' hp.ne',abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le

def threshold (p w : ℕ) := (loss p (order p w) + 3)*(1+Fintype.card (Box p (side p w)))

def boundedInteger (N w : ℕ) (x : Space n) :=
  ∃ z : Fin n → ℤ, (∀ i, |(z i:ℝ)| ≤ (N:ℝ)^w) ∧ (fun i => (z i:ℝ)) = x

theorem polynomial_cover (s : RowsOf p n)
    {f : Space p → Box p (side p w) → ℝ} (hf : BoundedChart (order p w) f)
    (hn : threshold p w ≤ N) :
    ∃ d : (Fin p → Fin N) → Box p (side p w) → ℝ, (∀ i, d i ≠ 0) ∧
    ∀ x, boundedInteger N w x → ∀ i,
      (∃ y, cube y ∧ near (N:ℝ)⁻¹ (center i) y ∧ f y = scaled s ((N:ℝ)^w) x) → x ∈ zeroSet s (d i) := by
  classical
  have hN : 0 < N := lt_of_lt_of_le (by unfold threshold; positivity) hn
  have h1 : loss p (order p w)*(1+Fintype.card (Box p (side p w))) < N := by
    unfold threshold at hn
    nlinarith
  have h2 : 2*Fintype.card (Box p (side p w)) + 1 ≤ N := by
    unfold threshold at hn
    nlinarith
  have hH : 0 < (N^w)^((p+1)*side p w) := by positivity
  choose c hc hh using fun i : Fin p → Fin N =>
    chart_cut hf (mass p w) h1 h2 hH (exponent p w N) (center_mem hN i)
  choose d hd hh' using fun i => descaled s (show 0 < (N:ℝ)^w by positivity) (hc i)
  refine ⟨d,hd,?_⟩
  rintro _ ⟨z,_,rfl⟩ i ⟨y,hy,hi,he⟩
  apply hh' i
  have hint := scaled_integral (b := side p w) s (pow_pos hN w) z
  rw [Nat.cast_pow,← he] at hint
  rw [← he]
  exact hh i y hy hi hint

end EAC.ResultI.Count.HP
end
