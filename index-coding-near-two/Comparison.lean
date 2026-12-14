module

public import Travel
public import Scale
public import Mathlib.Analysis.Real.Sqrt

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cut_ratio {F : Family V} (hf : Flat F) {e : ι → V}
    (he : trans (∑ i, e i) F = F) (hm : Mixed F e)
    (g : List V) (hg : Full g) {f : Finset ι → ℝ} (gg : Gauge F e f)
    {n r : ℕ} (l : List (Finset ι)) (B : Finset ι)
    (hc : ∀ i j, i ≠ j → (r:ℝ)^2 * sep B i j ≤ (n:ℝ)^2 * crossings l i j) :
    (r:ℝ) * f B ≤ n * (l.map f).sum := by
  have hc' : ∀ i j, i ≠ j → (r:ℝ)^2 * crossings [B] i j ≤ (n:ℝ)^2 * crossings l i j :=
    fun i j h => by simpa [crossings] using hc i j h
  obtain ⟨c,_,h⟩ := regularized_step hf he hm g hg hc'
  apply remove_smoothing hf g h
  · exact fun T m => (one_equal gg B r T m).symm.le
  · intro T m
    have hz := gg.2 m B 0
    simp only [zero_smul,Int.cast_zero,abs_zero,mul_zero] at hz
    simpa only [hz,zero_add] using many_upper gg l n T m 0

lemma sep_nonneg (B : Finset ι) (i j : ι) : 0 ≤ sep B i j := by
  unfold sep ori
  split_ifs <;> norm_num

lemma sep_one (B : Finset ι) (i j : ι) : sep B i j ≤ 1 := by
  simp only [sep,ori,mem_compl]
  split_ifs <;> norm_num at *

theorem compare_gauge {F : Family V} (hf : Flat F) {e : ι → V}
    (he : trans (∑ i, e i) F = F) (hm : Mixed F e)
    (g : List V) (hg : Full g) {f : Finset ι → ℝ} (gg : Gauge F e f)
    (l : List (Finset ι)) (B : Finset ι) (hB : 0 ≤ f B)
    {h : ℝ} (hp : 0 ≤ h)
    (hc : ∀ i j, i ≠ j → h * sep B i j ≤ crossings l i j) :
    Real.sqrt h * f B ≤ (l.map f).sum := by
  by_contra! hlt
  have hdiff := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (f B / (Real.sqrt h * f B - (l.map f).sum))
  let r := ⌊(n:ℝ) * Real.sqrt h⌋₊
  have hr : (r:ℝ) ≤ (n:ℝ) * Real.sqrt h := Nat.floor_le (by positivity)
  have hr' : (r:ℝ)^2 ≤ (n:ℝ)^2 * h := by
    simpa only [mul_pow, Real.sq_sqrt hp] using pow_le_pow_left₀ (by positivity) hr 2
  have hb : (r:ℝ) * f B ≤ n * (l.map f).sum := by
    apply cut_ratio hf he hm g hg gg
    intro i j hij
    calc
      _ ≤ ((n:ℝ)^2 * h) * sep B i j := mul_le_mul_of_nonneg_right hr' (sep_nonneg B i j)
      _ = (n:ℝ)^2 * (h * sep B i j) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc i j hij) (sq_nonneg _)
  have hh : (n:ℝ) * Real.sqrt h ≤ (r:ℝ)+1 := (Nat.lt_floor_add_one _).le
  linarith [(div_lt_iff₀ hdiff).mp hn, mul_le_mul_of_nonneg_right hh hB]

end CutBridge
