module
public import SKNetPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem simultaneous (hg : 0 ≤ Γ) (hb : 0 < β) (s : Finset (ℝ × Kern))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ g : Sample n, ∀ x ∈ s, |centeredMark Γ β x.1 x.2 g| < δ := by
  have a : Tendsto (fun n : ℕ => (s.card:ℝ) * (β^2 / (n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := β^2) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (s.card:ℝ)
  filter_upwards [eventually_gt_atTop 0,a.eventually (gt_mem_nhds (by positivity : 0 < δ^2))]
    with n hn e
  let f (x : ℝ × Kern) (g : Sample n) := centeredMark Γ β x.1 x.2 g ^ 2
  have i (x) (_ : x ∈ s) : Integrable (f x) (disorder n) := by
    have q : MemLp (centeredMark Γ β x.1 x.2) 2 (disorder n) :=
      (volume_ltwo hg hb n 1 x.1 x.2).sub (memLp_const _)
    exact (memLp_two_iff_integrable_sq q.aestronglyMeasurable).mp q
  obtain ⟨g,hg'⟩ := exists_le_integral (integrable_finsetSum s i)
  rw [integral_finsetSum s i] at hg'
  have h : (∑ x ∈ s, f x g) < δ^2 := by
    refine hg'.trans_lt ((sum_le_sum (s := s) (fun x _ => finite_variance hg hb hn x.1 x.2)).trans_lt ?_)
    simpa only [sum_const,nsmul_eq_mul] using e
  refine ⟨g,fun x hx => ?_⟩
  have d : f x g < δ^2 := lt_of_le_of_lt
    (single_le_sum (f := fun x => f x g) (fun _ _ => sq_nonneg _) hx) h
  exact abs_lt.mpr (by unfold f at d;constructor <;> nlinarith)

def contactValue (β : ℝ) (F : Kern → ℝ) (K D : Kern) :=
  F (shiftedMark (β^2/4) K D) - β^2/4 * ‖D‖^2

theorem touched_exp (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (K D : Kern) (g : Sample n) :
    touched Γ β 1 0 (β^2/4) K D g =
      Real.exp (n*contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) K D) := by
  rw [touched,zero_sub,contactValue,samplePressure,mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
    sub_eq_neg_add,Real.exp_add,Real.exp_log (volume_pos hg hb ..),mul_assoc]

theorem sample_choice (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) {r δ : ℝ}
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ s : Finset Kern, ∀ᶠ n in atTop, ∃ D ∈ s, physicalPressure n Γ β K ≤
      contactValue β (correctedPressure n Γ β 1) K D + β^2/4*(9*r)^2 + 3*δ := by
  obtain ⟨s,hs⟩ := marked_cover hg hb K hr
  let j (D : Kern) : ℝ × Kern := (-(β^2/4),shiftedMark (β^2/4) K D)
  have a := simultaneous hg hb (insert (0,K) (s.image j)) hd
  have b := (volume_exp_zero hd (2*s.card)).eventually (gt_mem_nhds zero_lt_one)
  refine ⟨s,?_⟩
  filter_upwards [hs,a,b,eventually_gt_atTop 0] with n h e u hn
  obtain ⟨g,p⟩ := e
  have v := (abs_lt.mp (p (0,K) (Finset.mem_insert_self ..))).1
  change -δ < samplePressure Γ β 1 0 g K - physicalPressure n Γ β K at v
  let R := samplePressure Γ β 1 0 g K
  let B := β^2/4*(9*r)^2
  by_contra! c
  have w (D) (hD : D ∈ s) :
      touched Γ β 1 0 (β^2/4) K D g ≤ Real.exp (n*(R-B-δ)) := by
    rw [touched_exp hg hb hn]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have t := (abs_lt.mp (p (j D) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hD)))).2
    have y := c D hD
    unfold contactValue
    unfold contactValue correctedPressure at y
    simp only [j,centeredMark,one_pow,one_mul] at t y
    unfold B R
    linarith
  have q := (h g).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum w) (Real.exp_pos _).le) (by norm_num))
  rw [sum_const,nsmul_eq_mul] at q
  have eq : Real.exp (n*R) = volumeZ Γ β 1 0 K g := by
    unfold R samplePressure
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.exp_log (volume_pos hg hb ..)]
  have y := mul_lt_mul_of_pos_right u (volume_pos hg hb 1 0 K g)
  rw [one_mul] at y
  apply y.not_ge
  refine q.trans_eq ?_
  rw [← eq]
  calc
    _ = 2 * s.card * (Real.exp (n*(β^2/4)*(9*r)^2) * Real.exp (n*(R-B-δ))) := by ring
    _ = _ := by rw [mul_assoc (2*(s.card:ℝ)),← Real.exp_add,← Real.exp_add];unfold B;congr 2;ring

-- REPORTS
end SK
end
end
#check SK.simultaneous
#print axioms SK.simultaneous
#check SK.touched_exp
#print axioms SK.touched_exp
#check SK.sample_choice
#print axioms SK.sample_choice
