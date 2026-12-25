import Solution.Normal

/-! ## Normalizing the feasible point from the clipped scale LP -/
open Finset
namespace Cube.Fit.Norm
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t q : I → ℚ}

lemma mem_real_level (s : S t) : (s.val:ℝ) ∈ levels (realVec t) := by
  obtain ⟨j,_,hj⟩ := mem_image.mp s.property
  exact mem_image.mpr ⟨j,mem_univ _,congrArg (fun r : ℚ => (r:ℝ)) hj⟩

lemma level_sum (t : I → ℚ) (F : ℝ → ℝ) :
    (∑ s : S t, F s.val) = ∑ u ∈ levels (realVec t), F u := by
  apply sum_bij (fun s _ => (s.val : ℝ))
  · exact fun s _ => mem_real_level s
  · intro s _ u _ h
    apply Subtype.ext
    exact_mod_cast h
  · intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact ⟨atRow t j,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

omit [Fintype I] in
lemma live_keep {s : ℚ} {b c : I} (h : live A (realVec v) (s:ℝ) b c) :
    keep V v s b c = true := by
  obtain ⟨i,hi,ha⟩ := h
  have f (j) (hj : i ∈ A j) : s ≤ 1000 * (Fintype.card V : ℚ) * v j := by
    have u := ha j hj
    unfold realVec at u
    exact_mod_cast u
  exact decide_eq_true ⟨f b (mem_inter.mp hi).1,f c (mem_inter.mp hi).2⟩

lemma normalized_budget (d : ℝ → I → I → ℝ)
    (hp : ∀ s : S t, 0 < (s.val:ℝ))
    (h : (∑ u ∈ levels (realVec t), u * (∑ b, (q b:ℝ) * ∑ c, (q c:ℝ) * d u b c)) ≤ 1) :
    (∑ s : S t, ∑ b, ∑ c, (s.val:ℝ)^2 * (q b:ℝ) * (q c:ℝ) *
      (d s.val b c / (s.val:ℝ))) ≤ 1 := by
  rw [← level_sum] at h
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr rfl
  intro s _
  simp only [mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have e := hp s
  field_simp

/-- Feasibility at zero tolerance in the unit cube. The variables are
normalized by their scale. The Boolean mask removes only zero variables. -/
theorem witness (g : Good A (realVec v)) (w : Scales (realVec v) (realVec t))
    (hq : ∀ j, 0 ≤ (q j:ℝ)) (cq : dot (realVec q) (realVec v) ≤ 1) :
    ∃ x : X V t → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ Valid A v t q x 0 := by
  obtain ⟨δ,y,d,h,lo,_,budget,hδ,hd,_⟩ := clipped g w (q:=realVec q) hq cq
  let x : X V t → ℝ := Sum.elim
    (fun z => δ z.1.val z.2 / (z.1.val:ℝ))
    (Sum.elim (fun z => y z.1 z.2 / (t z.1:ℝ))
      (fun z => d z.1.val z.2.1 z.2.2 / (z.1.val:ℝ)))
  have p (j) : 0 < (t j:ℝ) := w.pos j
  have hp (s : S t) : 0 < (s.val:ℝ) := by
    obtain ⟨j,_,hj⟩ := mem_image.mp s.property
    rw [← hj]
    exact p j
  have yc (j i) : Y A x j i = y j i / (t j:ℝ) := by
    unfold Y
    split
    · rfl
    · rename_i hi
      rw [h.support j i hi,zero_div]
  have cc (s : S t) (b c) : C v x s b c = d s.val b c / (s.val:ℝ) := by
    unfold C
    split
    · rfl
    · rename_i hn
      have he := (hd _ (mem_real_level s) b c).2 (fun hl => hn (live_keep hl))
      rw [he,zero_div]
  have dc (s : S t) (i) : D x s i = δ s.val i / (s.val:ℝ) := rfl
  have sumy (j) (B : Finset V) : (∑ i ∈ B, Y A x j i) = (∑ i ∈ B, y j i) / (t j:ℝ) := by
    simp only [yc,Cube.sum_div]
  refine ⟨x,?_,?_⟩
  · have box {a b : ℝ} (u : 0 ≤ a) (v : a ≤ b) (hb : 0 < b) : 0 ≤ a/b ∧ a/b ≤ 1 :=
      ⟨div_nonneg u hb.le,(div_le_one hb).mpr v⟩
    rintro (⟨s,i⟩|⟨j,i⟩|⟨s,b,c⟩)
    · exact box (h.delta _ (mem_real_level s) i) (hδ _ (mem_real_level s) i).1 (hp s)
    · have ub : y j i ≤ (t j:ℝ) :=
        (single_le_sum (f := y j) (fun k _ => h.pos j k) (mem_univ i)).trans (h.high j)
      exact box (h.pos j i) ub (p j)
    · exact box (h.dpos _ (mem_real_level s) b c) (hd _ (mem_real_level s) b c).1 (hp s)
  constructor
  · intro j i
    rw [yc,dc,add_zero,sub_nonpos]
    exact div_le_div_of_nonneg_right (h.bound j i) (p j).le
  · intro j
    rw [sumy,add_zero,neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (lo j) (p j).le
  · intro j
    rw [sumy,add_zero]
    exact (div_le_one (p j)).mpr (h.high j)
  · intro j b
    rw [sumy,add_zero]
    exact div_le_div_of_nonneg_right (h.rows j b) (p j).le
  · intro s b c i hi
    rw [dc,cc,add_zero,sub_nonpos]
    exact div_le_div_of_nonneg_right (h.pair _ (mem_real_level s) b c i hi) (hp s).le
  · simp only [cc,add_zero]
    exact normalized_budget (q:=q) d hp budget

end Cube.Fit.Norm
