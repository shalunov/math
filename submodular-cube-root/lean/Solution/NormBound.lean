import Solution.Normal

/-! Uniform squared-norm bound for the projection oracle. The budget uses
only the kept pairs, so each retained factor s*q_j is at most 1000*n. -/
open Finset
namespace Cube.Fit.Norm
variable {I V : Type} [Fintype I] [Fintype V]

def coefficientCap (n m : ℕ) := 2 + n + m^3 * (1000*n)^2

def K (V : Type) [Fintype V] (t : I → ℚ) : ℕ :=
  precision V * (1 + Fintype.card (X V t) *
    (coefficientCap (Fintype.card V) (Fintype.card I))^2)

lemma K_ge (V : Type) [Fintype V] (t : I → ℚ) : precision V ≤ K V t := by
  unfold K
  rw [mul_add,mul_one]
  exact Nat.le_add_right ..

lemma levelCount (t : I → ℚ) : Fintype.card (S t) ≤ Fintype.card I := by
  rw [Fintype.card_coe]
  exact card_image_le.trans (card_univ.le)

lemma dim_raw (V : Type) [Fintype V] (t : I → ℚ) :
    Fintype.card (X V t) ≤
      Fintype.card I * Fintype.card V +
      (Fintype.card I * Fintype.card V + Fintype.card I * (Fintype.card I * Fintype.card I)) := by
  simp only [X,Fintype.card_sum,Fintype.card_prod]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (levelCount t))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (levelCount t)) _)

variable [DecidableEq I] [DecidableEq V]
  {vs : List V} {js : List I} {A : I → Finset V} {v t q : I → ℚ}

omit [DecidableEq I] in
private lemma retained (V : Type) [Fintype V] (w : Scales (realVec v) (realVec t))
    (hq : ∀ j, 0 ≤ (q j:ℝ)) (cq : dot (realVec q) (realVec v) ≤ 1)
    (s : S t) (j : I) (h : s.val ≤ 1000*(Fintype.card V:ℚ)*v j) :
    0 ≤ (s.val:ℝ)*q j ∧ (s.val:ℝ)*q j ≤ 1000*(Fintype.card V:ℝ) := by
  have hs : 0 < (s.val:ℝ) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp s.property
    rw [← hi]
    exact w.pos i
  have hn (i) : 0 ≤ (v i:ℝ) := by
    change 0 ≤ realVec v i
    linarith [w.pos i,w.low i]
  have hu : (q j:ℝ)*(v j:ℝ) ≤ 1 :=
    (single_le_sum (f := fun i => (q i:ℝ)*v i)
      (fun i _ => mul_nonneg (hq i) (hn i)) (mem_univ j)).trans cq
  have he : (s.val:ℝ) ≤ 1000*(Fintype.card V:ℝ)*v j := by exact_mod_cast h
  refine ⟨mul_nonneg hs.le (hq _),?_⟩
  linarith only [mul_le_mul_of_nonneg_right he (hq j),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 1000*(Fintype.card V:ℝ) by positivity)]

private lemma budget_bound (w : Scales (realVec v) (realVec t))
    (hq : ∀ j, 0 ≤ (q j:ℝ)) (cq : dot (realVec q) (realVec v) ≤ 1)
    (l : X V t) :
    |((budgetF V v t q).a l : ℝ)| ≤ (Fintype.card I:ℝ)^3 * (1000*Fintype.card V:ℝ)^2 := by
  let n := (Fintype.card V:ℝ)
  let m := (Fintype.card I:ℝ)
  let F := fun (s : S t) (b c : I) =>
    (s.val:ℝ)^2 * (q b:ℝ) * (q c:ℝ) * ((C v (unitVec l) s b c:ℚ):ℝ)
  have bound (s : S t) (b c : I) : |F s b c| ≤ (1000*n)^2 := by
    unfold F C
    split
    · rename_i h
      obtain ⟨hb,hc⟩ := of_decide_eq_true h
      have B := retained V w hq cq s b hb
      have H := retained V w hq cq s c hc
      unfold unitVec
      split
      · rw [Rat.cast_one,mul_one,show (s.val:ℝ)^2 * (q b:ℝ) * (q c:ℝ) =
            ((s.val:ℝ)*q b) * ((s.val:ℝ)*q c) by ring,abs_of_nonneg (mul_nonneg B.1 H.1),sq]
        exact mul_le_mul B.2 H.2 H.1 (by positivity)
      · rw [Rat.cast_zero,mul_zero,abs_zero];positivity
    · rw [Rat.cast_zero,mul_zero,abs_zero];positivity
  simp only [budgetF,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]
  change |∑ s, ∑ b, ∑ c, F s b c| ≤ m^3*(1000*n)^2
  refine le_trans (b := ∑ _s : S t, ∑ _b : I, ∑ _c : I, (1000*n)^2) ?_ ?_
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => bound s b c)
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card (S t):ℝ) ≤ m := Nat.cast_le.mpr (levelCount t)
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    unfold m
    exact le_of_eq (by ring)

private lemma coord_bound (w : Scales (realVec v) (realVec t))
    (hq : ∀ j, 0 ≤ (q j:ℝ)) (cq : dot (realVec q) (realVec v) ≤ 1)
    (r : Descent.Facet (X V t)) (hr : r ∈ facets vs js A v t q) (l : X V t) :
    |(r.a l : ℝ)| ≤ (coefficientCap (Fintype.card V) (Fintype.card I):ℝ) := by
  have one (k : X V t) : |(unitVec l k:ℝ)| ≤ 1 := by
    unfold unitVec
    split <;> norm_num
  have Y₁ (j i) : |((Y A (unitVec l) j i:ℚ):ℝ)| ≤ 1 := by
    unfold Y
    split
    · exact one _
    · norm_num
  have Ysum (j) (U : Finset V) : |((∑ i ∈ U, Y A (unitVec l) j i : ℚ):ℝ)| ≤ Fintype.card V := by
    rw [Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => Y₁ j i).trans ?_)
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ U)
  have C₁ (s : S t) (b c) : |((C v (unitVec l) s b c:ℚ):ℝ)| ≤ 1 := by
    unfold C
    split
    · exact one _
    · norm_num
  have D₁ (s : S t) (i) : |((D (unitVec l) s i:ℚ):ℝ)| ≤ 1 := one _
  unfold coefficientCap
  push_cast
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have hz : (0:ℝ) ≤ (Fintype.card I:ℝ)^3 * (1000*Fintype.card V:ℝ)^2 := by positivity
  simp only [facets,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hr
  rcases hr with rfl | (⟨j,_,rfl | rfl | (⟨i,_,rfl⟩ | ⟨b,_,rfl⟩)⟩ | ⟨j,_,b,_,c,_,i,_,rfl⟩)
  · linarith only [hn,budget_bound w hq cq l]
  · simp only [lowF,Rat.cast_neg,abs_neg]
    linarith only [Ysum j univ,hz]
  · exact (Ysum j univ).trans (by linarith only [hz])
  · simp only [boundF,Rat.cast_sub]
    exact (abs_sub _ _).trans (by linarith only [Y₁ j i,D₁ (atRow t j) i,hn,hz])
  · exact (Ysum j (A b)).trans (by linarith only [hz])
  · simp only [pairF,Rat.cast_sub]
    exact (abs_sub _ _).trans (by linarith only [D₁ (atRow t j) i,C₁ (atRow t j) b c,hn,hz])

theorem facets_bound (w : Scales (realVec v) (realVec t))
    (hq : ∀ j, 0 ≤ (q j:ℝ)) (cq : dot (realVec q) (realVec v) ≤ 1) :
    ∀ r ∈ facets vs js A v t q, (precision V:ℝ)*(∑ i, (r.a i:ℝ)^2) ≤ K V t := by
  intro r hr
  have h := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (coord_bound w hq cq r hr i) 2
  simp only [sq_abs,sum_const,card_univ,nsmul_eq_mul] at h
  unfold K
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

end Cube.Fit.Norm

