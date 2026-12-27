import CHSlice

/-! Defects of separated periodic subintervals add, even when
a match crosses their boundaries with a variable displacement. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {A : Type} {u v : List A} {o t p b : ℕ}

def defect (u v : List A) (o t p b : ℕ) : ℝ :=
  t + (b:ℝ) - 2*best (crop u o t) (crop v p b)

theorem diff_bound (u v : List A) (o t p b : ℕ) :
    |(t:ℝ)-b| ≤ defect u v o t p b := by
  obtain ⟨M⟩ := attained (crop u o t) (crop v p b)
  have h₁ : (best (crop u o t) (crop v p b):ℝ) ≤ t := by
    exact_mod_cast (size_bounds M).1.trans ((crop_length _ _ _).le.trans (min_le_left _ _))
  have h₂ : (best (crop u o t) (crop v p b):ℝ) ≤ b := by
    exact_mod_cast (size_bounds M).2.trans ((crop_length _ _ _).le.trans (min_le_left _ _))
  unfold defect
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem nested_crop (u : List A) (o t i k : ℕ) (hk : i+k ≤ t) :
    crop (crop u o t) i k = crop u (o+i) k := by
  unfold crop
  rw [List.drop_take,List.drop_drop,List.take_take,min_eq_left (by omega)]

theorem split_defect (hx : o+t ≤ u.length) (hy : p+b ≤ v.length)
    {i : ℕ} (hi : i ≤ t) :
    ∃ z ≤ b, defect u v o i p z + defect u v (o+i) (t-i) (p+z) (b-z) ≤
      defect u v o t p b := by
  obtain ⟨z,hz,h⟩ := split_best (u:=crop u o t) (v:=crop v p b) i (by rwa [crop_exact hx])
  rw [crop_exact hy] at hz
  rw [crop_exact hx,crop_exact hy,nested_crop _ _ _ _ _ (by omega),
    nested_crop _ _ _ _ _ (by omega),nested_crop _ _ _ _ _ (by omega),
    nested_crop _ _ _ _ _ (by omega),add_zero,add_zero] at h
  refine ⟨z,hz,?_⟩
  unfold defect
  rw [Nat.cast_sub hi,Nat.cast_sub hz]
  have hc : (best (crop u o t) (crop v p b) : ℝ) ≤ (best (crop u o i) (crop v p z) : ℝ) +
      best (crop u (o+i) (t-i)) (crop v (p+z) (b-z)) := by exact_mod_cast h
  linarith

theorem period_defects {G L d N : ℕ} {β : ℝ}
    (hx : o+t ≤ u.length) (hy : p+b ≤ v.length)
    (hw : L ≤ G) (fit : d+N*G ≤ t)
    (sep : ∀ i < N, ∀ q k, q+k ≤ v.length → β ≤ defect u v (o+(d+i*G)) L q k) :
    N*β ≤ defect u v o t p b := by
  induction N generalizing t b with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact (abs_nonneg _).trans (diff_bound u v o t p b)
  | succ N ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨z,hz,h₁⟩ := split_defect hx hy (show d+N*G ≤ t by omega)
    have h₂ := ih (show o+(d+N*G) ≤ u.length by omega) (show p+z ≤ v.length by omega)
      le_rfl (fun i hi => sep i (Nat.lt_succ_of_lt hi))
    obtain ⟨q,hq,h₃⟩ := split_defect (show o+(d+N*G)+(t-(d+N*G)) ≤ u.length by omega)
      (show p+z+(b-z) ≤ v.length by omega) (show L ≤ t-(d+N*G) by omega)
    have h₄ := sep N (Nat.lt_succ_self _) (p+z) q (by omega)
    have h₅ := (abs_nonneg _).trans (diff_bound u v (o+(d+N*G)+L) (t-(d+N*G)-L)
      (p+z+q) (b-z-q))
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

theorem fbar_defect (hx : o+t ≤ u.length) (hy : p+b ≤ v.length)
    (ht : 0 < t) :
    fbar (crop u o t) (crop v p b) = defect u v o t p b / ((t:ℝ)+b) := by
  have h : 0 < (crop u o t).length + (crop v p b).length := by
    rw [crop_exact hx,crop_exact hy]; omega
  have ht' : 0 < (t:ℝ)+b := by positivity
  rw [fbar_eq h,crop_exact hx,crop_exact hy,Nat.cast_add,defect,sub_div,div_self ht'.ne']

end ToralAbC.Nested.Channel
