module
public import Steiner.Threshold

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


namespace Family

lemma offset {t : ℝ} (h : 1 < t) : 0 < t^2-1 := by nlinarith

def mkST (s t : ℝ) (hs : 1 < s) (ht : 1 < t) : Family :=
  ⟨s,t,√(t^2-1),√(s^2-1),hs,ht,Real.sqrt_pos.mpr (offset ht),Real.sqrt_pos.mpr (offset hs),
    Real.sq_sqrt (offset ht).le,Real.sq_sqrt (offset hs).le⟩

theorem noContact :
    ∃ w : Family, w.frame.h = 0 ∧ 0 < w.frame.δ 0 1 ∧ 0 < w.frame.δ 2 3 := by
  let w := mkST 2 2 (by norm_num) (by norm_num)
  have he : D w.s w.t w.p < 0 := by
    change D 2 2 (√(2^2-1)) < 0
    unfold D
    linarith [Real.sqrt_nonneg ((2:ℝ)^2-1)]
  have he' : D w.t w.s w.q < 0 := he
  exact ⟨w,by rw [w.count,ite_eq_right he.ne,ite_eq_right he'.ne],w.top.2.2.mpr he,w.bottom.2.2.mpr he'⟩

theorem doubleOverlap :
    ∃ w : Family, w.frame.h = 0 ∧ w.frame.δ 0 1 < 0 ∧ w.frame.δ 2 3 < 0 := by
  let w := mkST 6 6 (by norm_num) (by norm_num)
  have he : 0 < D w.s w.t w.p := by
    change 0 < D 6 6 (√(6^2-1))
    unfold D
    have hb : √((6:ℝ)^2-1) < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have he' : 0 < D w.t w.s w.q := he
  exact ⟨w,by rw [w.count,ite_eq_right he.ne',ite_eq_right he'.ne'],w.top.2.1.mpr he,w.bottom.2.1.mpr he'⟩

theorem twoContacts :
    ∃ w : Family, w.frame.h = 2 ∧ w.frame.δ 0 1 = 0 ∧ w.frame.δ 2 3 = 0 := by
  let f := fun x : ℝ => D x x (√(x^2-1))
  have hl : f 4 < 0 := by
    have hb : 3 < √((4:ℝ)^2-1) := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold f D; norm_num at hb ⊢; linarith
  have hr : 0 < f 5 := by
    have hb : √((5:ℝ)^2-1) < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    unfold f D; norm_num at hb ⊢; linarith
  have hc : Continuous f := by unfold f D; fun_prop
  obtain ⟨x,⟨hx,_⟩,he⟩ := intermediate_value_Icc (show (4:ℝ) ≤ 5 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (f 4) (f 5) from ⟨hl.le,hr.le⟩)
  let w := mkST x x (by linarith) (by linarith)
  have a : D w.s w.t w.p = 0 := he
  have b : D w.t w.s w.q = 0 := he
  exact ⟨w,by rw [w.count,ite_eq_left a,ite_eq_left b],w.top.1.mpr a,w.bottom.1.mpr b⟩

theorem oneContact :
    ∃ w : Family, w.frame.h = 1 ∧ w.frame.δ 0 1 = 0 ∧ 0 < w.frame.δ 2 3 := by
  let f := fun x : ℝ => D x 3 (√(3^2-1))
  have hl : f 7 < 0 := by
    have hb : (5:ℝ)/2 < √((3:ℝ)^2-1) := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold f D; norm_num at hb ⊢; linarith
  have hr : 0 < f 8 := by
    have hb : √((3:ℝ)^2-1) < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    unfold f D; norm_num at hb ⊢; linarith
  have hc : Continuous f := by unfold f D; fun_prop
  obtain ⟨x,⟨hx,_⟩,he⟩ := intermediate_value_Icc (show (7:ℝ) ≤ 8 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (f 7) (f 8) from ⟨hl.le,hr.le⟩)
  let w := mkST x 3 (by linarith) (by norm_num)
  have a : D w.s w.t w.p = 0 := he
  have b : D w.t w.s w.q < 0 := by
    have hlt : w.t < w.s := by change (3:ℝ) < x; linarith
    have hpq : w.p < w.q := by nlinarith [w.P,w.Q,w.psq,w.qsq,w.T]
    unfold D at *
    linarith [mul_lt_mul_of_pos_left hpq w.stp]
  exact ⟨w,by rw [w.count,ite_eq_left a,ite_eq_right b.ne],w.top.1.mpr a,w.bottom.2.2.mpr b⟩

end Family

/-- All three columns of the count table are attained. -/
theorem attainable (k : ℕ) (hk : k ≤ 2) : ∃ T : Frame,
    T.h = k ∧ Nat.card T.Strict = 4-2*k ∧ Nat.card T.Inclusive = 4-k := by
  have ex : ∃ T : Frame, T.h = k := by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
    · obtain ⟨w,h,_⟩ := Family.noContact
      exact ⟨w.frame,h⟩
    · obtain ⟨w,h,_⟩ := Family.oneContact
      exact ⟨w.frame,h⟩
    obtain ⟨w,h,_⟩ := Family.twoContacts
    exact ⟨w.frame,h⟩
  obtain ⟨T,rfl⟩ := ex
  exact ⟨T,rfl,T.steiner_count.2.2.2.1,T.steiner_count.2.2.2.2.1⟩

end Steiner
