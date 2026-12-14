module
public import Steiner.RepeatRoot
public import Steiner.Crossing
public import Steiner.Balls

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


variable {A B c y z s : ℝ}

lemma p_open (ha : 1 < A) : UnitOpen (p A) := by
  have hp : 0 < A+1 := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

lemma Vieta (ha : 1 < A) (hs : 0 < s) :
    Q A B c (1-s) y = 0 ∧ Q A B c (1-p A*s) y = 0 ↔
      A*(A-1)*s = D A c y ∧ K A B c y = 0 := by
  have hp : 0 < A+1 := by linarith
  have hA : 0 < A^2 := by nlinarith
  have hdiff : Q A B c (1-s) y - Q A B c (1-p A*s) y =
      (s-p A*s)*(2*(A*(A-1)*s-D A c y)) := by
    rw [Q_expand, Q_expand]
    unfold p
    field_simp
    ring
  have hfac : A^2*Q A B c (1-s) y - K A B c y =
      (A*(A+1)*s-D A c y)*(A*(A-1)*s-D A c y) := by
    rw [Q_expand]
    unfold K
    ring
  constructor
  · rintro ⟨h1,h2⟩
    have hn : 0 < s-p A*s := by nlinarith [(p_open ha).2]
    rw [h1,h2,sub_zero,eq_comm] at hdiff
    have he := (mul_eq_zero.mp hdiff).resolve_left hn.ne'
    have he' : A*(A-1)*s = D A c y := by linarith only [he]
    rw [he', sub_self, mul_zero, h1, mul_zero] at hfac
    exact ⟨he', by linarith only [hfac]⟩
  · rintro ⟨he,hk⟩
    rw [he, sub_self, mul_zero, hk, sub_zero] at hfac
    have h1 := (mul_eq_zero.mp hfac).resolve_left hA.ne'
    rw [h1, he, sub_self, mul_zero, mul_zero] at hdiff
    exact ⟨h1, by linarith only [hdiff]⟩

lemma cut_open (ha : 1 < A) (hc : A < c) : UnitOpen (cut A c) := by
  have hp : 0 < c+1 := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

lemma K_cut (ha : 1 < A) (hc : A < c) (B : ℝ) :
    K A B c (cut A c) = A^2 * Q A B c 0 (cut A c) := by
  have hp : 0 < c+1 := by linarith
  have hD : D A c (cut A c) = A*(A-1) := by
    unfold D cut
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  have hh := Q_expand A B c 1 (cut A c)
  rw [sub_self, hD] at hh
  unfold K
  rw [hD,hh]
  ring

lemma root_test (ha : 1 < A) (hb : 1 < B) (hg : 0 < A^2*B^2-c^2)
    (hy : UnitOpen y) (hk : K A B c y = 0) :
    D A c y < A*(A-1) ↔ gap A B c < 0 := by
  by_cases hc : A < c
  · have hp : 0 < c+1 := by linarith
    have hb' : 0 < B+1 := by linarith
    have ha' : 0 < A^2 := by nlinarith
    have ht := cut_open ha hc
    calc
      _ ↔ cut A c < y := by
          unfold cut D
          rw [div_lt_iff₀ hp]
          constructor <;> intro h <;> linarith only [h]
      _ ↔ K A B c (cut A c) < 0 := (K_strict hg hy hk ht).symm
      _ ↔ Q A B c 0 (cut A c) < 0 := by
          rw [K_cut ha hc]; constructor
          · intro hn
            by_contra! h0
            exact hn.not_ge (mul_nonneg ha'.le h0)
          exact mul_neg_of_pos_of_neg ha'
      _ ↔ cut A c < test B := by
          rw [Q_swap, axis_neg_iff hb A c ht.1.le]
      _ ↔ gap A B c < 0 := by
          unfold cut test gap
          rw [div_lt_div_iff₀ hp hb']
          constructor <;> intro h <;> linarith only [h]
  · have h0 : 0 < (A+1)*(1-y) := mul_pos (by linarith) (sub_pos.mpr hy.2)
    have h1 := mul_nonneg (sub_nonneg.mpr (not_lt.mp hc)) hy.1.le
    have h2 := mul_pos (show 0 < A+1 by linarith) (sub_pos.mpr hb)
    unfold D gap
    constructor <;> intro h <;> linarith

end Steiner
