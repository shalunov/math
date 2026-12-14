module

public import CutBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite, unnormalized entropy proof for uniform zero-error index codes. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {Ω J : Type*}

structure Cells (Ω : Type*) where
  box : Ω → Finset Ω
  refl : ∀ x, x ∈ box x
  equal : ∀ {x y}, y ∈ box x → box y = box x

namespace Cells

lemma symm (R : Cells Ω) {x y : Ω} (h : y ∈ R.box x) : x ∈ R.box y := by
  rw [R.equal h]
  exact R.refl _

lemma incl (R : Cells Ω) {x y z : Ω} (h : y ∈ R.box x) (t : z ∈ R.box y) :
    z ∈ R.box x := by rwa [R.equal h] at t

def count (R : Cells Ω) (x : Ω) : ℝ := (R.box x).card

lemma pos (R : Cells Ω) (x : Ω) : 0 < R.count x :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_,R.refl x⟩)

lemma same (R : Cells Ω) {x y : Ω} (h : y ∈ R.box x) : R.count y = R.count x := by
  unfold count
  rw [R.equal h]

lemma scatter (R : Cells Ω) {s : Finset Ω}
    (h : ∀ x ∈ s, ∀ y ∈ s, y ∈ R.box x) :
    ∑ y ∈ s, (R.count y)⁻¹ ≤ 1 := by
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have he : s ⊆ R.box x := fun y hy => h x hx y hy
    calc
      _ = ∑ _y ∈ s, (R.count x)⁻¹ :=
        sum_congr rfl fun y hy => by rw [R.same (he hy)]
      _ ≤ (R.count x)*(R.count x)⁻¹ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) (inv_nonneg.mpr (R.pos x).le)
      _ = _ := mul_inv_cancel₀ (R.pos x).ne'
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma cover (R : Cells Ω) (s : Finset Ω) (t : Finset J) (P : Ω → J → Prop)
    [∀ x y, Decidable (P x y)]
    (h : ∀ j ∈ t, ∀ x ∈ s, ∀ y ∈ s, P x j → P y j → y ∈ R.box x) :
    ∑ x ∈ s, ∑ j ∈ t, (if P x j then (R.count x)⁻¹ else 0) ≤ (t.card : ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ t, (1:ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      apply scatter
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact h j hj x hx y hy hx' hy'
    _ = _ := by simp

variable [Fintype Ω]

lemma recount (R : Cells Ω) (f : Ω → ℝ) :
    ∑ x, R.count x * f x = ∑ y, ∑ x ∈ R.box y, f x := by
  calc
    _ = ∑ x, ∑ y, if y ∈ R.box x then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter]
      congr 1
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨R.symm,R.symm⟩

lemma log_average (a b : Ω → ℝ) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (he : ∑ x, a x / b x ≤ (Fintype.card Ω : ℝ)) :
    ∑ x, log (a x) ≤ ∑ x, log (b x) := by
  rw [← sub_nonpos, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x, (a x/b x-1) := by
      apply sum_le_sum
      intro x _
      rw [← log_div (ha x).ne' (hb x).ne']
      exact log_le_sub_one_of_pos (div_pos (ha x) (hb x))
    _ ≤ 0 := by simpa [sum_sub_distrib] using sub_nonpos.mpr he

def uncertainty (R : Cells Ω) : ℝ := ∑ x, Real.log (R.count x)

lemma refine_by_label [Fintype J] [Nonempty J] (R S : Cells Ω) (g : Ω → J)
    (h : ∀ x y, y ∈ S.box x → g x = g y → y ∈ R.box x) :
    S.uncertainty ≤ R.uncertainty + (Fintype.card Ω:ℝ)*Real.log (Fintype.card J) := by
  have hj : 0 < (Fintype.card J:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=J))
  have ht (y : Ω) : ∑ x ∈ S.box y, (R.count x)⁻¹ ≤ (Fintype.card J:ℝ) := by
    have he := R.cover (S.box y) univ (fun x j => g x = j)
      (fun _ _ x hx z hz h1 h2 => h x z (S.incl (S.symm hx) hz) (h1.trans h2.symm))
    simpa using he
  have hu : ∑ x, S.count x / (R.count x * Fintype.card J) ≤ (Fintype.card Ω:ℝ) := by
    calc
      _ = (∑ x, S.count x * (R.count x)⁻¹) / (Fintype.card J:ℝ) := by
        simp only [div_eq_mul_inv,mul_inv_rev,Finset.sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := by
        rw [div_le_iff₀ hj,recount S (fun x => (R.count x)⁻¹)]
        simpa only [sum_const,card_univ,nsmul_eq_mul] using
          (sum_le_sum (s:=univ) fun y _ => ht y)
  have hw := log_average S.count (fun x => R.count x * Fintype.card J)
    S.pos (fun x => mul_pos (R.pos x) hj) hu
  simpa only [uncertainty,log_mul (R.pos _).ne' hj.ne',sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul] using hw

end Cells
end Index
