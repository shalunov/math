module

public import QuotaFeas
import Mathlib.Tactic.Linarith

/-! Exact rational constrained support duality on compact quota spaces. -/

public section

open scoped BigOperators Classical
open Set

namespace InvariantsUniversality.Transport.Quotas

variable {S J : Type*} [TopologicalSpace S] [Nonempty S] [CompactSpace S]

/-- Split the finite test after adjoining one extra objective coordinate. -/
theorem quotaWeight_option (r : Option J →₀ ℚ) (p : Option J → ℝ) :
    quotaWeight r p = (r none : ℝ) * p none + quotaWeight r.some (fun j => p (some j)) := by
  unfold quotaWeight
  simpa only [Rat.smul_def] using r.sum_option_index_smul p

/-- Quotas and prices (the exact rational Lagrange part). An arbitrary
feasible family has an attaining primal point; the Lagrange costs have
its value as their infimum. No multiplier attainment is claimed. -/
theorem compact_quota_constrained_max_eq_rational_inf
    (g : J → S → ℝ) (c : J → ℝ) (w : S → ℝ)
    (hg : ∀ j, UpperSemicontinuous (g j)) (hw : UpperSemicontinuous w)
    (hmix : JointQuotaMix (fun j : Option J => j.elim w g))
    (hfeas : ∃ x : S, ∀ j, c j ≤ g j x) :
    ∃ x : S, (∀ j, c j ≤ g j x) ∧
      (∀ y : S, (∀ j, c j ≤ g j y) → w y ≤ w x) ∧
      IsGLB {v : ℝ | ∃ r : J →₀ ℚ, (∀ j, 0 ≤ r j) ∧
        quotaSupport (fun y => w y + quotaWeight r (fun j => g j y)) - quotaWeight r c = v} (w x) := by
  classical
  let K := quotaFeasibleSet g c
  have hK : IsCompact K := (quotaFeasibleSet_closed g c hg).isCompact
  obtain ⟨x,hx,hxMax⟩ := (hw.upperSemicontinuousOn K).exists_isMaxOn hfeas hK
  refine ⟨x,hx,fun y hy => hxMax hy,⟨?_,?_⟩⟩
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨_,_,hq⟩ := quotaSupport_attained
      (fun y => w y + quotaWeight r (fun j => g j y)) (hw.add (quotaWeight_usc g hg r hr))
    have hl := hq x
    change w x + quotaWeight r (fun j => g j x) ≤ _ at hl
    linarith [quotaWeight_mono hr hx]
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    let t := w x + ε
    let G : Option J → S → ℝ := fun j => j.elim w g
    let C : Option J → ℝ := fun j => j.elim t c
    have hG (j : Option J) : UpperSemicontinuous (G j) := by
      cases j with
      | none => exact hw
      | some j => exact hg j
    have hnot : ¬∃ y : S, ∀ j, C j ≤ G j y := by
      rintro ⟨y,hy⟩
      have hyt : t ≤ w y := hy none
      exact (not_le_of_gt (lt_add_of_pos_right (w x) hε))
        (hyt.trans (hxMax (show y ∈ K from fun j => hy (some j))))
    obtain ⟨r,hsep⟩ := not_forall.mp (mt (compact_quotas_iff_rational_tests G C hG hmix).2 hnot)
    have hr (j : Option J) : 0 ≤ r j := by
      by_contra h
      exact hsep (fun hr₀ => (h (hr₀ j)).elim)
    have hs (y : S) : quotaWeight r (fun j => G j y) < quotaWeight r C := by
      by_contra! h
      exact hsep (fun _ => ⟨y,h⟩)
    have hrS (j : J) : 0 ≤ r.some j := hr (some j)
    have hsep' (y : S) : (r none : ℝ) * w y + quotaWeight r.some (fun j => g j y) <
        (r none : ℝ) * t + quotaWeight r.some c := by
      have H := hs y
      rw [quotaWeight_option, quotaWeight_option] at H
      exact H
    have hr0 : 0 < r none := by
      by_contra h
      have hz : r none = 0 := le_antisymm (le_of_not_gt h) (hr none)
      obtain ⟨y,hy⟩ := hfeas
      have H := hsep' y
      simp only [hz, Rat.cast_zero, zero_mul, zero_add] at H
      exact H.not_ge (quotaWeight_mono hrS hy)
    let m := quotaScale (r none)⁻¹ r.some
    have hm (j : J) : 0 ≤ m j := by
      change 0 ≤ (r none)⁻¹ * r.some j
      exact mul_nonneg (inv_nonneg.mpr hr0.le) (hrS j)
    have hnorm (p : J → ℝ) : (r none : ℝ) * quotaWeight m p = quotaWeight r.some p := by
      change (r none : ℝ) * quotaWeight (quotaScale (r none)⁻¹ r.some) p = _
      rw [quotaWeight_scale, ← mul_assoc, ← Rat.cast_mul, mul_inv_cancel₀ hr0.ne',
        Rat.cast_one, one_mul]
    let U : S → ℝ := fun y => w y + quotaWeight m (fun j => g j y)
    have hU : UpperSemicontinuous U := hw.add (quotaWeight_usc g hg m hm)
    obtain ⟨y,hy,_⟩ := quotaSupport_attained U hU
    have hyb : U y - quotaWeight m c < t := by
      apply (mul_lt_mul_iff_right₀ (Rat.cast_pos.mpr hr0)).mp
      rw [mul_sub, hnorm]
      change (r none : ℝ) * (w y + quotaWeight m (fun j => g j y)) -
        quotaWeight r.some c < _
      rw [mul_add, hnorm]
      linarith [hsep' y]
    have hval : b ≤ quotaSupport U - quotaWeight m c := hb ⟨m,hm,rfl⟩
    rw [← hy] at hval
    exact hval.trans hyb.le

end InvariantsUniversality.Transport.Quotas

