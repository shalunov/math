module

public import Minkowski50.Nearest
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

def upsq (x : ℝ) := max x 0 ^ 2

lemma upsq_mono : Monotone upsq :=
  fun _ _ h => (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr
    (max_le_max h le_rfl)

lemma upsq_pair (x : ℝ) : upsq x + upsq (-x) = x^2 := by
  unfold upsq
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

lemma upsq_pair_bound (e h : ℝ) (hh : 0 < h) :
    upsq (2*e+h) + upsq (-2*e+h) ≤ (4+2*h)*e^2 + (2*h+2*h^2) := by
  have h0 : ∀ t : ℝ, 0 ≤ t →
      upsq (2*t+h) + upsq (-2*t+h) ≤ (4+2*h)*t^2 + (2*h+2*h^2) := by
    intro t ht
    have hle := upsq_mono (show -2*t+h ≤ h by linarith)
    refine (add_le_add le_rfl hle).trans ?_
    unfold upsq
    rw [max_eq_left (by positivity : 0 ≤ 2*t+h),max_eq_left hh.le]
    nlinarith only [mul_nonneg hh.le (sq_nonneg (t-1))]
  rcases le_total 0 e with he|he
  · apply h0 _ he
  · simpa only [mul_neg,neg_mul,neg_neg,neg_sq,add_comm] using h0 (-e) (neg_nonneg.mpr he)

def spair (A : Mat n) (i : Fin n) (h : ℝ) (y : Tor n) : ℝ :=
  upsq (slopeQ A i h y) + upsq (-slopeQ A i h (y-shift A i h))

lemma cont_upsq : Continuous upsq := (continuous_id.max continuous_const).pow 2

lemma cont_spair (A : Mat n) (i : Fin n) (h : ℝ) : Continuous (spair A i h) :=
  (cont_upsq.comp (cont_slopeQ A i h)).add
    (cont_upsq.comp ((cont_slopeQ A i h).comp (continuous_id.sub continuous_const)).neg)

lemma sum_spair {A : Mat n} (hA : A.det ≠ 0) {h : ℝ} (hh : 0 < h) (y : Tor n) :
    ∑ i, spair A i h y ≤ (4+2*h) * Q A y + n*(2*h+2*h^2) := by
  obtain ⟨x,rfl,hx⟩ := nearest hA y
  rw [hx,squared,Finset.mul_sum,show (n:ℝ)*(2*h+2*h^2) = ∑ _ : Fin n, (2*h+2*h^2) from by simp [mul_add],← Finset.sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  have hp : slopeQ A i h (circle x) ≤ 2*(A *ᵥ x) i + h := by
    rw [slopeQ,div_le_iff₀ hh,hx]
    linarith [Q_le_shift hA i h x]
  have hm : -slopeQ A i h (circle x-shift A i h) ≤ -2*(A *ᵥ x) i + h := by
    have hj := Q_le_shift hA i (-h) x
    rw [shift_neg,← sub_eq_add_neg] at hj
    rw [slopeQ,sub_add_cancel,← neg_div,div_le_iff₀ hh,hx]
    linarith
  exact (add_le_add (upsq_mono hp) (upsq_mono hm)).trans (upsq_pair_bound _ _ hh)

lemma integral_spair (A : Mat n) (i : Fin n) (h : ℝ) :
    (∫ y, spair A i h y ∂μ n) = ∫ y, slopeQ A i h y ^ 2 ∂μ n := by
  let g := fun y => upsq (-slopeQ A i h y)
  have hg : Continuous g := cont_upsq.comp (cont_slopeQ A i h).neg
  have hf : Integrable (fun y => upsq (slopeQ A i h y)) (μ n) := tor_integrable (cont_upsq.comp (cont_slopeQ A i h))
  have hi : Integrable (fun y => g (y-shift A i h)) (μ n) :=
    tor_integrable (hg.comp (continuous_id.sub continuous_const))
  change (∫ y, upsq (slopeQ A i h y) + g (y-shift A i h) ∂μ n) = _
  rw [integral_add hf hi,
    integral_sub_right_eq_self g,← integral_add hf (tor_integrable hg)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => upsq_pair _)

theorem difference_energy {A : Mat n} (hA : A.det ≠ 0) {h : ℝ} (hh : 0 < h) :
    ∑ i, (∫ y, slopeQ A i h y ^ 2 ∂μ n) ≤
    (4+2*h) * M A + n*(2*h+2*h^2) := by
  have hi : ∀ i ∈ (univ : Finset (Fin n)), Integrable (spair A i h) (μ n) :=
    fun i _ => tor_integrable (cont_spair A i h)
  have hq := (Q_integrable A).const_mul (4+2*h)
  simp_rw [← integral_spair]
  rw [← integral_finsetSum _ hi]
  have h' := integral_mono (integrable_finsetSum _ hi)
    (hq.add (integrable_const (n*(2*h+2*h^2)))) (sum_spair hA hh)
  simpa [integral_add hq (integrable_const _), integral_const_mul, M] using h'

end Inhomogeneous
end
