import IUA41Cut
import IUA41Root

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace IUA41

variable {Z D : Type} [MeasurableSpace Z]

namespace Grid
variable {G : Grid Z D} {μ : Measure Z} (f : G.Hilb μ)

def squares (w : Z × ℕ) := ‖f w‖ₑ ^ 2

theorem msquares : Measurable (squares f) :=
  (Lp.stronglyMeasurable f).measurable.enorm.pow_const (2 : ℕ)

theorem lintegral_squares_ne_top : (∫⁻ w, squares f w ∂G.law μ) ≠ ∞ := by
  have h := Lp.memLp f
  rw [memLp_iff, energy_norm (Lp.stronglyMeasurable f).measurable] at h
  intro e
  unfold squares at e
  rw [e, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

def cutoff (n : ℕ) := ENNReal.ofReal (1 / ((n:ℝ)+1))

theorem cutoff_pos (n : ℕ) : cutoff n ≠ 0 := by
  rw [cutoff, ENNReal.ofReal_ne_zero_iff]
  positivity

def threshold (n : ℕ) : G.Cut where
  slots z := {i | G.valid z i ∧ cutoff n ≤ squares f (z,i)}
  valid _ _ hi := hi.1
  test i := (G.test i).inter (measurableSet_le measurable_const
    ((msquares f).comp (measurable_id.prodMk measurable_const)))

theorem threshold_entry {z : Z} {i : ℕ} (h : G.valid z i) (hn : f (z,i) ≠ 0) :
    ∃ n, i ∈ (threshold f n).slots z := by
  obtain ⟨n,h₁⟩ := exists_nat_one_div_lt (sq_pos_of_ne_zero hn)
  refine ⟨n,h,?_⟩
  rw [squares,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _) 2,sq_abs]
  exact ENNReal.ofReal_le_ofReal h₁.le

theorem threshold_finite :
    ∀ᵐ z ∂μ, ∀ n, ((threshold f n).slots z).Finite := by
  have h := lintegral_squares_ne_top f
  rw [G.integral μ (msquares f)] at h
  filter_upwards [ae_lt_top (G.mtotal (msquares f)) h] with z hz
  intro n
  have hs := ENNReal.finite_const_le_of_tsum_ne_top
    (a := fun i : G.Slots z => squares f (z,i.val)) hz.ne (cutoff_pos n)
  apply (hs.image Subtype.val).subset
  intro i hi
  exact ⟨⟨i,hi.1⟩,hi.2,rfl⟩

theorem threshold_twin {R : Z → Z} (h : (G.pull μ).locks f R) (n : ℕ) :
    ∀ᵐ z ∂μ, (threshold f n).twin z (R z) := by
  have ok : G.OK μ R := h.1
  filter_upwards [transport h] with z hz
  constructor
  · intro i hi
    obtain ⟨hv,he⟩ := ok.spec (z := z) (i := i) hi.1
    refine ⟨_,⟨hv,?_⟩,he⟩
    rw [squares, ← hz i hi.1 _ hv he]
    exact hi.2
  · intro j hj
    have hr : G.name (R z) j ∈ range (G.label z) := by
      rw [← ok.same z]; exact ⟨⟨j,hj.1⟩,rfl⟩
    obtain ⟨i,he⟩ := hr
    refine ⟨i.val,⟨i.property,?_⟩,he.symm⟩
    rw [squares,hz _ i.property _ hj.1 he]
    exact hj.2

theorem zero_of_slots (h : ∀ᵐ z ∂μ, ∀ i, G.valid z i → f (z,i) = 0) : f = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (G.law μ)).symm
  have h' : ∀ᵐ w ∂μ.prod (Measure.count : Measure ℕ), ∀ i, G.valid w.1 i → f (w.1,i) = 0 :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [h'.filter_mono (ae_mono Measure.restrict_le_self),G.active_ae μ] with w hw hv
  exact hw _ hv

end Grid
end IUA41
